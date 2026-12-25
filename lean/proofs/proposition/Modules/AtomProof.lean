import Target

def sideGraph {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin U.card) where
  Adj i j := i ≠ j ∧ (G.Adj (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j) ∨
    s(U.orderEmbOfFin rfl i,U.orderEmbOfFin rfl j) ∈ F)
  symm := by
    constructor
    intro i j h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2.imp_left (fun hij => hij.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def splitAt {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (S U V : Finset (Fin n)) :=
  S.card = d ∧ U ∪ V = Finset.univ ∧ U ∩ V = S ∧
  (U \ S).Nonempty ∧ (V \ S).Nonempty ∧
  ∀ u ∈ U \ S, ∀ v ∈ V \ S, ¬ G.Adj u v

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ}

structure ClosedOn (d : ℕ) (U : Finset (Fin n)) (R : Fin n → Fin n → Prop) : Prop where
  diag : ∀ i, R i i
  symm : ∀ {i j}, R i j → R j i
  step : ∀ (W : Finset (Fin n)), W ⊆ U → W.card = d+2 →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → R i j) → R x y

def Includes (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, G.Adj i j ∨ s(i,j) ∈ F → R i j

def CompleteSide (d : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : Prop :=
  ∀ R, ClosedOn d U R → Includes G U F R → ∀ i ∈ U, ∀ j ∈ U, R i j

theorem path_le {G H : SimpleGraph (Fin n)}
    (e : Relation.ReflTransGen (fills (d+2)) G H) : G ≤ H := by
  induction e with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨_,_,_,_,adj,_⟩ := e
    exact le_trans ih (fun i j h => (adj i j).mpr (.inl h))

lemma maximal_path (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H, Relation.ReflTransGen (fills (d+2)) G H ∧
      ClosedOn d univ (fun i j => i = j ∨ H.Adj i j) := by
  classical
  let A := univ.filter (Relation.ReflTransGen (fills (d+2)) G)
  have ha : G ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image A (fun H => H.edgeSet.ncard) ⟨_,ha⟩
  have hpath := (mem_filter.mp hH).2
  refine ⟨H,hpath,fun _ => .inl rfl,fun e => e.imp Eq.symm Adj.symm,?_⟩
  intro W _ hw x hx y hy hxy h
  by_contra hd
  have hn : ¬ H.Adj x y := fun a => hd (.inr a)
  let K := H ⊔ SimpleGraph.fromRel (fun i j => i = x ∧ j = y)
  have e (i j) : K.Adj i j ↔ H.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
    simp only [K,sup_adj,SimpleGraph.fromRel_adj]
    grind
  have he : fills (d+2) H K := by
    refine ⟨x,y,hxy,hn,e,W,hw,hx,hy,?_⟩
    intro i hi j hj hij
    rw [e]
    by_cases h1 : i=x ∧ j=y
    · exact .inr (.inl h1)
    by_cases h2 : i=y ∧ j=x
    · exact .inr (.inr h2)
    exact .inl ((h i hi j hj hij h1 h2).resolve_left hij)
  have hlt : H < K := by
    refine lt_of_le_not_ge le_sup_left (fun hle => hn (hle ?_))
    exact (e x y).mpr (.inr (.inl ⟨rfl,rfl⟩))
  exact (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)).not_ge
    (hmax K (mem_filter.mpr ⟨mem_univ _,hpath.tail he⟩))

abbrev loc (U : Finset (Fin n)) := U.orderEmbOfFin rfl

lemma loc_mem (U : Finset (Fin n)) (i : Fin U.card) : loc U i ∈ U :=
  orderEmbOfFin_mem U rfl i

lemma exists_loc {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) : ∃ i, loc U i = x := by
  change x ∈ Set.range (U.orderEmbOfFin rfl)
  rwa [range_orderEmbOfFin]

lemma pull_closed {U : Finset (Fin n)} {R : Fin U.card → Fin U.card → Prop}
    (hr : ClosedOn d univ R) (f : Fin n → Fin U.card) (hf : Function.LeftInverse f (loc U)) :
    ClosedOn d U (fun i j => R (f i) (f j)) := by
  have hi : Set.InjOn f ↑U := by
    intro i h j k he
    obtain ⟨a,rfl⟩ := exists_loc (U := U) h
    obtain ⟨b,rfl⟩ := exists_loc (U := U) k
    rw [hf a,hf b] at he
    rw [he]
  refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
  intro W hw hc x hx y hy hxy h
  apply hr.step (W.image f) (subset_univ _) (by
    rw [card_image_of_injOn (hi.mono (show (W : Set (Fin n)) ⊆ (U : Set (Fin n)) from fun _ h => hw h)),hc])
    _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (fun e => hxy (hi (hw hx) (hw hy) e))
  intro i h1 j h2 hij a b
  obtain ⟨i,hi, rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj, rfl⟩ := mem_image.mp h2
  exact h i hi j hj (fun e => hij (congrArg f e))
    (fun e => a (e.imp (congrArg f) (congrArg f)))
    (fun e => b (e.imp (congrArg f) (congrArg f)))

theorem percolate {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {F : Set (Sym2 (Fin n))} (hu : U.Nonempty) (hc : CompleteSide d G U F) :
    Relation.ReflTransGen (fills (d+2)) (sideGraph G U F) ⊤ := by
  classical
  have : Nonempty (Fin U.card) := ⟨⟨0,card_pos.mpr hu⟩⟩
  let f := Function.invFun (loc U)
  have hf : Function.LeftInverse f (loc U) := Function.leftInverse_invFun (loc U).injective
  obtain ⟨H,path,cl⟩ := maximal_path (sideGraph G U F) d
  have he : H = ⊤ := by
    apply top_unique
    intro i j hij
    have h := hc _ (pull_closed cl f hf) (by
      intro a ha b hb h
      obtain ⟨u,rfl⟩ := exists_loc ha
      obtain ⟨v,rfl⟩ := exists_loc hb
      rw [hf u,hf v]
      by_cases huv : u = v
      · exact .inl huv
      exact .inr (path_le path (show (sideGraph G U F).Adj u v from ⟨huv,h⟩)))
      _ (loc_mem U i) _ (loc_mem U j)
    rw [hf i,hf j] at h
    exact h.resolve_left hij
  rwa [← he]

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}

lemma attach (hr : ClosedOn d U R) {B : Finset (Fin n)} (hb : B ⊆ U)
    (hc : B.card = d) (hcl : ∀ i ∈ B, ∀ j ∈ B, R i j)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U)
    (h1 : ∀ i ∈ B, R x i) (h2 : ∀ i ∈ B, R y i) : R x y := by
  classical
  by_cases h : x = y
  · subst y; exact hr.diag _
  by_cases hxb : x ∈ B
  · exact hr.symm (h2 x hxb)
  by_cases hyb : y ∈ B
  · exact h1 y hyb
  apply hr.step (insert x (insert y B)) (insert_subset hx (insert_subset hy hb))
    (by simp [h,hxb,hyb,hc]) x (mem_insert_self _ _) y (by simp) h
  intro i hi j hj _ a b
  have h3 (k) (hk : k ∈ B) := hr.symm (h1 k hk)
  have h4 (k) (hk : k ∈ B) := hr.symm (h2 k hk)
  simp only [mem_insert] at hi hj
  grind

lemma closed_path {H : SimpleGraph (Fin n)} (hr : ClosedOn d univ R)
    (h : ∀ i j, G.Adj i j → R i j) (p : Relation.ReflTransGen (fills (d+2)) G H) :
    ∀ i j, H.Adj i j → R i j := by
  induction p with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    have he := hr.step W (subset_univ _) hw x hx y hy ne (by
      intro i hi j hj hij a b
      exact ih i j (((adj i j).mp (cl i hi j hj hij)).resolve_right (not_or.mpr ⟨a,b⟩)))
    intro i j hij
    rcases (adj i j).mp hij with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ih i j a
    · exact he
    · exact hr.symm he

def joined (U S : Finset (Fin n)) (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  (x ∈ U → y ∈ U → R x y) ∧
  (x ∈ U → y ∉ U → ∀ k ∈ S, R x k) ∧
  (y ∈ U → x ∉ U → ∀ k ∈ S, R y k)

lemma joined_symm (hr : ClosedOn d U R) {i j : Fin n} (h : joined U S R i j) :
    joined U S R j i :=
  ⟨fun a b => hr.symm (h.1 b a),h.2.2,h.2.1⟩

lemma boundary (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j)
    {W : Finset (Fin n)} (hw : W.card = d+2) {x y : Fin n}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y)
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i=x ∧ j=y) → ¬(i=y ∧ j=x) → joined U S R i j)
    (hu : x ∈ U) (hv : y ∉ U) : ∀ k ∈ S, R x k := by
  classical
  let B := (W.erase x).erase y
  have hb (i) (hi : i ∈ B) : i ∈ W ∧ i ≠ x ∧ i ≠ y := by
    simp only [B,mem_erase] at hi
    exact ⟨hi.2.2,hi.2.1,hi.1⟩
  have he (i) (hi : i ∈ B) := h x hx i (hb i hi).1 (hb i hi).2.1.symm
    (fun e => (hb i hi).2.2 e.2) (fun e => hxy e.1)
  by_cases hbu : B ⊆ U
  · have hbc : B.card = d := by
      have h' : y ∈ W.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      unfold B; rw [card_erase_of_mem h',card_erase_of_mem hx,hw]
      omega
    have good (i) (hi : i ∈ B) : ∀ k ∈ S, R i k :=
      (h i (hb i hi).1 y hy (hb i hi).2.2 (fun e => (hb i hi).2.1 e.1)
        (fun e => (hb i hi).2.2 e.1)).2.1 (hbu hi) hv
    intro k hk
    exact attach hr hbu hbc (fun i hi j hj =>
      attach hr hs hc hcl (hbu hi) (hbu hj) (good i hi) (good j hj)) hu (hs hk)
      (fun i hi => (he i hi).1 hu (hbu hi)) (fun i hi => hr.symm (good i hi k hk))
  obtain ⟨i,hi,hiu⟩ := not_subset.mp hbu
  exact (he i hi).2.1 hu hiu

lemma joined_closed (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j) : ClosedOn d univ (joined U S R) := by
  refine ⟨fun i => ⟨fun _ _ => hr.diag i,fun a b => (b a).elim,fun a b => (b a).elim⟩,
    fun h => joined_symm hr h,?_⟩
  intro W _ hw x hx y hy hxy h
  refine ⟨?_,boundary hr hs hc hcl hw hx hy hxy h,
    boundary hr hs hc hcl hw hy hx hxy.symm (fun i hi j hj ij a b => h i hi j hj ij b a)⟩
  intro a b
  by_cases hwu : W ⊆ U
  · exact hr.step W hwu hw x hx y hy hxy fun i hi j hj hij n1 n2 =>
      (h i hi j hj hij n1 n2).1 (hwu hi) (hwu hj)
  obtain ⟨z,hz,hzu⟩ := not_subset.mp hwu
  have hxz : x ≠ z := fun e => hzu (e ▸ a)
  have hyz : y ≠ z := fun e => hzu (e ▸ b)
  exact attach hr hs hc hcl a b
    ((h x hx z hz hxz (fun e => hyz e.2.symm) (fun e => hxy e.1)).2.1 a hzu)
    ((h y hy z hz hyz (fun e => hxy e.1.symm) (fun e => hxz e.2.symm)).2.1 b hzu)

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}

lemma splitAt_swap (hs : splitAt G d S U V) : splitAt G d S V U := by
  obtain ⟨a,b,c,e,f,g⟩ := hs
  exact ⟨a,(union_comm _ _).trans b,(inter_comm _ _).trans c,f,e,
    fun i hi j hj h => g j hj i hi h.symm⟩

lemma su (hs : splitAt G d S U V) : S ⊆ U := by
  rw [← hs.2.2.1]; exact inter_subset_left

lemma other (hs : splitAt G d S U V) (x : Fin n) (hx : x ∉ U) : x ∈ V \ S := by
  refine mem_sdiff.mpr ⟨?_,fun e => hx (su hs e)⟩
  have h : x ∈ U ∪ V := by rw [hs.2.1]; exact mem_univ x
  exact (mem_union.mp h).resolve_left hx

lemma side_large (hs : splitAt G d S U V) : d < U.card := by
  obtain ⟨x,hx⟩ := hs.2.2.2.1
  rw [← hs.1]
  exact card_lt_card ⟨su hs,fun h => (mem_sdiff.mp hx).2 (h (mem_sdiff.mp hx).1)⟩

theorem project (hs : splitAt G d S U V) (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hr : ClosedOn d U R) (h : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → R i j)
    (hc : ∀ i ∈ S, ∀ j ∈ S, R i j) : ∀ i ∈ U, ∀ j ∈ U, R i j := by
  have hb {i j : Fin n} (hi : i ∈ U) (hj : j ∉ U) (a : G.Adj i j) : i ∈ S := by
    by_contra e
    exact hs.2.2.2.2.2 i (mem_sdiff.mpr ⟨hi,e⟩) j (other hs j hj) a
  have h0 : ∀ i j, G.Adj i j → joined U S R i j := by
    intro i j hij
    exact ⟨fun a b => h i a j b hij,fun a b => hc i (hb a b hij),
      fun b a => hc j (hb b a hij.symm)⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j; exact hr.diag _
  exact (closed_path (joined_closed hr (su hs) hs.1 hc) h0 path i j e).1 hi hj

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

def region (U : Finset (Fin n)) (H : SimpleGraph (Fin U.card)) :=
  Sym2.map (loc U) '' H.edgeSet

lemma region_card (U : Finset (Fin n)) (H : SimpleGraph (Fin U.card)) :
    (region U H).ncard = H.edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective (loc U).injective)

lemma side_mem (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (F : Set (Sym2 (Fin n)))
    (x y : Fin n) : s(x,y) ∈ region U (sideGraph G U F) ↔
      x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ (G.Adj x y ∨ s(x,y) ∈ F) := by
  constructor
  · rintro ⟨e,h,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (sideGraph G U F).Adj a b at h
      rw [Sym2.map_mk,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨loc_mem _ _,loc_mem _ _,(loc U).injective.ne h.ne,h.2⟩
      exact ⟨loc_mem _ _,loc_mem _ _,(loc U).injective.ne h.symm.ne,h.symm.2⟩
  · rintro ⟨hx,hy,ne,g⟩
    obtain ⟨a,rfl⟩ := exists_loc hx
    obtain ⟨b,rfl⟩ := exists_loc hy
    exact ⟨s(a,b),show (sideGraph G U F).Adj a b from ⟨fun e => ne (congrArg _ e),g⟩,rfl⟩

lemma top_mem (S : Finset (Fin n)) (x y : Fin n) : s(x,y) ∈ region S ⊤ ↔
    x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  have he : (⊤ : SimpleGraph (Fin S.card)) = sideGraph ⊤ S ∅ := by
    ext i j
    change i ≠ j ↔ i ≠ j ∧ (loc S i ≠ loc S j ∨ _)
    exact ⟨fun h => ⟨h,.inl ((loc S).injective.ne h)⟩,And.left⟩
  rw [he,side_mem,top_adj]
  tauto

lemma miss_iff (x y : Fin n) :
    s(x,y) ∈ missing G S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬G.Adj x y := by
  constructor
  · rintro ⟨a,ha,b,hb,ne,h,e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb,ne,h⟩
    exact ⟨hb,ha,ne.symm,fun h' => h h'.symm⟩
  · exact fun h => ⟨x,h.1,y,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

theorem count_sides (hs : splitAt G d S U V) (hf : F ⊆ missing G S) :
    (sideGraph G U F).edgeSet.ncard + (sideGraph G V (missing G S \ F)).edgeSet.ncard =
    G.edgeSet.ncard + d.choose 2 := by
  let A := region U (sideGraph G U F)
  let B := region V (sideGraph G V (missing G S \ F))
  let C := region S ⊤
  have he (e : Sym2 (Fin n)) :
      (e ∈ A ∪ B ↔ e ∈ G.edgeSet ∪ C) ∧ (e ∈ A ∩ B ↔ e ∈ G.edgeSet ∩ C) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hi (z : Fin n) : z ∈ S ↔ z ∈ U ∧ z ∈ V := by rw [← hs.2.2.1,mem_inter]
      have hag : G.Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V) := by
        intro h
        by_cases xU : x ∈ U
        · by_cases yU : y ∈ U
          · exact .inl ⟨xU,yU⟩
          have hy := other hs y yU
          exact .inr ⟨(hi x).mp (show x ∈ S by
            by_contra hx
            exact hs.2.2.2.2.2 x (mem_sdiff.mpr ⟨xU,hx⟩) y hy h) |>.2,(mem_sdiff.mp hy).1⟩
        have hx := other hs x xU
        refine .inr ⟨(mem_sdiff.mp hx).1,?_⟩
        by_contra yV
        exact hs.2.2.2.2.2 y (other (splitAt_swap hs) y yV) x hx h.symm
      have hne : G.Adj x y → x ≠ y := fun h => h.ne
      have hm : s(x,y) ∈ F → x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬G.Adj x y :=
        fun h => (miss_iff x y).mp (hf h)
      simp only [A,B,C,Set.mem_union,Set.mem_inter_iff,side_mem,top_mem,Set.mem_sdiff,
        miss_iff,SimpleGraph.mem_edgeSet]
      have := hi x
      have := hi y
      grind
  have hu : A ∪ B = G.edgeSet ∪ C := Set.ext (fun e => (he e).1)
  have hi : A ∩ B = G.edgeSet ∩ C := Set.ext (fun e => (he e).2)
  have ht : C.ncard = d.choose 2 := by
    unfold C
    rw [region_card,← Set.fintypeCard_eq_ncard,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin,hs.1]
  have eq := Set.ncard_union_add_ncard_inter A B
  rw [hu,hi,Set.ncard_union_add_ncard_inter,ht] at eq
  unfold A B at eq
  rw [region_card,region_card] at eq
  exact eq.symm
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

def FreeSide (d : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → s(i,j) ∈ F →
    ∃ R, ClosedOn d U R ∧ Includes G U (F \ {s(i,j)}) R ∧ ¬ R i j

lemma missing_not_adj {x y : Fin n} (h : s(x,y) ∈ missing G S) : ¬G.Adj x y := by
  obtain ⟨i,_,j,_,_,hn,e⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn
  · exact fun a => hn a.symm

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))} {x y : Fin n}

def AllocationOK (G : SimpleGraph (Fin n)) (d : ℕ) (S U V : Finset (Fin n)) : Prop :=
  ∃ F ⊆ missing G S, CompleteSide d G U F ∧ CompleteSide d G V (missing G S \ F) ∧
    ∀ E ⊆ missing G S, FreeSide d G U E → FreeSide d G V (missing G S \ E) → E = F

lemma reverse_alloc (h : AllocationOK G d S V U) : AllocationOK G d S U V := by
  obtain ⟨F,hf,a,b,c⟩ := h
  have dd {E : Set (Sym2 (Fin n))} (he : E ⊆ missing G S) :
      missing G S \ (missing G S \ E) = E := by ext; simp; grind
  refine ⟨_,Set.sdiff_subset,b,by rwa [dd hf],?_⟩
  intro E he u v
  have h' := c _ Set.sdiff_subset v (by rwa [dd he])
  rw [← h',dd he]

structure Inside (G H : SimpleGraph (Fin n)) (d : ℕ) (U : Finset (Fin n)) (x y : Fin n) : Prop where
  ne : x ≠ y
  xu : x ∈ U
  yu : y ∈ U
  adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ s(i,j) = s(x,y)
  force : ∀ R, ClosedOn d U R → (∀ i ∈ U, ∀ j ∈ U, G.Adj i j → R i j) → R x y

lemma Inside.push (a : Inside G H d U x y) {R : Fin n → Fin n → Prop}
    (hr : ClosedOn d U R) (h : Includes G U F R) : Includes H U F R := by
  intro i hi j hj e
  rcases e with e|e
  · rcases (a.adj _ _).mp e with e|e
    · exact h i hi j hj (.inl e)
    have hxy := a.force R hr (fun i hi j hj hij => h i hi j hj (.inl hij))
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    exact hr.symm hxy
  exact h i hi j hj (.inr e)

lemma Inside.sub (a : Inside G H d U x y) : missing H S ⊆ missing G S := by
  rintro e ⟨i,hi,j,hj,ne,na,rfl⟩
  exact ⟨i,hi,j,hj,ne,fun h => na ((a.adj i j).mpr (.inl h)),rfl⟩

lemma Inside.next (a : Inside G H d U x y) (hs : splitAt G d S U V) :
    splitAt H d S U V := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩
  intro i hi j hj e
  have hn : j ∉ U := fun hj' => (mem_sdiff.mp hj).2 (by
    rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hj',(mem_sdiff.mp hj).1⟩)
  rcases (a.adj _ _).mp e with g|g
  · exact hs.2.2.2.2.2 i hi j hj g
  rcases Sym2.eq_iff.mp g with h|h
  · exact hn (h.2.symm ▸ a.yu)
  exact hn (h.2.symm ▸ a.xu)

lemma Inside.avoid (a : Inside G H d U x y) (h : FreeSide d G U F) :
    s(x,y) ∉ F := by
  intro e
  obtain ⟨R,hr,hg,hn⟩ := h x a.xu y a.yu a.ne e
  exact hn (a.force R hr fun i hi j hj hij => hg i hi j hj (.inl hij))

lemma Inside.keep (a : Inside G H d U x y) (hf : F ⊆ missing G S)
    (e : s(x,y) ∉ F) : F ⊆ missing H S := by
  intro z hz
  obtain ⟨i,hi,j,hj,ne,na,rfl⟩ := hf hz
  exact ⟨i,hi,j,hj,ne,fun h => e (((a.adj i j).mp h).resolve_left na ▸ hz),rfl⟩

lemma Inside.other_edge (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) {i j : Fin n} (hi : i ∈ V) (hj : j ∈ V) (e : H.Adj i j) :
    G.Adj i j ∨ s(i,j) ∈ missing G S \ F := by
  by_cases g : G.Adj i j
  · exact .inl g
  have he := ((a.adj _ _).mp e).resolve_left g
  have hu : i ∈ U ∧ j ∈ U := by
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a.xu,a.yu⟩
    exact ⟨a.yu,a.xu⟩
  refine .inr ⟨(miss_iff _ _).mpr ⟨?_,?_,e.ne,g⟩,by rwa [he]⟩
  · rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hu.1,hi⟩
  rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hu.2,hj⟩

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))} {x y : Fin n}

lemma Inside.pull_other (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) {R : Fin n → Fin n → Prop}
    (hr : Includes G V (missing G S \ F) R) :
    Includes H V (missing H S \ F) R := by
  intro i hi j hj e
  apply hr i hi j hj
  rcases e with h'|⟨m,nf⟩
  · exact a.other_edge hs h hi hj h'
  exact .inr ⟨a.sub m,nf⟩

lemma Inside.free_other (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) (hv : FreeSide d G V (missing G S \ F)) :
    FreeSide d H V (missing H S \ F) := by
  intro i hi j hj ne mem
  obtain ⟨R,hr,hg,hn⟩ := hv i hi j hj ne ⟨a.sub mem.1,mem.2⟩
  refine ⟨R,hr,?_,hn⟩
  intro u hu v hv e
  apply hg u hu v hv
  rcases e with e|⟨⟨m,nf⟩,neq⟩
  · rcases a.other_edge hs h hu hv e with g|m
    · exact .inl g
    refine .inr ⟨m,?_⟩
    intro he
    change s(u,v) = s(i,j) at he
    exact missing_not_adj (show s(u,v) ∈ missing H S by rw [he]; exact mem.1) e
  exact .inr ⟨⟨a.sub m,nf⟩,neq⟩

lemma Inside.back (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (b : AllocationOK H d S U V) : AllocationOK G d S U V := by
  obtain ⟨F,hf,h1,h2,uniq⟩ := b
  have hn : s(x,y) ∉ F := fun e => missing_not_adj (hf e) ((a.adj _ _).mpr (.inr rfl))
  refine ⟨F,hf.trans a.sub,?_,?_,?_⟩
  · intro R hr h
    exact h1 R hr (a.push hr h)
  · intro R hr h
    exact h2 R hr (a.pull_other hs hn h)
  intro E he u v
  apply uniq E (a.keep he (a.avoid u)) _ (a.free_other hs (a.avoid u) v)
  intro i hi j hj ne mem
  obtain ⟨R,hr,hg,hn⟩ := u i hi j hj ne mem
  exact ⟨R,hr,a.push hr hg,hn⟩

lemma make_inside (hne : x ≠ y) (hxy : x ∈ W) (hy : y ∈ W) (hw : W.card = d+2)
    (adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (cl : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → H.Adj i j) (hu : W ⊆ U) :
    Inside G H d U x y := by
  refine ⟨hne,hu hxy,hu hy,fun i j => by rw [adj,Sym2.eq_iff],?_⟩
  intro R hr h
  apply hr.step W hu hw x hxy y hy hne
  intro i hi j hj ne a b
  exact h i (hu hi) j (hu hj) (((adj _ _).mp (cl i hi j hj ne)).resolve_right (not_or.mpr ⟨a,b⟩))

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {x y : Fin n}

lemma cross_complete (hs : splitAt G d S U V) (hw : W.card = d+2)
    (adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (cl : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → H.Adj i j) (hu : ¬ W ⊆ U) (hv : ¬ W ⊆ V) :
    missing G S = ∅ := by
  classical
  obtain ⟨a,ha,hav⟩ := not_subset.mp hv
  obtain ⟨b,hb,hbu⟩ := not_subset.mp hu
  have ha' := other (splitAt_swap hs) a hav
  have hb' := other hs b hbu
  have hab : a ≠ b := by rintro rfl; exact hbu (mem_sdiff.mp ha').1
  have cross {i j} (hi : i ∈ W) (hj : j ∈ W) (hiu : i ∈ U \ S) (hjv : j ∈ V \ S) :
      s(i,j) = s(x,y) := by
    have ne : i ≠ j := by
      rintro rfl
      exact (mem_sdiff.mp hiu).2 (by
        rw [← hs.2.2.1];exact mem_inter.mpr ⟨(mem_sdiff.mp hiu).1,(mem_sdiff.mp hjv).1⟩)
    exact Sym2.eq_iff.mpr (((adj i j).mp (cl i hi j hj ne)).resolve_left
      (hs.2.2.2.2.2 i hiu j hjv))
  have he := cross ha hb ha' hb'
  let T := (W.erase a).erase b
  have hsub : T ⊆ S := by
    intro i hi
    simp only [T,mem_erase] at hi
    rw [← hs.2.2.1,mem_inter]
    constructor
    · by_contra h
      have e := (cross ha hi.2.2 ha' (other hs i h)).trans he.symm
      exact hi.1 (by simpa [Sym2.eq_iff,hab] using e)
    · by_contra h
      have e := (cross hi.2.2 hb (other (splitAt_swap hs) i h) hb').trans he.symm
      exact hi.2.1 (by simpa [Sym2.eq_iff,hab.symm] using e)
  have ht : T = S := by
    apply eq_of_subset_of_card_le hsub
    have h' : b ∈ W.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
    unfold T
    rw [hs.1,card_erase_of_mem h',card_erase_of_mem ha,hw]
    omega
  apply Set.eq_empty_of_forall_notMem
  rintro e ⟨i,hi,j,hj,ne,na,_⟩
  rw [← ht] at hi hj
  simp only [T,mem_erase] at hi hj
  have he' := Sym2.eq_iff.mpr (((adj i j).mp (cl i hi.2.2 j hj.2.2 ne)).resolve_left na)
  rcases Sym2.eq_iff.mp (he'.trans he.symm) with h|h
  · exact hi.2.1 h.1
  exact hi.1 h.1
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}

lemma complete_base (hs : splitAt G d S U V)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) (hm : missing G S = ∅) :
    CompleteSide d G U ∅ := by
  intro R hr h
  apply project hs path hr (fun i hi j hj hij => h i hi j hj (.inl hij))
  intro i hi j hj
  by_cases ne : i = j
  · subst j; exact hr.diag _
  apply h i (su hs hi) j (su hs hj)
  left
  by_contra a
  have e : s(i,j) ∈ missing G S := ⟨i,hi,j,hj,ne,a,rfl⟩
  rw [hm] at e
  exact e

lemma base (hs : splitAt G d S U V) (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hm : missing G S = ∅) : AllocationOK G d S U V := by
  refine ⟨∅,Set.empty_subset _,complete_base hs path hm,?_,?_⟩
  · rw [hm,Set.sdiff_empty]
    exact complete_base (splitAt_swap hs) path hm
  intro E he _ _
  exact Set.eq_empty_of_subset_empty (hm ▸ he)

theorem build (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hs : splitAt G d S U V) : AllocationOK G d S U V := by
  revert hs
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hs
    apply base hs .refl
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,_,j,_,ne,h,_⟩
    exact h ne
  | @head G H e path ih =>
    intro hs
    have hp := path.head e
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    by_cases hu : W ⊆ U
    · have a := make_inside ne hx hy hw adj cl hu
      exact a.back hs (ih (a.next hs))
    by_cases hv : W ⊆ V
    · have a := make_inside ne hx hy hw adj cl hv
      have t := splitAt_swap hs
      exact reverse_alloc (a.back t (reverse_alloc (ih (splitAt_swap (a.next t)))))
    exact base hs hp (cross_complete hs hw adj cl hu hv)
end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

lemma balance (hg : minimalSat (d+2) G) (hs : splitAt G d S U V) (hf : F ⊆ missing G S)
    (hu : d*U.card - (d+1).choose 2 ≤ (sideGraph G U F).edgeSet.ncard)
    (hv : d*V.card - (d+1).choose 2 ≤ (sideGraph G V (missing G S \ F)).edgeSet.ncard) :
    (sideGraph G U F).edgeSet.ncard = d*U.card - (d+1).choose 2 ∧
    (sideGraph G V (missing G S \ F)).edgeSet.ncard = d*V.card - (d+1).choose 2 := by
  have hcount := count_sides hs hf
  have hcard := card_union_add_card_inter U V
  rw [hs.2.1,hs.2.2.1,card_univ,Fintype.card_fin,hs.1] at hcard
  have hm := congrArg (fun x => d*x) hcard
  rw [Nat.mul_add,Nat.mul_add] at hm
  have ha : (d+1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  have hb : d.choose 2 + (d+1).choose 2 = d*d := by
    have eq := Nat.choose_two_right d
    have h : d*(d-1) + d = d*d := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; ring
    have ev : 2 ∣ d*(d-1) := by
      obtain ⟨k,e⟩ : ∃ k, d = 2*k ∨ d = 2*k+1 := ⟨d/2,by omega⟩
      rcases e with e|e
      · exact dvd_mul_of_dvd_left ⟨k,e⟩ _
      exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
    omega
  have h1 := Nat.mul_le_mul_left d (side_large hs).le
  have h2 := Nat.mul_le_mul_left d (side_large (splitAt_swap hs)).le
  have h3 := Nat.mul_le_mul_left d (show d ≤ n by
    have := card_le_univ S
    rw [hs.1,Fintype.card_fin] at this
    exact this)
  have he : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hg.2
  omega

end Allocation

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def inGeneralPosition {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  ∀ S : Finset (Fin n), S.card ≤ d + 1 → AffineIndependent ℝ (fun i : ↥S => p i.val)

def highConnectivity {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :=
  ∀ S A B : Finset (Fin n), S.card ≤ d → A.Nonempty → B.Nonempty →
    Disjoint A B → A ∪ B = Finset.univ \ S →
    ∃ u ∈ A, ∃ v ∈ B, G.Adj u v


noncomputable section
namespace OrthoRep
open Matrix Set Filter Topology
variable {k n : ℕ}

lemma transport {I : Type} [Fintype I] (A : Matrix I (Fin k) ℝ)
    (li : LinearIndependent ℝ A.row) (v : Fin k → ℝ) (hv : A *ᵥ v = 0) :
    ∃ f : Matrix I (Fin k) ℝ → Fin k → ℝ, Continuous f ∧ f A = v ∧
      ∀ B, B *ᵥ f B = 0 := by
  classical
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp li.mulVec_surjective
  refine ⟨fun B => (B * R).det • v - R *ᵥ ((B * R).adjugate *ᵥ (B *ᵥ v)), ?_, ?_, ?_⟩
  · have hc : Continuous (fun B : Matrix I (Fin k) ℝ => B * R) :=
      continuous_id.matrix_mul continuous_const
    exact (hc.matrix_det.smul continuous_const).sub
      (continuous_const.matrix_mulVec (hc.matrix_adjugate.matrix_mulVec
        (continuous_id.matrix_mulVec continuous_const)))
  · simp [hR,hv]
  · intro B
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec _ B R, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec, sub_self]

abbrev Rep (n k : ℕ) := Fin n → Fin k → ℝ

def Free (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  LinearIndependent ℝ (fun i : S => p i)

def Full (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ k → Free T p

def Orth (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬G.Adj i j → p i ⬝ᵥ p j = 0

lemma full_open (S : Finset (Fin n)) : IsOpen {p : Rep n k | Full S p} := by
  simp only [Full, Free, ofPred_forall]
  refine isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin k → ℝ) (ι := ↥T)).preimage
    (show Continuous (fun p : Rep n k => fun i : T => p i) by fun_prop)

lemma Full.mono {S T : Finset (Fin n)} {p : Rep n k} (h : Full S p) (e : T ⊆ S) :
    Full T p := fun U hu => h U (hu.trans e)

lemma Orth.mono {S T : Finset (Fin n)} {p : Rep n k} {G : SimpleGraph (Fin n)}
    (h : Orth G S p) (e : T ⊆ S) : Orth G T p :=
  fun i hi j hj => h i (e hi) j (e hj)

end OrthoRep


namespace OrthoRep
open Matrix Finset
variable {k n : ℕ} {S : Finset (Fin n)} {x y : Fin n} {p q : Rep n k}
  {G : SimpleGraph (Fin n)}

lemma Full.congr (h : Full S p) (e : ∀ i ∈ S, p i = q i) : Full S q := by
  intro T ht hc
  have eq : (fun i : T => q i) = fun i : T => p i :=
    funext fun i => (e i (ht i.property)).symm
  unfold Free
  rw [eq]
  exact h T ht hc

lemma patch (h : Orth G (S.erase x) p) (v : Fin k → ℝ)
    (e : ∀ i ∈ S.erase x, ¬G.Adj x i → p i ⬝ᵥ v = 0) :
    Orth G S (Function.update p x v) := by
  intro i hi j hj ne na
  by_cases a : i = x
  · subst i
    rw [Function.update_self, Function.update_of_ne ne.symm, dotProduct_comm]
    exact e _ (mem_erase.mpr ⟨ne.symm,hj⟩) na
  by_cases b : j = x
  · subst j
    rw [Function.update_self, Function.update_of_ne ne]
    exact e _ (mem_erase.mpr ⟨ne,hi⟩) (fun l => na l.symm)
  rw [Function.update_of_ne a, Function.update_of_ne b]
  exact h _ (mem_erase.mpr ⟨a,hi⟩) _ (mem_erase.mpr ⟨b,hj⟩) ne na

def Linked (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), k < S.card → ∀ U : Finset (Fin n), U ⊆ S → U.Nonempty →
    U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ G.Adj i j

lemma restore (conn : Linked G k) (hp : Orth G S p) (hx : x ∈ S) (edge : G.Adj x y)
    (hf : Full (S.erase y) p) :
    ∃ f : Rep n k → Rep n k, Continuous f ∧ f p = p ∧
      ∀ q, Orth G (S.erase x) q → Orth G S (f q) ∧ ∀ i ∈ S.erase x, q i = f q i := by
  classical
  let T := (S.erase x).filter fun i => ¬G.Adj x i
  have ht : T ⊆ S.erase y := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun l => b (l.symm ▸ edge),(mem_erase.mp a).2⟩
  have hc : T.card ≤ k := by
    by_contra! hk
    obtain ⟨i,hi,j,hj,_,adj⟩ := conn (insert x T)
      (hk.trans_le (card_le_card (subset_insert _ _))) {x}
      (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty x) (by
        obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
        intro he
        have eq := mem_singleton.mp (show u ∈ ({x} : Finset (Fin n)) from
          he.symm ▸ mem_insert_of_mem hu)
        exact (mem_erase.mp (mem_filter.mp hu).1).1 eq)
    rw [mem_singleton] at hi
    subst i
    rcases mem_insert.mp hj with eq|hm
    · exact adj.ne eq.symm
    exact (mem_filter.mp hm).2 adj
  let A : Rep n k → Matrix T (Fin k) ℝ := fun r => Matrix.of fun i => r i
  have zero : A p *ᵥ p x = 0 := by
    ext i
    obtain ⟨a,b⟩ := mem_filter.mp i.property
    obtain ⟨c,d⟩ := mem_erase.mp a
    exact hp _ d _ hx c (fun l => b l.symm)
  obtain ⟨g,cg,eg,hg⟩ := transport (A p) (hf T ht hc) _ zero
  refine ⟨fun r => Function.update r x (g (A r)), ?_, ?_, ?_⟩
  · have ca : Continuous A := continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply (i : Fin n))
    apply continuous_pi
    intro i
    by_cases e : i = x
    · subst i
      simp only [Function.update_self]
      exact cg.comp ca
    simp only [Function.update_of_ne e]
    exact continuous_apply _
  · simp only [eg,Function.update_eq_self]
  · intro r hr
    refine ⟨patch hr _ fun i hi ha => ?_,fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm⟩
    exact congrFun (hg (A r)) (⟨i,mem_filter.mpr ⟨hi,ha⟩⟩ : T)
end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def Improve (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ p : Rep n k, Orth G S p → Full (S.erase x) p →
    ∀ U : Set (Rep n k), IsOpen U → p ∈ U → ∃ q ∈ U, Orth G S q ∧ Full S q

def Possible (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (U : Set (Rep n k))
    (x : Fin n) : Prop := ∃ p ∈ U, Orth G S p ∧ Full (S.erase x) p

lemma swap (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    {U : Set (Rep n k)} (hu : IsOpen U) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (e : G.Adj x y) (a : Possible G S U y) : Possible G S U x := by
  obtain ⟨p,hp,hg,hf⟩ := a
  obtain ⟨f,hc,fp,fix⟩ := restore conn hg hx e hf
  obtain ⟨q,hq,gq,fq⟩ := ih x hx y (mem_erase.mpr ⟨e.ne.symm,hy⟩) p
    (hg.mono (erase_subset _ _)) (by
      rw [erase_right_comm]
      exact hf.mono (erase_subset _ _)) _ (hu.preimage hc) (by
        change f p ∈ U
        rwa [fp])
  exact ⟨f q,hq,(fix q gq).1,fq.congr (fix q gq).2⟩

lemma spread (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) {U : Set (Rep n k)} (hu : IsOpen U)
    {y : Fin n} (hy : y ∈ S) (a : Possible G S U y) :
    ∀ x ∈ S, Possible G S U x := by
  classical
  let A := S.filter (Possible G S U)
  have he : A = S := by
    by_contra ne
    obtain ⟨i,hi,j,hj,b,e⟩ := conn S big A (filter_subset _ _)
      ⟨y,mem_filter.mpr ⟨hy,a⟩⟩ ne
    exact b (mem_filter.mpr ⟨hj,swap conn ih hu hj (mem_filter.mp hi).1 e.symm
      (mem_filter.mp hi).2⟩)
  intro x hx
  exact (mem_filter.mp (show x ∈ A from he.symm ▸ hx)).2

end OrthoRep

namespace OrthoRep
open Matrix Finset Submodule Filter Topology
variable {k n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {p : Rep n k}

lemma free_full (h : Free S p) : Full S p := by
  intro T ht _
  exact LinearIndepOn.mono (show LinearIndepOn ℝ p (S : Set (Fin n)) from h)
    (show (T : Set (Fin n)) ⊆ S from ht)

lemma normal (p : Rep n k) (T : Finset (Fin n)) (ht : T.card < k) :
    ∃ u : Fin k → ℝ, (∀ i ∈ T, p i ⬝ᵥ u = 0) ∧
      u ∉ span ℝ (p '' (T : Set (Fin n))) := by
  let A : Matrix T (Fin k) ℝ := Matrix.of fun i => p i
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using ht))
  have e : A *ᵥ u = 0 := hu
  have h : ∀ i ∈ T, p i ⬝ᵥ u = 0 := fun i hi => congrFun e (⟨i,hi⟩ : T)
  refine ⟨u,h,fun he => ne (dotProduct_self_eq_zero.mp ?_)⟩
  suffices aux : ∀ v ∈ span ℝ (p '' (T : Set (Fin n))), v ⬝ᵥ u = 0 from aux u he
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    exact h i hi
  | zero => exact zero_dotProduct _
  | add x y _ _ ih jh => rw [add_dotProduct,ih,jh,add_zero]
  | smul a x _ ih => rw [smul_dotProduct,ih,smul_zero]

lemma small (hs : S.card ≤ k) : Improve G k S := by
  intro x hx p hg hf U hU hp
  let T := S.erase x
  have ht : T.card < k := (card_erase_lt_of_mem hx).trans_le hs
  have li : LinearIndepOn ℝ p (T : Set (Fin n)) := hf T (by rfl) ht.le
  by_cases a : p x ∈ span ℝ (p '' (T : Set (Fin n)))
  · obtain ⟨u,hu,nu⟩ := normal p T ht
    let f : ℝ → Rep n k := fun t => Function.update p x (p x + t • u)
    have cf : Continuous f := by
      apply continuous_pi
      intro i
      by_cases h : i = x
      · subst i
        simp only [f,Function.update_self]
        fun_prop
      simp only [f,Function.update_of_ne h]
      exact continuous_const
    have zero : f 0 = p := by simp [f]
    have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ∈ U :=
      (cf.continuousAt.continuousWithinAt) (hU.mem_nhds (zero.symm ▸ hp))
    obtain ⟨t,hu',ne⟩ := (ev.and self_mem_nhdsWithin).exists
    have nz : t ≠ 0 := ne
    refine ⟨f t,hu',patch (hg.mono (erase_subset _ _)) _ ?_,free_full ?_⟩
    · intro i hi na
      obtain ⟨e,b⟩ := mem_erase.mp hi
      rw [dotProduct_add,dotProduct_smul,hu i hi,hg _ b _ hx e (fun l => na l.symm),
        smul_zero,add_zero]
    have eq : Set.EqOn p (f t) (T : Set (Fin n)) := fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm
    have lj : LinearIndepOn ℝ (f t) (T : Set (Fin n)) := li.congr eq
    have ex : f t x ∉ span ℝ (f t '' (T : Set (Fin n))) := by
      rw [← eq.image_eq]
      simp only [f,Function.update_self]
      intro h
      have he := (span ℝ (p '' (T : Set (Fin n)))).sub_mem h a
      rw [add_sub_cancel_left] at he
      exact nu ((Submodule.smul_mem_iff _ nz).mp he)
    have fin := lj.insert ex
    rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
    exact fin
  have fin := li.insert a
  rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
  exact ⟨p,hp,hg,free_full fin⟩

end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

lemma large (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) : Improve G k S := by
  classical
  intro x hx p hg hf U ho hp
  have combine : ∀ T : Finset (Fin n), T ⊆ S →
      ∃ q ∈ U, Orth G S q ∧ Full (S.erase x) q ∧ ∀ y ∈ T, Full (S.erase y) q := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨p,hp,hg,hf,by simp⟩
    | @insert y T _ h =>
      intro ht
      obtain ⟨a,b⟩ := insert_subset_iff.mp ht
      obtain ⟨q,hq,gq,fq,wq⟩ := h b
      let V := U ∩ {r : Rep n k | Full (S.erase x) r} ∩
        {r : Rep n k | ∀ i ∈ T, Full (S.erase i) r}
      have op : IsOpen V := by
        refine (ho.inter (full_open _)).inter ?_
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => full_open _
      obtain ⟨r,⟨⟨hr,fr⟩,wr⟩,gr,yr⟩ := spread conn ih big op hx ⟨q,⟨⟨hq,fq⟩,wq⟩,gq,fq⟩ y a
      refine ⟨r,hr,gr,fr,?_⟩
      intro j hj
      rcases mem_insert.mp hj with e|e
      · subst j; exact yr
      exact wr j e
  obtain ⟨q,hq,gq,_,fq⟩ := combine S (by rfl)
  refine ⟨q,hq,gq,?_⟩
  intro T ht hc
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ S ⊆ T from
    fun e => big.not_ge ((card_le_card e).trans hc))
  exact fq y hy T (fun i hi => mem_erase.mpr ⟨fun e => ny (e ▸ hi),ht hi⟩) hc

theorem improve (conn : Linked G k) (S : Finset (Fin n)) : Improve G k S := by
  by_cases h : S.card ≤ k
  · exact small h
  exact large conn (fun x hx => improve conn (S.erase x)) (lt_of_not_ge h)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

theorem construct (conn : Linked G k) (S : Finset (Fin n)) :
    ∃ p : Rep n k, Orth G S p ∧ Full S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp [Orth],free_full ?_⟩
    exact linearIndependent_empty_type
  | @insert x S hx ih =>
    obtain ⟨p,hg,hf⟩ := ih
    let q := Function.update p x 0
    have gq : Orth G (insert x S) q :=
      patch (by rw [erase_insert hx]; exact hg) _ (by intros; exact dotProduct_zero _)
    have fq : Full ((insert x S).erase x) q := by
      rw [erase_insert hx]
      exact hf.congr fun i hi => (Function.update_of_ne (show i ≠ x from
        fun e => hx (e ▸ hi)) _ _).symm
    obtain ⟨r,_,hr,fr⟩ := improve conn _ x (mem_insert_self _ _) q gq fq
      Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨r,hr,fr⟩
end OrthoRep


namespace OrthoRep
open Finset Matrix Module
variable {n k d : ℕ} {p : Rep n k}

noncomputable def dep (p : Rep n k) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  (Matrix.of p).vecMulLinear

abbrev Null (p : Rep n k) := LinearMap.ker (dep p)

lemma null_sum {c : Fin n → ℝ} : c ∈ Null p ↔ ∑ i, c i • p i = 0 := by
  change c ᵥ* Matrix.of p = 0 ↔ _
  rw [vecMul_eq_sum]
  rfl

def restrictD (p : Rep n k) (T : Finset (Fin n)) : Null p →ₗ[ℝ] (T → ℝ) where
  toFun c i := c.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_inj (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Injective (restrictD p T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have z : ∀ i ∈ T, c.val i = 0 := fun i hi => congrFun hc (⟨i,hi⟩ : T)
  have H := hf Tᶜ (subset_univ _) (by rw [card_compl,Fintype.card_fin]; omega)
  have l : ∑ i : ↥(Tᶜ), c.val i • p i = 0 := by
    rw [Finset.sum_coe_sort (Tᶜ) (fun i => c.val i • p i)]
    rw [sum_subset (subset_univ _) (by
      intro i _ hi
      simp [z i (by simpa using hi)])]
    exact null_sum.mp c.property
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ T
  · exact z i hi
  exact Fintype.linearIndependent_iff.mp H (fun j => c.val j) l ⟨i,mem_compl.mpr hi⟩

lemma restrict_bij (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Bijective (restrictD p T) := by
  have inj := restrict_inj hf T ht
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
  have a := (dep p).finrank_range_add_finrank_ker
  have b := (dep p).range.finrank_le
  simp only [finrank_pi,Fintype.card_fin,Fintype.card_coe] at a b ⊢
  unfold Null
  omega

lemma nonzero_coords (hf : Full univ p) (hk : k < n) :
    ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i, c i ≠ 0 := by
  classical
  have aux : ∀ S : Finset (Fin n), ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i ∈ S, c i ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0,zero_mem _,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨c,hc,nc⟩ := ih
      obtain ⟨T,ht,_,eq⟩ := exists_subsuperset_card_eq
        (subset_univ ({x} : Finset (Fin n))) (n := n-k) (by simp; omega) (by simp)
      obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 1
      have bx : b.val x = 1 := congrFun hb (⟨x,ht (mem_singleton_self _)⟩ : T)
      obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset
        ((insert x S).image fun i => -c i / b.val i)
      refine ⟨c + t • b.val,add_mem hc ((Null p).smul_mem t b.property),?_⟩
      intro i hi
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : b.val i = 0
      · rcases mem_insert.mp hi with e|e
        · subst i; simp [bx] at h
        simpa [h] using nc i e
      intro e
      exact nt (mem_image.mpr ⟨i,hi,((eq_div_iff h).mpr (by linarith)).symm⟩)
  simpa using aux univ

end OrthoRep

namespace Allocation
open Finset
abbrev Vec (n d : ℕ) := Fin n × Fin d → ℝ
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)

def half (i j : Fin n) : Vec n d :=
  fun z => if z.1 = i then p i z.2 - p j z.2 else 0

def bar (i j : Fin n) : Vec n d := half p i j + half p j i

theorem bar_comm (i j : Fin n) : bar p i j = bar p j i := add_comm _ _

@[simp] theorem bar_diag (i : Fin n) : bar p i i = 0 := by
  ext z
  simp [bar,half]

theorem bar_eq_row (G : SimpleGraph (Fin n))
    (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    bar p e.val.1 e.val.2 = rigidityMatrix G p e := by
  ext z
  have h := e.property.1.ne
  simp only [bar,half,Pi.add_apply,rigidityMatrix]
  split_ifs with h1 h2 <;> grind

lemma pair_in (W : Finset (Fin n)) (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hne : x ≠ y) (L : Submodule ℝ (Vec n d))
    (f : Fin n → Fin n → Vec n d) (hs : f y x = f x y)
    (hz : ∑ e ∈ W ×ˢ W, f e.1 e.2 = 0)
    (ho : ∀ i ∈ W, ∀ j ∈ W, ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → f i j ∈ L) :
    f x y ∈ L := by
  let A := W ×ˢ W
  have ha : (x,y) ∈ A := mem_product.mpr ⟨hx,hy⟩
  have hb : (y,x) ∈ A.erase (x,y) :=
    mem_erase.mpr ⟨by simp [hne.symm], mem_product.mpr ⟨hy,hx⟩⟩
  let g := fun e : Fin n × Fin n => f e.1 e.2
  have hrest : ∑ e ∈ (A.erase (x,y)).erase (y,x), g e ∈ L := by
    apply L.sum_mem
    rintro ⟨i,j⟩ h
    simp only [A,mem_erase,mem_product,ne_eq,Prod.mk.injEq] at h
    exact ho i h.2.2.1 j h.2.2.2 h.2.1 h.1
  change ∑ e ∈ A, g e = 0 at hz
  rw [← add_sum_erase A g ha,← add_sum_erase _ g hb,← add_assoc] at hz
  have he : f x y + f y x ∈ L := by
    rw [show f x y + f y x = _ from eq_neg_of_add_eq_zero_left hz]
    exact L.neg_mem hrest
  rw [hs,← two_smul ℝ] at he
  exact (L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp he

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def supported (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n))
    (L : Submodule ℝ (Vec n d)) : Prop := ∀ i j, G.Adj i j → bar p i j ∈ L

noncomputable def rows (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) :=
  Submodule.span ℝ (Set.range (rigidityMatrix G p))

theorem rows_support (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    supported p G (rows p G) := by
  have h (i j : Fin n) (lt : i < j) (a : G.Adj i j) : bar p i j ∈ rows p G :=
    Submodule.subset_span ⟨⟨(i,j),lt,a⟩,(bar_eq_row p G ⟨(i,j),lt,a⟩).symm⟩
  intro i j a
  rcases a.ne.lt_or_gt with lt | gt
  · exact h i j lt a
  · rw [bar_comm]
    exact h j i gt a.symm

theorem rank_rows (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (rows p G) :=
  Matrix.rank_eq_finrank_span_row _

open SimpleGraph
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def orient (G : SimpleGraph (Fin n)) (e : Edge G) : G.edgeSet :=
  ⟨s(e.val.1,e.val.2),e.property.2⟩

lemma orient_bij (G : SimpleGraph (Fin n)) : Function.Bijective (orient G) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩ ⟨⟨u,v⟩,huv,_⟩ he
    change a < b at hab
    change u < v at huv
    have he' : s(a,b) = s(u,v) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab huv)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with h|h
      · exact ⟨⟨(a,b),h,he⟩,rfl⟩
      exact ⟨⟨(b,a),h,he.symm⟩,Subtype.ext Sym2.eq_swap⟩

lemma rank_le_edges (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank ≤ G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite (Edge G)
  let := Fintype.ofFinite G.edgeSet
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective _ (orient_bij G))]
  exact Matrix.rank_le_card_height _

theorem no_redundancy {G : SimpleGraph (Fin n)} (hr : rankRigid G p)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2) {x y : Fin n} (h : G.Adj x y)
    : bar p x y ∉ rows p (G.deleteEdges {s(x,y)}) := by
  intro hxy
  let H := G.deleteEdges {s(x,y)}
  have hs : supported p G (rows p H) := by
    intro i j hij
    by_cases h' : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hxy
      · rw [bar_comm]; exact hxy
    exact rows_support H p i j (deleteEdges_adj.mpr ⟨hij,h'⟩)
  have hle : rows p G ≤ rows p H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact hs _ _ e.property.2
  have hrank := Submodule.finrank_mono hle
  rw [← rank_rows,← rank_rows,show (rigidityMatrix G p).rank = _ from hr,← hc] at hrank
  have hlt : H.edgeSet.ncard < G.edgeSet.ncard := by
    unfold H
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x,y) ∈ G.edgeSet from h)
  exact hlt.not_ge (hrank.trans (rank_le_edges H p))
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G : SimpleGraph (Fin n)}

lemma equilibrium (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0) :
    ∑ e ∈ univ ×ˢ univ, w e.1 e.2 • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j, w i j • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h1, zero_mul, sub_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  exact (sum_congr rfl (fun j _ => congrArg (fun a : ℝ => a • half p i j) (sym j i))).trans
    (lone i)

theorem stress_impossible (hr : rankRigid G p) (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0)
    (support : ∀ i j, i ≠ j → ¬G.Adj i j → w i j = 0)
    (x : Fin n) (diag : w x x ≠ 0) : False := by
  have ex : ∃ y, x ≠ y ∧ w x y ≠ 0 := by
    by_contra! h
    have he := h0 x
    rw [sum_eq_single x (fun j _ ne => h j ne.symm) (by simp)] at he
    exact diag he
  obtain ⟨y,ne,nz⟩ := ex
  have a : G.Adj x y := Classical.byContradiction fun h => nz (support x y ne h)
  apply no_redundancy hr hc a
  let H := G.deleteEdges {s(x,y)}
  apply ((rows p H).smul_mem_iff nz).mp
  apply pair_in univ x y (mem_univ _) (mem_univ _) ne (rows p H)
    (fun i j => w i j • bar p i j) _ (equilibrium w sym h0 h1)
  · intro i _ j _ h g
    by_cases eq : i = j
    · subst i; simp
    by_cases adj : G.Adj i j
    · exact (rows p H).smul_mem _ (rows_support H p i j
        (deleteEdges_adj.mpr ⟨adj,fun e => (not_or.mpr ⟨h,g⟩) (Sym2.eq_iff.mp e)⟩))
    simp [support i j eq adj]
  · rw [sym y x,bar_comm]
end Allocation



namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma interpolate (hf : Full univ p) (hn : d + 1 + k = n)
    {S : Finset (Fin n)} (hs : S.card ≤ d + 1) (v : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, b ∈ Null p ∧ ∀ i ∈ S, b i = v i := by
  obtain ⟨T,sub,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simp; omega)
  obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 (fun i => v i)
  exact ⟨b.val,b.property,fun i hi => congrFun hb (⟨i,sub hi⟩ : T)⟩

lemma columns (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ u : Fin d → Fin n → ℝ, (∀ j, u j ∈ Null p) ∧
      ∀ b ∈ Null p, ∃ a : ℝ, ∃ t : Fin d → ℝ, b = a • c + ∑ j, t j • u j := by
  classical
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := d + 1) (by simp; omega)
  let e := T.equivFinOfCardEq ht
  let z : T := e.symm 0
  let w : Fin d → T := fun j => e.symm j.succ
  choose u hu he using fun j : Fin d => interpolate hf hn ht.le
    (fun i => if i = (w j).val then (1 : ℝ) else 0)
  refine ⟨u,hu,?_⟩
  intro b hb
  let a := b z / c z
  let t : Fin d → ℝ := fun j => b (w j) - a * c (w j)
  let r := a • c + ∑ j, t j • u j
  have hr : r ∈ Null p := add_mem ((Null p).smul_mem a hc)
    (Submodule.sum_mem _ fun j _ => (Null p).smul_mem _ (hu j))
  refine ⟨a,t,?_⟩
  suffices eq : (⟨b,hb⟩ : Null p) = ⟨r,hr⟩ from congrArg Subtype.val eq
  apply restrict_inj hf T (by omega)
  funext i
  change b i = a * c i + (∑ j, t j • u j) i
  rw [Finset.sum_apply]
  obtain ⟨l,rfl⟩ := e.symm.surjective i
  cases l using Fin.cases with
  | zero =>
    change b z = a * c z + ∑ j, (t j • u j) z
    have nz : ∀ j, z.val ≠ (w j).val := by
      intro j eq
      exact (Fin.succ_ne_zero j) (e.symm.injective (Subtype.ext eq)).symm
    simp [Pi.smul_apply,he _ _ z.property,nz,a,div_mul_cancel₀ _ (cn _)]
  | succ l =>
    change b (w l) = a * c (w l) + ∑ j, (t j • u j) (w l)
    have ew : ∀ j, (w l).val = (w j).val ↔ l = j :=
      fun j => ⟨fun eq => Fin.succ_injective _ (e.symm.injective (Subtype.ext eq)),
        fun eq => eq ▸ rfl⟩
    simp [Pi.smul_apply,he _ _ (w l).property,ew,t]

end OrthoRep

namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma position (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ q : Rep n d, inGeneralPosition q ∧ ∀ j, (fun i => c i * q i j) ∈ Null p := by
  classical
  obtain ⟨u,hu,span⟩ := columns hf hn hc cn
  let q : Rep n d := fun i j => u j i / c i
  refine ⟨q,?_,fun j => ?_⟩
  · intro S hs
    apply (affineIndependent_iff_of_fintype ℝ _).mpr
    intro w hw he x
    simp only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w (fun i : S => q i.val) hw (0 : Fin d → ℝ),
      vsub_eq_sub,Finset.weightedVSubOfPoint_apply,sub_zero] at he
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : S, (w i / c i) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.val
    have val (b : Fin n → ℝ) : L b = ∑ i : S, (w i / c i) * b i := by
      simp [L,LinearMap.sum_apply]
    have lc : L c = 0 := by
      rw [val]
      simpa only [div_mul_cancel₀ _ (cn _)] using hw
    have lu (j : Fin d) : L (u j) = 0 := by
      rw [val]
      have e := congrFun he j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,q] at e
      rw [← e]
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨b,hb,eb⟩ := interpolate hf hn hs (fun i => if i = x.val then c i else 0)
    obtain ⟨a,t,eq⟩ := span b hb
    have zb : L b = 0 := by
      rw [eq,map_add,map_smul,map_sum]
      simp [lc,lu]
    rw [val,sum_eq_single x] at zb
    · simpa [eb _ x.property,cn] using zb
    · intro i _ ne
      rw [eb _ i.property,ite_eq_right (fun e => ne (Subtype.ext e)),mul_zero]
    simp
  · have eq : (fun i => c i * q i j) = u j := by
      funext i
      exact mul_div_cancel₀ _ (cn i)
    rw [eq]
    exact hu j
end OrthoRep

namespace OrthoRep
open Finset Matrix
variable {n k d : ℕ} {p : Rep n k} {G : SimpleGraph (Fin n)}

lemma linked (h : highConnectivity G d) (hn : d + 1 + k = n) : Linked G k := by
  intro S big A sub ha ne
  have hc : Sᶜ.card ≤ d := by rw [card_compl,Fintype.card_fin]; omega
  have hb : (S \ A).Nonempty := by
    obtain ⟨i,hi,ni⟩ := not_subset.mp (show ¬ S ⊆ A from fun e => ne (Subset.antisymm sub e))
    exact ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
  obtain ⟨i,hi,j,hj,e⟩ := h Sᶜ A (S \ A) hc ha hb disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset sub]; ext; simp)
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,e⟩

lemma balance (p : Rep n k) (c : Fin n → ℝ) (hc : c ∈ Null p)
    (i : Fin n) : ∑ j, c j * (p i ⬝ᵥ p j) = 0 := by
  have h := congrArg (fun v => p i ⬝ᵥ v) (null_sum.mp hc)
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using h

theorem separate (hn : d + 1 + k = n) (hk : 0 < k)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (rig : ∀ q : Rep n d, inGeneralPosition q → rankRigid G q) :
    ¬ highConnectivity G d := by
  intro con
  obtain ⟨r,ho,hf⟩ := construct (linked con hn) univ
  obtain ⟨c,cm,cn⟩ := nonzero_coords hf (by omega)
  obtain ⟨q,gq,col⟩ := position hf hn cm cn
  let w := fun i j => c i * (c j * (r i ⬝ᵥ r j))
  let x : Fin n := ⟨0,by omega⟩
  apply Allocation.stress_impossible (rig q gq) hc w _ _ _ _ x
  · have li := hf {x} (subset_univ _) (by rw [card_singleton]; omega)
    have ne : r x ≠ 0 := LinearIndependent.ne_zero (⟨x,mem_singleton_self _⟩ : ↥({x} : Finset (Fin n))) li
    exact mul_ne_zero (cn _) (mul_ne_zero (cn _) (mt dotProduct_self_eq_zero.mp ne))
  · intro i j
    unfold w
    rw [dotProduct_comm (r i)]
    ring
  · intro i
    simp only [w,← mul_sum,balance r c cm,mul_zero]
  · intro i l
    have h := balance r _ (col l) i
    calc
      _ = c i * ∑ j, c j * q j l * (r i ⬝ᵥ r j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold w
        ring
      _ = 0 := by rw [h,mul_zero]
  · intro i j ne a
    simp only [w,ho _ (mem_univ i) _ (mem_univ j) ne a,mul_zero]

end OrthoRep

end

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
lemma independent_on (hp : inGeneralPosition p) (x : Fin n) (T : Finset (Fin n))
    (hc : T.card = d) (hx : x ∉ T) :
    LinearIndepOn ℝ (fun i => p i - p x) ↑T := by
  let S := insert x T
  let a : S := ⟨x,mem_insert_self _ _⟩
  have h := hp S (by simp [S,hx,hc])
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ _ a).mp h
  let e : T → {i : S // i ≠ a} := fun t =>
    ⟨⟨t.val,mem_insert_of_mem t.property⟩,fun eq =>
      hx ((show t.val = x from congrArg Subtype.val eq) ▸ t.property)⟩
  exact li.comp e (fun _ _ eq => Subtype.ext (congrArg (fun i => i.val.val) eq))
theorem stress (hp : inGeneralPosition p) (W : Finset (Fin n)) (hw : W.card = d+2) :
    ∃ c : Fin n → ℝ, (∀ i ∈ W, c i ≠ 0) ∧
      ∑ i ∈ W, c i = 0 ∧ ∑ i ∈ W, c i • p i = 0 := by
  classical
  let a := fun i => (p i, (1:ℝ))
  have hdep : ¬ LinearIndepOn ℝ a ↑W := by
    intro hi
    have h := LinearIndependent.fintype_card_le_finrank hi
    simp [Module.finrank_prod,hw] at h
  obtain ⟨c,hc,j,hj,hne⟩ := not_linearIndepOn_finset_iff.mp hdep
  have h0 : ∑ i ∈ W, c i = 0 := by
    simpa [a,Prod.snd_sum] using congrArg Prod.snd hc
  have h1 : ∑ i ∈ W, c i • p i = 0 := by
    simpa [a,Prod.fst_sum] using congrArg Prod.fst hc
  refine ⟨c,?_,h0,h1⟩
  intro i hi hz
  have hij : j ≠ i := by rintro rfl; contradiction
  let S := W.erase i
  have hjS : j ∈ S := mem_erase.mpr ⟨hij,hj⟩
  have hs : S.card = d+1 := by simp [S,card_erase_of_mem hi,hw]
  have hsum : ∑ k ∈ S, c k = 0 := by
    rw [← add_sum_erase W c hi,hz,zero_add] at h0
    exact h0
  have he : ∑ k ∈ S, c k • (p k - p j) = 0 := by
    rw [← add_sum_erase W (fun k => c k • p k) hi,hz,zero_smul,zero_add] at h1
    change ∑ k ∈ S, c k • p k = 0 at h1
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hsum,h1,zero_smul,sub_zero]
  rw [← add_sum_erase S _ hjS,sub_self,smul_zero,zero_add] at he
  have hk := independent_on hp j (S.erase j)
    (by rw [card_erase_of_mem hjS,hs]; omega) (notMem_erase _ _)
  have hzero := linearIndepOn_finset_iff.mp hk c he
  rw [← add_sum_erase S c hjS,sum_eq_zero hzero,add_zero] at hsum
  exact hne hsum
end Allocation


namespace Allocation
open Finset
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)
lemma stress_cancel (W : Finset (Fin n)) (c : Fin n → ℝ)
    (h0 : ∑ i ∈ W, c i = 0) (h1 : ∑ i ∈ W, c i • p i = 0) :
    ∑ e ∈ W ×ˢ W, (c e.1 * c e.2) • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j ∈ W, (c i * c j) • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · have h2 := congrFun h1 z.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply,
        mul_assoc]
      rw [← mul_sum]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h2, zero_mul, sub_zero, mul_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by simpa only [mul_comm] using lone i

end Allocation
namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
lemma clique_in (hp : inGeneralPosition p) (W : Finset (Fin n)) (hw : W.card = d+2)
    (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y)
    (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → bar p i j ∈ L) :
    bar p x y ∈ L := by
  obtain ⟨c,hc,h0,h1⟩ := stress hp W hw
  apply (L.smul_mem_iff (mul_ne_zero (hc x hx) (hc y hy))).mp
  refine pair_in W x y hx hy hne L (fun i j => (c i * c j) • bar p i j)
    ?_ (stress_cancel p W c h0 h1) ?_
  · rw [mul_comm,bar_comm]
  · intro i hi j hj a b
    apply L.smul_mem
    by_cases hij : i = j
    · subst j
      simp
    exact h i hi j hj hij a b

theorem supported.fill {G H : SimpleGraph (Fin n)} {L : Submodule ℝ (Vec n d)}
    (hG : supported p G L) (hp : inGeneralPosition p) (e : fills (d+2) G H) :
    supported p H L := by
  obtain ⟨x,y,hne,_,he,W,hw,hx,hy,hW⟩ := e
  have hxy : bar p x y ∈ L := by
    apply clique_in hp W hw x y hx hy hne
    intro i hi j hj hij h1 h2
    exact hG i j (((he i j).mp (hW i hi j hj hij)).resolve_right (not_or.mpr ⟨h1,h2⟩))
  intro i j hij
  rcases (he i j).mp hij with hij|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hG i j hij
  · exact hxy
  · rw [bar_comm]
    exact hxy

theorem full_support {G : SimpleGraph (Fin n)} (hp : inGeneralPosition p)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    supported p ⊤ (rows p G) := by
  generalize (⊤ : SimpleGraph (Fin n)) = H at path ⊢
  induction path with
  | refl => exact rows_support G p
  | tail _ e ih => exact ih.fill hp e

end Allocation

namespace Allocation
open Finset Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def atVertex (L : Submodule ℝ (Vec n d)) (x : Fin n) : L →ₗ[ℝ] (Fin d → ℝ) where
  toFun v j := -v.val (x,j)
  map_add' := by intros; ext; simp [add_comm]
  map_smul' := by intros; ext; simp

lemma projected_rank (hp : inGeneralPosition p) (hn : d < n)
    (L : Submodule ℝ (Vec n d)) (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (h : ∀ i ∈ S, bar p x i ∈ L) :
    min d S.card ≤ finrank ℝ (LinearMap.range (atVertex L x)) := by
  classical
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (min_le_right d S.card)
  have hs : T ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact hx (hT hi),mem_univ _⟩
  obtain ⟨U,htu,hu,huc⟩ := exists_subsuperset_card_eq hs
    (hc.le.trans (min_le_left _ _)) (by simp; omega : d ≤ (univ.erase x).card)
  have hind := independent_on hp x U huc (fun e => notMem_erase x _ (hu e))
  have hli : LinearIndependent ℝ (fun i : T => p i - p x) :=
    hind.mono (show (T : Set (Fin n)) ⊆ U from fun _ hi => htu hi)
  have hle : Submodule.span ℝ (Set.range (fun i : T => p i - p x)) ≤
      LinearMap.range (atVertex L x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : x ≠ i.val := (mem_erase.mp (hs i.property)).1.symm
    refine ⟨⟨_, h i (hT i.property)⟩,?_⟩
    ext j
    simp [atVertex, bar, half, he]
  have b := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli,Fintype.card_coe,hc] at b

theorem rank_lower_aux (hp : inGeneralPosition p) (hn : d < n)
    (S : Finset (Fin n)) (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ L) :
    d * S.card + (d+1-S.card).choose 2 ≤ finrank ℝ L + (d+1).choose 2 := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert x S hx ih =>
    let f := atVertex L x
    have hr := projected_rank hp hn L x S hx
      (fun i hi => h x (mem_insert_self _ _) i (mem_insert_of_mem hi))
    let K := (LinearMap.ker f).map L.subtype
    have hk : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ K := by
      intro i hi j hj
      have hxi : x ≠ i := by rintro rfl; contradiction
      have hxj : x ≠ j := by rintro rfl; contradiction
      refine ⟨⟨_, h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hxi,hxj]
    have hb := ih K hk
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change min d S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.mul_succ]
    have he : (d+1-S.card).choose 2 = (d+1-(S.card+1)).choose 2 + (d-S.card) := by
      by_cases hsd : S.card ≤ d
      · rw [show d+1-S.card = (d-S.card)+1 by omega,
            show d+1-(S.card+1) = d-S.card by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        exact Nat.add_comm _ _
      · rw [show d+1-S.card = 0 by omega,show d+1-(S.card+1) = 0 by omega,
            show d-S.card = 0 by omega]; simp
    omega
end Allocation

namespace Allocation
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
open SimpleGraph
lemma rank_lower {G : SimpleGraph (Fin n)} (hp : inGeneralPosition p)
    (hn : d < n) (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ (rigidityMatrix G p).rank := by
  have h := rank_lower_aux hp hn Finset.univ (rows p G) (by
    intro i _ j _
    by_cases h : i = j
    · subst j; simp
    exact full_support hp path i j h)
  rw [Finset.card_univ,Fintype.card_fin,← rank_rows] at h
  omega

end Allocation
namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ}

end Allocation

namespace AnyDim
open Finset Filter Topology Module
abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Ambient (d : ℕ) := Point d × ℝ
variable {n d : ℕ}

lemma avoid (p : Fin n → (Point d)) : ∃ a : (Point d), ∀ T : Finset (Fin n), T.card ≤ d →
    (a,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (p i,(1:ℝ))) '' (T : Set (Fin n))) := by
  classical
  let I := {T : Finset (Fin n) // T.card ≤ d}
  let b := fun i => (p i,(1:ℝ))
  let L := fun i : I => Submodule.span ℝ (b '' (i.val : Set (Fin n)))
  let U := fun i : I => (L i : Set (Ambient d))ᶜ
  have op (i : I) : IsOpen (U i) := (L i).closed_of_finiteDimensional.isOpen_compl
  have dense (i : I) : Dense (U i) := by
    have h : L i ≠ ⊤ := by
      intro e
      have a : finrank ℝ (L i) ≤ d :=
        (finrank_span_le_ncard _ (Set.toFinite _)).trans
          ((Set.ncard_image_le (Set.toFinite _)).trans (by simpa using i.property))
      rw [e] at a
      simp [Point,finrank_prod] at a
    obtain ⟨v,hv⟩ := SetLike.exists_notMem_of_ne_top (L i) h rfl
    intro x
    by_cases hx : x ∈ L i
    · rw [mem_closure_iff]
      intro V ho hxv
      have c : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ V :=
        c.continuousAt.continuousWithinAt (ho.mem_nhds (by simpa using hxv))
      obtain ⟨t,ht,ne⟩ := (ev.and self_mem_nhdsWithin).exists
      refine ⟨_,ht,?_⟩
      intro hy
      exact hv (((L i).smul_mem_iff (show t ≠ 0 from ne)).mp
        (((L i).add_mem_iff_right hx).mp hy))
    exact subset_closure (show x ∈ U i from hx)
  have dd := dense_iInter_of_isOpen op dense
  obtain ⟨w,nw,hw⟩ := dd.inter_open_nonempty {w : (Ambient d) | w.2 ≠ 0}
    (isOpen_ne_fun continuous_snd continuous_const) ⟨(0,1),one_ne_zero⟩
  have ne : w.2 ≠ 0 := nw
  refine ⟨w.2⁻¹ • w.1,fun T ht h => ?_⟩
  have eq : (w.2⁻¹ • w.1,(1:ℝ)) = w.2⁻¹ • w := by
    ext <;> simp [ne]
  rw [eq] at h
  exact (Set.mem_iInter.mp hw ⟨T,ht⟩) (((L ⟨T,ht⟩).smul_mem_iff (inv_ne_zero ne)).mp h)

def GP (p : Fin n → (Point d)) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ d+1 →
    LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (T : Set (Fin n))

lemma equiv_gp (p : Fin n → (Point d)) (T : Finset (Fin n)) :
    AffineIndependent ℝ (fun i : T => p i.val) ↔
    LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (T : Set (Fin n)) := by
  change _ ↔ LinearIndependent ℝ (fun i : T => (p i.val,(1:ℝ)))
  rw [affineIndependent_iff_of_fintype,Fintype.linearIndependent_iff]
  constructor
  · intro h w he
    have hz : ∑ i, w i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd he
    apply h w hz
    rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hz (0 : (Point d))]
    simpa [Prod.fst_sum,weightedVSubOfPoint_apply] using congrArg Prod.fst he
  intro h w hz he
  rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hz (0 : (Point d))] at he
  apply h w
  apply Prod.ext
  · simpa [Prod.fst_sum,weightedVSubOfPoint_apply] using he
  simpa [Prod.snd_sum] using hz

end AnyDim

namespace AnyDim
open Finset
variable {n d : ℕ} {p : Fin n → (Point d)} {S : Finset (Fin n)}

lemma grow (gp : GP p S) (x : Fin n) :
    ∃ q : Fin n → (Point d), GP q (insert x S) ∧ ∀ i ∈ S, q i = p i := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨p,by rwa [insert_eq_of_mem hx],fun _ _ => rfl⟩
  obtain ⟨v,hv⟩ := avoid p
  let q := Function.update p x v
  have same : ∀ i ∈ S, q i = p i := fun i hi =>
    Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hi)) _ _
  refine ⟨q,?_,same⟩
  intro T ht hc
  let U := T.erase x
  have sub : U ⊆ S := fun i hi => (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left
    (mem_erase.mp hi).1
  have eq : Set.EqOn (fun i => (p i,(1:ℝ))) (fun i => (q i,(1:ℝ))) (U : Set (Fin n)) :=
    fun i hi => Prod.ext (same i (sub hi)).symm rfl
  have li := (gp U sub ((card_le_card (erase_subset _ _)).trans hc)).congr eq
  by_cases e : x ∈ T
  · have he : (q x,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (q i,(1:ℝ))) '' (U : Set (Fin n))) := by
      rw [← eq.image_eq,show q x = v by simp [q]]
      exact hv U (by unfold U; rw [card_erase_of_mem e]; omega)
    have a := li.insert (x := x) he
    rw [← coe_insert,show insert x U = T from insert_erase e] at a
    exact a
  rwa [show U = T from erase_eq_of_notMem e] at li

theorem extend (gp : GP p S) : ∃ q : Fin n → (Point d), GP q univ ∧ ∀ i ∈ S, q i = p i := by
  suffices h : ∀ T : Finset (Fin n), ∃ q : Fin n → (Point d),
      GP q (S ∪ T) ∧ ∀ i ∈ S, q i = p i by simpa [show S ∪ univ = univ by ext; simp] using h univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨p,by simpa using gp,fun _ _ => rfl⟩
  | @insert x T _ ih =>
    obtain ⟨q,hq,eq⟩ := ih
    obtain ⟨r,hr,er⟩ := grow hq x
    rw [union_insert]
    exact ⟨r,hr,fun i hi => (er i (mem_union_left _ hi)).trans (eq i hi)⟩

lemma gp_exists (n d : ℕ) : ∃ p : Fin n → (Point d), GP p univ := by
  have h : GP (0 : Fin n → (Point d)) ∅ := by
    intro T ht _
    rw [subset_empty.mp ht,coe_empty]
    exact linearIndepOn_empty _ _
  obtain ⟨p,hp,_⟩ := extend h
  exact ⟨p,hp⟩

end AnyDim

namespace Atoms
open Allocation Finset
variable {d n : ℕ} {G : SimpleGraph (Fin n)}

lemma min_rank (hn : d < n) (hg : minimalSat (d+2) G)
    {p : Fin n → Fin d → ℝ} (hp : inGeneralPosition p) : rankRigid G p := by
  have hc : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hg.2
  exact le_antisymm ((rank_le_edges G p).trans hc.le) (rank_lower hp hn hg.1)

lemma lower (hn : d < n) (h : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ G.edgeSet.ncard := by
  obtain ⟨p,hp⟩ := AnyDim.gp_exists n d
  have h0 : inGeneralPosition p := fun S hs =>
    (AnyDim.equiv_gp p S).mpr (hp S (subset_univ _) hs)
  exact (rank_lower h0 hn h).trans (rank_le_edges G p)

lemma find_cut (hn : d+2 ≤ n) (hg : minimalSat (d+2) G) :
    ∃ S U V, splitAt G d S U V := by
  classical
  have hc : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hg.2
  have h := OrthoRep.separate (d := d) (k := n-d-1) (by omega) (by omega)
    hc (fun _ hp => min_rank (by omega) hg hp)
  unfold highConnectivity at h
  push Not at h
  obtain ⟨S,A,B,hs,⟨a,ha⟩,⟨b,hb⟩,dis,cover,apart⟩ := h
  have pa : a ∉ S := (mem_sdiff.mp (cover ▸ mem_union_left B ha : a ∈ univ \ S)).2
  have pb : b ∉ S := (mem_sdiff.mp (cover ▸ mem_union_right A hb : b ∈ univ \ S)).2
  have ab : a ≠ b := fun e => disjoint_left.mp dis ha (e.symm ▸ hb)
  obtain ⟨T,st,sub,ct⟩ := exists_subsuperset_card_eq (t := ({a,b} : Finset (Fin n))ᶜ)
    (s := S) (by
      intro i hi
      simp only [mem_compl,mem_insert,mem_singleton]
      grind) hs (by rw [card_compl,Fintype.card_fin];simp [ab];omega)
  have nt : a ∉ T := fun he => (mem_compl.mp (sub he)) (by simp)
  have mt : b ∉ T := fun he => (mem_compl.mp (sub he)) (by simp)
  refine ⟨T,A ∪ T,B ∪ T,ct,?_,?_,⟨a,mem_sdiff.mpr ⟨mem_union_left _ ha,nt⟩⟩,
    ⟨b,mem_sdiff.mpr ⟨mem_union_left _ hb,mt⟩⟩,?_⟩
  · ext i
    have all : i ∈ T ∨ i ∈ A ∨ i ∈ B := by
      by_cases e : i ∈ S
      · exact .inl (st e)
      exact .inr (mem_union.mp (cover.symm ▸ mem_sdiff.mpr ⟨mem_univ _,e⟩))
    simp only [mem_union,mem_univ]
    tauto
  · ext i
    simp only [mem_union,mem_inter]
    have hh : i ∈ A → i ∈ B → False := fun ha hb => disjoint_left.mp dis ha hb
    tauto
  intro i hi j hj
  exact apart _ ((mem_union.mp (mem_sdiff.mp hi).1).resolve_right (mem_sdiff.mp hi).2)
    _ ((mem_union.mp (mem_sdiff.mp hj).1).resolve_right (mem_sdiff.mp hj).2)

theorem divide (hn : d+2 ≤ n) (hg : minimalSat (d+2) G) :
    ∃ S U V F, splitAt G d S U V ∧ F ⊆ missing G S ∧
      minimalSat (d+2) (sideGraph G U F) ∧
      minimalSat (d+2) (sideGraph G V (missing G S \ F)) := by
  obtain ⟨S,U,V,hs⟩ := find_cut hn hg
  obtain ⟨F,hf,hu,hv,_⟩ := build hg.1 hs
  have h1 := side_large hs
  have h2 := side_large (splitAt_swap hs)
  have a := percolate (card_pos.mp (by omega)) hu
  have b := percolate (card_pos.mp (by omega)) hv
  obtain ⟨cu,cv⟩ := balance hg hs hf (lower h1 a) (lower h2 b)
  exact ⟨S,U,V,F,hs,hf,⟨a,by simpa using cu⟩,⟨b,by simpa using cv⟩⟩
end Atoms

namespace Atoms
open Finset Allocation
variable {m n d : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
  {f : Fin m → Fin n} {W : Finset (Fin n)}

structure Lift (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (f : Fin m → Fin n) : Prop where
  inj : Function.Injective f
  mem : ∀ i, f i ∈ W
  onto : ∀ x ∈ W, ∃ i, f i = x
  adj : ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)

lemma map_missing (a : Lift G H W f) (S : Finset (Fin m)) :
    missing H (S.image f) = Sym2.map f '' missing G S := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,ne,g,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨s(i,j),(miss_iff _ _).mpr ⟨hi,hj,fun h => ne (congrArg _ h),
      fun h => g ((a.adj i j).mp h)⟩,rfl⟩
  rintro ⟨_,⟨i,hi,j,hj,ne,g,rfl⟩,rfl⟩
  exact ⟨f i,mem_image_of_mem f hi,f j,mem_image_of_mem f hj,a.inj.ne ne,
    fun h => g ((a.adj i j).mpr h),rfl⟩

lemma Lift.side (a : Lift G H W f) (U : Finset (Fin m)) (F : Set (Sym2 (Fin m))) :
    Lift (sideGraph G U F) (attachEdges H (Sym2.map f '' F)) (U.image f) (f ∘ loc U) := by
  refine ⟨a.inj.comp (loc U).injective,fun i => mem_image_of_mem _ (loc_mem U i),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl⟩ := exists_loc hy
    exact ⟨i,rfl⟩
  intro i j
  have b : s(f (loc U i),f (loc U j)) ∈ Sym2.map f '' F ↔ s(loc U i,loc U j) ∈ F :=
    by
      change Sym2.map f s(loc U i,loc U j) ∈ Sym2.map f '' F ↔ _
      exact (Sym2.map.injective a.inj).mem_set_image
  change i ≠ j ∧ (G.Adj (loc U i) (loc U j) ∨ _) ↔
    f (loc U i) ≠ f (loc U j) ∧ (H.Adj _ _ ∨ s(f (loc U i),f (loc U j)) ∈ _)
  rw [b,a.adj,a.inj.ne_iff,(loc U).injective.ne_iff]
  rfl

lemma Lift.cut (a : Lift G H W f) {S U V : Finset (Fin m)} (h : splitAt G d S U V) :
    (S.image f).card = d ∧ U.image f ∪ V.image f = W ∧
    U.image f ∩ V.image f = S.image f ∧ (U.image f \ S.image f).Nonempty ∧
    (V.image f \ S.image f).Nonempty ∧
    ∀ x ∈ U.image f \ S.image f, ∀ y ∈ V.image f \ S.image f, ¬ H.Adj x y := by
  obtain ⟨s,c,t,⟨i,hi⟩,⟨j,hj⟩,apart⟩ := h
  rw [card_image_of_injective _ a.inj,← image_union,c,← image_inter _ _ a.inj,t,
    ← image_sdiff _ _ a.inj,← image_sdiff _ _ a.inj]
  refine ⟨s,?_,rfl,⟨_,mem_image_of_mem f hi⟩,⟨_,mem_image_of_mem f hj⟩,?_⟩
  · ext x
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨k,rfl⟩;exact a.mem k,a.onto x⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact fun g => apart _ hi _ hj ((a.adj i j).mpr g)
end Atoms

namespace Atoms
open Finset
variable {A B : Type} {r : ℕ}

lemma fills_iso (e : A ≃ B) {G H : SimpleGraph A} (h : fills r G H) :
    fills r (G.comap e.symm) (H.comap e.symm) := by
  obtain ⟨x,y,xy,g,t,S,c,a,b,p⟩ := h
  refine ⟨e x,e y,e.injective.ne xy,?_,?_,S.map e.toEmbedding,by simpa using c,
    mem_map_of_mem _ a,mem_map_of_mem _ b,?_⟩
  · change ¬ G.Adj (e.symm (e x)) (e.symm (e y))
    simpa using g
  · intro u v
    change H.Adj (e.symm u) (e.symm v) ↔ G.Adj (e.symm u) (e.symm v) ∨ _
    simp only [t,e.symm_apply_eq]
  intro u hu v hv ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  change H.Adj (e.symm (e i)) (e.symm (e j))
  simpa using p i hi j hj (fun h => ne (congrArg e h))

lemma minimal_iso [Fintype A] [Fintype B] (e : A ≃ B)
    {G : SimpleGraph A} {H : SimpleGraph B} (h : minimalSat r G)
    (p : ∀ i j, G.Adj i j ↔ H.Adj (e i) (e j)) : minimalSat r H := by
  constructor
  · have path : ∀ {K : SimpleGraph A}, Relation.ReflTransGen (fills r) G K →
        Relation.ReflTransGen (fills r) (G.comap e.symm) (K.comap e.symm) := by
      intro K a
      induction a with
      | refl => exact .refl
      | tail _ b ih => exact ih.tail (fills_iso e b)
    have f : G.comap e.symm = H := by
      ext i j
      change G.Adj (e.symm i) (e.symm j) ↔ _
      simp [p]
    have t : (⊤ : SimpleGraph A).comap e.symm = ⊤ := by
      ext i j
      exact e.symm.injective.ne_iff
    simpa only [f,t] using path h.1
  have eq : H.edgeSet = Sym2.map e '' G.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ i j =>
      constructor
      · intro a
        refine ⟨s(e.symm i,e.symm j),?_,by simp⟩
        exact (p _ _).mpr (by simpa using (show H.Adj i j from a))
      rintro ⟨z,hz,hz'⟩
      rw [← hz']
      induction z using Sym2.ind with
      | _ x y => exact (p x y).mp hz
  rw [eq,Set.ncard_image_of_injective _ (Sym2.map.injective e.injective),h.2,
    Fintype.card_congr e]

lemma on_image {n : ℕ} [Fintype A] {G : SimpleGraph A} {H : SimpleGraph (Fin n)}
    {W : Finset (Fin n)} (f : A → Fin n) (hf : Function.Injective f)
    (mem : ∀ i, f i ∈ W) (onto : ∀ x ∈ W, ∃ i, f i = x)
    (h : minimalSat r G) (p : ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) :
    minimalOn r H W := by
  let g : A → (W : Set (Fin n)) := fun i => ⟨f i,mem i⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ a => hf (congrArg Subtype.val a),?_⟩
    intro x
    obtain ⟨i,hi⟩ := onto x x.prop
    exact ⟨i,Subtype.ext hi⟩
  exact minimal_iso (Equiv.ofBijective g bij) h p
end Atoms

namespace Atoms
open Allocation Finset
variable {n d : ℕ}

lemma decompose (m : ℕ) (hm : d < m)
    (G : SimpleGraph (Fin m)) (hg : minimalSat (d+2) G)
    (H : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (f : Fin m → Fin n) (a : Lift G H W f) :
    ∃ L, Leaves (d+2) H W L := by
  have hw := on_image f a.inj a.mem a.onto hg a.adj
  by_cases small : m = d+1
  · refine ⟨_,.leaf ?_ hw⟩
    have e : W = univ.image f := by
      ext i
      simp only [mem_image,mem_univ,true_and]
      exact ⟨a.onto i,by rintro ⟨j,rfl⟩;exact a.mem j⟩
    rw [e,card_image_of_injective _ a.inj,card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,U,V,F,t,b,u,v⟩ := divide (by omega) hg
  obtain ⟨s,c,k,l,r,w⟩ := a.cut t
  have left := side_large t
  have right := side_large (splitAt_swap t)
  have count := card_union_add_card_inter U V
  rw [t.2.1,t.2.2.1,t.1,card_univ,Fintype.card_fin] at count
  obtain ⟨L,p⟩ := decompose U.card left _ u _ _ _ (a.side U F)
  obtain ⟨M,q⟩ := decompose V.card right _ v _ _ _ (a.side V (missing G S \ F))
  refine ⟨L + M,.split (F := Sym2.map f '' F) hw s c k l r w ?_ p ?_⟩
  · rw [map_missing a]
    exact Set.image_mono b
  rw [map_missing a,← Set.image_sdiff (Sym2.map.injective a.inj)]
  exact q
termination_by m
decreasing_by
  all_goals
    have z := card_union_add_card_inter U V
    rw [t.2.1,t.2.2.1,t.1,card_univ,Fintype.card_fin] at z
    omega

lemma exists_leaves {r : ℕ} (hr : 4 ≤ r) (hn : r-1 ≤ n)
    {G : SimpleGraph (Fin n)} (hg : minimalSat r G) :
    ∃ L, Leaves r G univ L := by
  obtain ⟨d,rfl⟩ : ∃ d, r = d+2 := ⟨r-2,by omega⟩
  exact decompose n (by omega) G hg G univ id
    ⟨Function.injective_id,mem_univ,fun x _ => ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩
end Atoms

namespace Atoms
open Finset
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
    {L M : Multiset (Finset (Fin n))}

lemma leaf_info (hr : 4 ≤ r) (h : Leaves r G W L) :
    minimalOn r G W ∧ r-1 ≤ W.card ∧ L.card + r = W.card + 2 ∧
    (∀ A ∈ L, A ⊆ W ∧ A.card = r-1) ∧ L.Nodup := by
  classical
  induction h with
  | @leaf G W size good =>
    refine ⟨good,size.ge,?_,?_,Multiset.nodup_singleton _⟩
    · rw [Multiset.card_singleton];omega
    intro A ha
    rw [Multiset.mem_singleton] at ha
    subst A
    exact ⟨by rfl,size⟩
  | @split G W U V S F L M good sep cover meet _ _ _ _ _ _ a b =>
    obtain ⟨_,u,c,l,nl⟩ := a
    obtain ⟨_,v,e,m,nm⟩ := b
    have f := card_union_add_card_inter U V
    rw [cover,meet] at f
    refine ⟨good,by omega,?_,?_,?_⟩
    · rw [Multiset.card_add];omega
    · intro A ha
      rw [← cover]
      rcases Multiset.mem_add.mp ha with i|i
      · exact ⟨(l A i).1.trans subset_union_left,(l A i).2⟩
      exact ⟨(m A i).1.trans subset_union_right,(m A i).2⟩
    rw [Multiset.nodup_add]
    refine ⟨nl,nm,Multiset.disjoint_left.mpr ?_⟩
    intro A ha hb
    have sub : A ⊆ U ∩ V := subset_inter (l A ha).1 (m A hb).1
    have := card_le_card sub
    rw [meet,sep,(l A ha).2] at this
    omega

lemma leaf_disjoint (hr : 4 ≤ r) (sep : (U ∩ V).card = r-2)
    {H : SimpleGraph (Fin n)} (a : Leaves r G U L) (b : Leaves r H V M) :
    Disjoint L.toFinset M.toFinset := by
  apply disjoint_left.mpr
  intro A h k
  obtain ⟨u,c⟩ := (leaf_info hr a).2.2.2.1 A (Multiset.mem_toFinset.mp h)
  obtain ⟨v,_⟩ := (leaf_info hr b).2.2.2.1 A (Multiset.mem_toFinset.mp k)
  have := card_le_card (subset_inter u v)
  omega

end Atoms

namespace Atoms
open Finset
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}

lemma small_top {A : Type} [Fintype A] {H : SimpleGraph A}
    (h : Relation.ReflTransGen (fills r) H ⊤) (c : Fintype.card A < r) : H = ⊤ := by
  rcases h.cases_head with e|⟨K,⟨_,_,_,_,_,S,hs,_⟩,_⟩
  · exact e
  have := card_le_univ S
  omega

lemma clique (hr : 4 ≤ r) (size : W.card = r-1) (good : minimalOn r G W)
    {x y : Fin n} (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) : G.Adj x y := by
  have e := small_top good.1 (by simp [size];omega)
  change (G.induce (W : Set (Fin n))).Adj ⟨x,hx⟩ ⟨y,hy⟩
  rw [e]
  exact fun h => ne (congrArg Subtype.val h)

lemma covers {L : Multiset (Finset (Fin n))} (h : Leaves r G W L) :
    L.toFinset.biUnion id = W := by
  induction h with
  | leaf => simp
  | split _ _ cover _ _ _ _ _ _ _ a b => rw [Multiset.toFinset_add,union_biUnion,a,b,cover]

end Atoms

namespace Atoms
open Finset
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
  {L M : Multiset (Finset (Fin n))} {B C : Finset (Finset (Fin n))}

abbrev supp (B : Finset (Finset (Fin n))) := B.biUnion id

def TightInfo (r : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Finset (Fin n))) : Prop :=
  B.card + (r-2) ≤ (supp B).card ∧
  ((supp B).card = B.card + (r-2) → ∀ x ∈ supp B, ∀ y ∈ supp B, G.Adj x y →
    ∃ A ∈ B, x ∈ A ∧ y ∈ A)

lemma TightInfo.down {H : SimpleGraph (Fin n)} (a : TightInfo r H B) (le : G ≤ H) :
    TightInfo r G B := ⟨a.1,fun h x hx y hy g => a.2 h x hx y hy (le g)⟩

lemma attach_le (F : Set (Sym2 (Fin n))) : G ≤ attachEdges G F :=
  fun _ _ h => ⟨h.ne,.inl h⟩

lemma support_sub (hr : 4 ≤ r) (h : Leaves r G W L) (b : B ⊆ L.toFinset) :
    supp B ⊆ W := by
  intro x hx
  obtain ⟨A,ha,i⟩ := mem_biUnion.mp hx
  exact ((leaf_info hr h).2.2.2.1 A (Multiset.mem_toFinset.mp (b ha))).1 i

lemma tight_union (a : TightInfo r G B) (b : TightInfo r G C)
    (dis : Disjoint B C) (u : supp B ⊆ U) (v : supp C ⊆ V)
    (sep : S.card = r-2) (meet : U ∩ V = S)
    (apart : ∀ x ∈ U \ S, ∀ y ∈ V \ S, ¬G.Adj x y) : TightInfo r G (B ∪ C) := by
  have i : supp B ∩ supp C ⊆ S := meet ▸ inter_subset_inter u v
  have j := card_le_card i
  have k := card_union_add_card_inter (supp B) (supp C)
  have h := a.1
  have l := b.1
  have e : supp (B ∪ C) = supp B ∪ supp C := union_biUnion
  unfold TightInfo
  rw [e,card_union_of_disjoint dis]
  refine ⟨by omega,?_⟩
  intro eq x hx y hy g
  have same := eq_of_subset_of_card_le i (by omega)
  have cross : ∀ z ∈ supp B, ∀ t ∈ supp C, G.Adj z t → z ∈ supp C ∨ t ∈ supp B := by
    intro z hz t ht adj
    by_contra! bad
    exact apart z (mem_sdiff.mpr ⟨u hz,fun m => bad.1 (mem_inter.mp (same.symm ▸ m)).2⟩)
      t (mem_sdiff.mpr ⟨v ht,fun m => bad.2 (mem_inter.mp (same.symm ▸ m)).1⟩) adj
  have pairs : (x ∈ supp B ∧ y ∈ supp B) ∨ (x ∈ supp C ∧ y ∈ supp C) := by
    rw [mem_union] at hx hy
    have q := g.symm
    grind
  rcases pairs with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨A,hA,p'⟩ := a.2 (by omega) x p y q g
    exact ⟨A,mem_union_left _ hA,p'⟩
  obtain ⟨A,hA,p'⟩ := b.2 (by omega) x p y q g
  exact ⟨A,mem_union_right _ hA,p'⟩

lemma tight (hr : 4 ≤ r) (h : Leaves r G W L) (b : B ⊆ L.toFinset)
    (ne : B.Nonempty) : TightInfo r G B := by
  induction h generalizing B with
  | @leaf G W size good =>
    have e : B = {W} := by
      simp only [Multiset.toFinset_singleton] at b
      exact eq_singleton_iff_unique_mem.mpr ⟨by
        obtain ⟨x,hx⟩ := ne
        have := mem_singleton.mp (b hx)
        exact this ▸ hx,fun _ hx => mem_singleton.mp (b hx)⟩
    subst B
    simp [TightInfo,supp,size]
    exact ⟨by omega,fun _ _ h _ k _ => ⟨h,k⟩⟩
  | @split G W U V S F L M good sep cover meet _ _ apart _ left right a c =>
    rw [Multiset.toFinset_add] at b
    by_cases i : (B ∩ L.toFinset).Nonempty
    · by_cases j : (B ∩ M.toFinset).Nonempty
      · have eq : B = (B ∩ L.toFinset) ∪ (B ∩ M.toFinset) := by
          rw [← inter_union_distrib_left,inter_eq_left.mpr b]
        have dis := leaf_disjoint hr (meet.symm ▸ sep : (U ∩ V).card = r-2) left right
        rw [eq]
        exact tight_union ((a inter_subset_right i).down (attach_le _))
          ((c inter_subset_right j).down (attach_le _))
          (dis.mono inter_subset_right inter_subset_right)
          (support_sub hr left inter_subset_right) (support_sub hr right inter_subset_right)
          sep meet apart
      exact (a (fun x hx => (mem_union.mp (b hx)).resolve_right
        (fun e => j ⟨x,mem_inter.mpr ⟨hx,e⟩⟩)) ne).down (attach_le _)
    exact (c (fun x hx => (mem_union.mp (b hx)).resolve_left
      (fun e => i ⟨x,mem_inter.mpr ⟨hx,e⟩⟩)) ne).down (attach_le _)
end Atoms

namespace Atoms
open Finset Allocation
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
  {L : Multiset (Finset (Fin n))} {x y : Fin n}

def linked (r : ℕ) (D : Finset (Finset (Fin n))) (x y : Fin n) : Prop :=
  ∀ B ⊆ D, (supp B).card = B.card + (r-2) → x ∈ supp B → y ∈ supp B →
    ∃ A ∈ B, x ∈ A ∧ y ∈ A

lemma linked.mono {B C : Finset (Finset (Fin n))} (h : linked r B x y) (s : C ⊆ B) :
    linked r C x y := fun D b => h D (b.trans s)

lemma together (hr : 4 ≤ r) (h : Leaves r G W L) (hx : x ∈ W) (hy : y ∈ W)
    (a : linked r L.toFinset x y) : ∃ A ∈ L, x ∈ A ∧ y ∈ A := by
  have t := leaf_info hr h
  have count := t.2.2.1
  have e : supp L.toFinset = W := covers h
  obtain ⟨A,hA,k⟩ := a _ (Subset.refl _) (by
    rw [e,Multiset.toFinset_card_of_nodup t.2.2.2.2];omega) (e.symm ▸ hx) (e.symm ▸ hy)
  exact ⟨A,Multiset.mem_toFinset.mp hA,k⟩

lemma recover (hr : 4 ≤ r) (h : Leaves r G W L) (hx : x ∈ W) (hy : y ∈ W)
    (ne : x ≠ y) (a : linked r L.toFinset x y) : G.Adj x y := by
  induction h with
  | leaf size good => exact clique hr size good hx hy ne
  | @split G W U V S F L M good sep cover meet l r' apart hf left right u v =>
    obtain ⟨A,hA,i,j⟩ := together hr
      (.split good sep cover meet l r' apart hf left right) hx hy a
    rw [Multiset.toFinset_add] at a
    have p : x ∈ U → y ∈ U → G.Adj x y ∨ s(x,y) ∈ F :=
      fun m k => (u m k (a.mono subset_union_left)).2
    have q : x ∈ V → y ∈ V → G.Adj x y ∨ s(x,y) ∈ missing G S \ F :=
      fun m k => (v m k (a.mono subset_union_right)).2
    by_contra bad
    have z : s(x,y) ∈ missing G S := by
      rcases Multiset.mem_add.mp hA with m|m
      · have b := ((leaf_info hr left).2.2.2.1 _ m).1
        exact hf ((p (b i) (b j)).resolve_left bad)
      have b := ((leaf_info hr right).2.2.2.1 _ m).1
      exact ((q (b i) (b j)).resolve_left bad).1
    obtain ⟨sx,sy,_⟩ := (miss_iff _ _).mp z
    rw [← meet,mem_inter] at sx sy
    exact ((q sx.2 sy.2).resolve_left bad).2 ((p sx.1 sy.1).resolve_left bad)

lemma characterize (hr : 4 ≤ r) (h : Leaves r G W L) (hx : x ∈ W) (hy : y ∈ W) :
    G.Adj x y ↔ x ≠ y ∧ linked r L.toFinset x y := by
  refine ⟨fun g => ⟨g.ne,?_⟩,fun a => recover hr h hx hy a.1 a.2⟩
  intro B b k i j
  have nonempty : B.Nonempty := by
    obtain ⟨A,m,_⟩ := mem_biUnion.mp i
    exact ⟨A,m⟩
  exact (tight hr h b nonempty).2 k _ i _ j g

theorem reconstruct (hr : 4 ≤ r) (h : Leaves r G univ L)
    {H : SimpleGraph (Fin n)} {M : Multiset (Finset (Fin n))}
    (k : Leaves r H univ M) (e : M.toFinset = L.toFinset) : H = G := by
  ext x y
  rw [characterize hr k (mem_univ x) (mem_univ y),characterize hr h (mem_univ x) (mem_univ y),e]
end Atoms

namespace Atoms
open Finset Allocation
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
  {L : Multiset (Finset (Fin n))} {F : Set (Sym2 (Fin n))}

open scoped Classical in
noncomputable def near (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (x : Fin n) :=
  W.filter (G.Adj x)

lemma mem_near (x y : Fin n) : y ∈ near G W x ↔ y ∈ W ∧ G.Adj x y := by
  simp [near]

lemma near_split (cover : U ∪ V = W) (meet : U ∩ V = S)
    (apart : ∀ u ∈ U \ S, ∀ v ∈ V \ S, ¬G.Adj u v)
    (hf : F ⊆ missing G S) (x : Fin n) :
    (if x ∈ U then (near (attachEdges G F) U x).card else 0) +
    (if x ∈ V then (near (attachEdges G (missing G S \ F)) V x).card else 0) =
    (if x ∈ W then (near G W x).card else 0) +
    (if x ∈ S then (S.erase x).card else 0) := by
  classical
  let A := if x ∈ U then near (attachEdges G F) U x else ∅
  let B := if x ∈ V then near (attachEdges G (missing G S \ F)) V x else ∅
  let D := if x ∈ W then near G W x else ∅
  let E := if x ∈ S then S.erase x else ∅
  have hh : A.card + B.card = D.card + E.card := by
    have aux (y : Fin n) : (y ∈ A ∨ y ∈ B ↔ y ∈ D ∨ y ∈ E) ∧
        (y ∈ A ∧ y ∈ B ↔ y ∈ D ∧ y ∈ E) := by
      have h : s(x,y) ∈ F → x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y :=
        fun e => (miss_iff x y).mp (hf e)
      have p : G.Adj x y → x ≠ y := fun a => a.ne
      have q : x ∈ U → x ∉ S → y ∈ V → y ∉ S → ¬G.Adj x y :=
        fun a b c d => apart x (mem_sdiff.mpr ⟨a,b⟩) y (mem_sdiff.mpr ⟨c,d⟩)
      have t : y ∈ U → y ∉ S → x ∈ V → x ∉ S → ¬G.Adj x y :=
        fun a b c d e => apart y (mem_sdiff.mpr ⟨a,b⟩) x (mem_sdiff.mpr ⟨c,d⟩) e.symm
      have cx : x ∈ W ↔ x ∈ U ∨ x ∈ V := by rw [← cover,mem_union]
      have cy : y ∈ W ↔ y ∈ U ∨ y ∈ V := by rw [← cover,mem_union]
      have sx : x ∈ S ↔ x ∈ U ∧ x ∈ V := by rw [← meet,mem_inter]
      have sy : y ∈ S ↔ y ∈ U ∧ y ∈ V := by rw [← meet,mem_inter]
      have cond (P : Prop) [Decidable P] (Z : Finset (Fin n)) :
          y ∈ (if P then Z else ∅) ↔ P ∧ y ∈ Z := by by_cases e : P <;> simp [e]
      simp only [A,B,D,E,cond,mem_near,mem_erase,attachEdges,
        Set.mem_sdiff,miss_iff]
      grind
    have a : A ∪ B = D ∪ E := by ext y;simp only [mem_union];exact (aux y).1
    have b : A ∩ B = D ∩ E := by ext y;simp only [mem_inter];exact (aux y).2
    rw [← card_union_add_card_inter,a,b,card_union_add_card_inter]
  simpa only [A,B,D,E,apply_ite Finset.card,card_empty] using hh

lemma degree_count (hr : 4 ≤ r) (h : Leaves r G W L) (x : Fin n) :
    (L.filter (x ∈ ·)).card + (if x ∈ W then r-3 else 0) =
      (if x ∈ W then (near G W x).card else 0) := by
  induction h with
  | @leaf G W size good =>
    by_cases hx : x ∈ W
    · have e : near G W x = W.erase x := by
        ext y
        rw [mem_near,mem_erase]
        exact ⟨fun a => ⟨a.2.ne.symm,a.1⟩,fun a => ⟨a.2,clique hr size good hx a.2 a.1.symm⟩⟩
      have non : ({W} : Multiset (Finset (Fin n))).filter (x ∈ ·) = {W} := by
        rw [Multiset.filter_eq_self.mpr]
        simpa using hx
      rw [non,Multiset.card_singleton,ite_eq_left hx,ite_eq_left hx,e,card_erase_of_mem hx,size]
      omega
    simp [hx]
  | @split G W U V S F L M good sep cover meet _ _ apart hf _ _ a b =>
    have k := near_split cover meet apart hf x
    rw [Multiset.filter_add,Multiset.card_add]
    have cx : x ∈ W ↔ x ∈ U ∨ x ∈ V := by rw [← cover,mem_union]
    have sx : x ∈ S ↔ x ∈ U ∧ x ∈ V := by rw [← meet,mem_inter]
    by_cases hu : x ∈ U <;> by_cases hv : x ∈ V
    all_goals
      have c : x ∈ S → (S.erase x).card = r-3 := by
        intro h
        rw [card_erase_of_mem h,sep];omega
      simp only [cx,sx,hu,hv,and_true,and_false,or_true,
        or_false,ite_true,ite_false,true_implies] at a b k c ⊢
      omega

theorem degree (hr : 4 ≤ r) (h : Leaves r G univ L) (x : Fin n) :
    (L.filter (x ∈ ·)).card + r = (G.neighborSet x).ncard + 3 := by
  have a := degree_count hr h x
  have e : G.neighborSet x = (near G univ x : Set (Fin n)) := by
    ext y
    simp [mem_near]
  rw [e,Set.ncard_coe_finset]
  simp at a
  omega
end Atoms

namespace Atoms
open Allocation Finset
variable {n d : ℕ} {G H : SimpleGraph (Fin n)} {S U V : Finset (Fin n)}
  {R T : Fin n → Fin n → Prop} {x y : Fin n}

def Within (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (R : Fin n → Fin n → Prop) :=
  ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → R i j

lemma advance (hs : splitAt G d S U V) (a : Inside G H d U x y) (hr : ClosedOn d U R)
    (u : Within G U R) (v : Within G V T)
    (share : ∀ i ∈ S, ∀ j ∈ S, R i j → T i j) : Within H U R ∧ Within H V T := by
  have p : Within H U R := by
    intro i hi j hj g
    rcases (a.adj i j).mp g with e|e
    · exact u i hi j hj e
    have z := a.force R hr u
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z
    exact hr.symm z
  refine ⟨p,?_⟩
  intro i hi j hj g
  rcases (a.adj i j).mp g with e|e
  · exact v i hi j hj e
  have b : i ∈ U ∧ j ∈ U := by
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a.xu,a.yu⟩
    exact ⟨a.yu,a.xu⟩
  exact share i (hs.2.2.1 ▸ mem_inter.mpr ⟨b.1,hi⟩)
    j (hs.2.2.1 ▸ mem_inter.mpr ⟨b.2,hj⟩) (p i b.1 j b.2 g)

lemma agree_complete (hs : splitAt G d S U V) (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hr : ClosedOn d U R) (ht : ClosedOn d V T)
    (u : Within G U R) (v : Within G V T)
    (share : ∀ i ∈ S, ∀ j ∈ S, R i j ↔ T i j) : ∀ i ∈ S, ∀ j ∈ S, R i j := by
  have last {K : SimpleGraph (Fin n)} (b : Within K U R) (e : missing K S = ∅) :
      ∀ i ∈ S, ∀ j ∈ S, R i j := by
    intro i hi j hj
    by_cases ne : i = j
    · subst j;exact hr.diag i
    apply b i (su hs hi) j (su hs hj)
    by_contra g
    have z := (miss_iff (G := K) (S := S) i j).mpr ⟨hi,hj,ne,g⟩
    rw [e] at z
    exact z
  revert hs u v
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ b _
    apply last b
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,_,j,_,ne,g,_⟩
    exact g ne
  | @head G H e path ih =>
    intro hs u v
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    by_cases hu : W ⊆ U
    · have a := make_inside ne hx hy hw adj cl hu
      obtain ⟨p,q⟩ := advance hs a hr u v (fun i hi j hj => (share i hi j hj).mp)
      exact ih (a.next hs) p q
    by_cases hv : W ⊆ V
    · have a := make_inside ne hx hy hw adj cl hv
      obtain ⟨q,p⟩ := advance (splitAt_swap hs) a ht v u (fun i hi j hj => (share i hi j hj).mpr)
      exact ih (splitAt_swap (a.next (splitAt_swap hs))) p q
    exact last u (cross_complete hs hw adj cl hu hv)
end Atoms

namespace Atoms
open Allocation Finset
variable {m n d : ℕ} {W U V S : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R T : Fin n → Fin n → Prop}

lemma closed_pull (h : ClosedOn d U R) (f : Fin m → Fin n) (hf : Function.Injective f) :
    ClosedOn d (univ.filter (fun i => f i ∈ U)) (fun i j => R (f i) (f j)) := by
  refine ⟨fun i => h.diag _,fun g => h.symm g,?_⟩
  intro B b c x hx y hy ne a
  apply h.step (B.image f) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (b hj)).2) (by rw [card_image_of_injective _ hf,c])
    _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (hf.ne ne)
  intro i hi j hj n' e g
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  exact a k hk l hl (fun t => n' (congrArg f t))
    (fun t => e ⟨congrArg f t.1,congrArg f t.2⟩) (fun t => g ⟨congrArg f t.1,congrArg f t.2⟩)

lemma loc_good (good : minimalOn (d+2) G W) :
    minimalSat (d+2) (G.comap (loc W)) := by
  let f : Fin W.card → (W : Set (Fin n)) := fun i => ⟨loc W i,loc_mem W i⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => (loc W).injective (congrArg Subtype.val e),?_⟩
    intro i
    obtain ⟨j,hj⟩ := exists_loc i.prop
    exact ⟨j,Subtype.ext hj⟩
  let e := Equiv.ofBijective f bij
  apply minimal_iso e.symm good
  intro i j
  have a (z : (W : Set (Fin n))) : loc W (e.symm z) = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  change G.Adj i.val j.val ↔ G.Adj (loc W (e.symm i)) (loc W (e.symm j))
  rw [a,a]

structure Cut (d : ℕ) (G : SimpleGraph (Fin n)) (W U V S : Finset (Fin n)) : Prop where
  good : minimalOn (d+2) G W
  sep : S.card = d
  cover : U ∪ V = W
  meet : U ∩ V = S
  left : (U \ S).Nonempty
  right : (V \ S).Nonempty
  apart : ∀ i ∈ U \ S, ∀ j ∈ V \ S, ¬ G.Adj i j

lemma local_agree (a : Cut d G W U V S) (hr : ClosedOn d U R) (ht : ClosedOn d V T)
    (u : Within G U R) (v : Within G V T)
    (share : ∀ i ∈ S, ∀ j ∈ S, R i j ↔ T i j) : ∀ i ∈ S, ∀ j ∈ S, R i j := by
  let pre := fun B : Finset (Fin n) => univ.filter (fun i => loc W i ∈ B)
  have mem (B : Finset (Fin n)) (i : Fin W.card) : i ∈ pre B ↔ loc W i ∈ B := by simp [pre]
  have sw : S ⊆ W := by rw [← a.cover,← a.meet];exact inter_subset_left.trans subset_union_left
  have t : splitAt (G.comap (loc W)) d (pre S) (pre U) (pre V) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have e : (pre S).image (loc W) = S := by
        ext x
        rw [mem_image]
        constructor
        · rintro ⟨i,h,rfl⟩;exact (mem S i).mp h
        intro h
        obtain ⟨i,rfl⟩ := exists_loc (sw h)
        exact ⟨i,(mem S i).mpr h,rfl⟩
      rw [← card_image_of_injective (pre S) (loc W).injective,e,a.sep]
    · ext i
      rw [mem_union,mem,mem,← mem_union,a.cover]
      simp
    · ext i
      rw [mem_inter,mem,mem,← mem_inter,a.meet,mem]
    · obtain ⟨x,hx⟩ := a.left
      obtain ⟨i,rfl⟩ := exists_loc (a.cover ▸ mem_union_left V (mem_sdiff.mp hx).1 : x ∈ W)
      exact ⟨i,by simpa only [mem_sdiff,mem] using hx⟩
    · obtain ⟨x,hx⟩ := a.right
      obtain ⟨i,rfl⟩ := exists_loc (a.cover ▸ mem_union_right U (mem_sdiff.mp hx).1 : x ∈ W)
      exact ⟨i,by simpa only [mem_sdiff,mem] using hx⟩
    intro i hi j hj
    exact a.apart _ (by simpa only [mem_sdiff,mem] using hi : loc W i ∈ U \ S)
      _ (by simpa only [mem_sdiff,mem] using hj : loc W j ∈ V \ S)
  intro x hx y hy
  obtain ⟨i,rfl⟩ := exists_loc (sw hx)
  obtain ⟨j,rfl⟩ := exists_loc (sw hy)
  exact agree_complete t (loc_good a.good).1 (closed_pull hr _ (loc W).injective)
    (closed_pull ht _ (loc W).injective)
    (fun k hk l hl => u _ ((mem U k).mp hk) _ ((mem U l).mp hl))
    (fun k hk l hl => v _ ((mem V k).mp hk) _ ((mem V l).mp hl))
    (fun k hk l hl => share _ ((mem S k).mp hk) _ ((mem S l).mp hl))
    i ((mem S i).mpr hx) j ((mem S j).mpr hy)
end Atoms

namespace Singular
open AnyDim Finset
variable {n d : ℕ} {A S : Finset (Fin n)} {p : Fin n → Point d}

def ExceptAt (A : Finset (Fin n)) (p : Fin n → Point d) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ d+1 → T ≠ A →
    LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (T : Set (Fin n))

lemma grow (ca : A.card = d+1) (gp : ExceptAt A p S) (x : Fin n) :
    ∃ q : Fin n → (Point d), ExceptAt A q (insert x S) ∧ ∀ i ∈ S, q i = p i := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨p,by rwa [insert_eq_of_mem hx],fun _ _ => rfl⟩
  obtain ⟨v,hv⟩ := avoid p
  let q := Function.update p x v
  have same : ∀ i ∈ S, q i = p i := fun i hi =>
    Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hi)) _ _
  refine ⟨q,?_,same⟩
  intro T ht hc diff
  let U := T.erase x
  have sub : U ⊆ S := fun i hi => (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left
    (mem_erase.mp hi).1
  have eq : Set.EqOn (fun i => (p i,(1:ℝ))) (fun i => (q i,(1:ℝ))) (U : Set (Fin n)) :=
    fun i hi => Prod.ext (same i (sub hi)).symm rfl
  have ue : U ≠ A := by
    intro h
    by_cases e : x ∈ T
    · have c : U.card = T.card - 1 := card_erase_of_mem e
      rw [h,ca] at c
      omega
    exact diff ((erase_eq_of_notMem e).symm.trans h)
  have li := (gp U sub ((card_le_card (erase_subset _ _)).trans hc) ue).congr eq
  by_cases e : x ∈ T
  · have he : (q x,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (q i,(1:ℝ))) '' (U : Set (Fin n))) := by
      rw [← eq.image_eq,show q x = v by simp [q]]
      exact hv U (by unfold U; rw [card_erase_of_mem e]; omega)
    have a := li.insert (x := x) he
    rw [← coe_insert,show insert x U = T from insert_erase e] at a
    exact a
  rwa [show U = T from erase_eq_of_notMem e] at li

theorem extend (ca : A.card = d+1) (gp : ExceptAt A p S) : ∃ q : Fin n → (Point d), ExceptAt A q univ ∧ ∀ i ∈ S, q i = p i := by
  suffices h : ∀ T : Finset (Fin n), ∃ q : Fin n → (Point d),
      ExceptAt A q (S ∪ T) ∧ ∀ i ∈ S, q i = p i by simpa [show S ∪ univ = univ by ext; simp] using h univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨p,by simpa using gp,fun _ _ => rfl⟩
  | @insert x T _ ih =>
    obtain ⟨q,hq,eq⟩ := ih
    obtain ⟨r,hr,er⟩ := grow ca hq x
    rw [union_insert]
    exact ⟨r,hr,fun i hi => (er i (mem_union_left _ hi)).trans (eq i hi)⟩


lemma special (hd : 1 ≤ d) (ca : A.card = d+1) :
    ∃ p : Fin n → Point d, ExceptAt A p univ ∧
      ¬ LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (A : Set (Fin n)) := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  obtain ⟨q,hq⟩ := gp_exists n k
  let f : Ambient k →ₗ[ℝ] Ambient (k+1) :=
    { toFun := fun a => (Fin.cons (0 : ℝ) a.1,a.2)
      map_add' := by
        intro a b
        apply Prod.ext
        · funext i
          cases i using Fin.cases <;> simp
        rfl
      map_smul' := by
        intro c a
        apply Prod.ext
        · funext i
          cases i using Fin.cases <;> simp
        rfl }
  have inj : Function.Injective f := by
    intro a b e
    apply Prod.ext
    · funext i
      simpa [f] using congrArg (fun z => z.1 i.succ) e
    simpa [f] using congrArg (fun z : Ambient (k+1) => z.2) e
  let v : Fin n → Point (k+1) := fun i => (f (q i,1)).1
  have ex : ExceptAt A v A := by
    intro T ht _ ne
    have c := card_lt_card (show T ⊂ A from ⟨ht,fun h => ne (Subset.antisymm ht h)⟩)
    exact (hq T (subset_univ _) (by omega)).map' f (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨p,hp,ep⟩ := extend ca ex
  refine ⟨p,hp,?_⟩
  intro h
  have eq : Set.EqOn (fun i => (p i,(1:ℝ))) (fun i => f (q i,1)) (A : Set (Fin n)) :=
    fun i hi => Prod.ext (ep i hi) rfl
  have li : LinearIndependent ℝ (fun i : A => (q i.val,(1:ℝ))) :=
    LinearIndependent.of_comp f (h.congr eq)
  have c := li.fintype_card_le_finrank
  simp [Point,Module.finrank_prod,ca] at c

end Singular

namespace Singular
open Finset AnyDim Filter Topology
variable {n d : ℕ} {A : Finset (Fin n)} {p : Fin n → Point d}

lemma perturb (ca : A.card = d+1) (hp : ExceptAt A p univ) :
    p ∈ closure {q : Fin n → Point d | GP q univ} := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨v,hv⟩ := avoid p
  let q (t : ℝ) (i : Fin n) := if i = x then p i + t • (v - p i) else p i
  have z : q 0 = p := by ext i j; by_cases h : i = x <;> simp [q,h]
  have c : Continuous q := by
    apply continuous_pi
    intro i
    by_cases h : i = x
    · simp only [q,h,ite_true]
      fun_prop
    simp only [q,h,ite_false]
    exact continuous_const
  have ev (T : Finset (Fin n)) (hc : T.card ≤ d+1) :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        LinearIndepOn ℝ (fun i => (q t i,(1:ℝ))) (T : Set (Fin n)) := by
    by_cases e : T = A
    · subst T
      let U := A.erase x
      let L := Submodule.span ℝ ((fun i => (p i,(1:ℝ))) '' (U : Set (Fin n)))
      have cu : U.card = d := by simp [U,card_erase_of_mem hx,ca]
      have li := hp U (subset_univ _) (by omega) (by intro e;rw [e] at cu;omega)
      by_cases b : (p x,(1:ℝ)) ∈ L
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have eq : Set.EqOn (fun i => (p i,(1:ℝ))) (fun i => (q t i,(1:ℝ))) (U : Set (Fin n)) :=
          fun i hi => by simp [q,(mem_erase.mp hi).1]
        have miss : (q t x,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (q t i,(1:ℝ))) '' (U : Set (Fin n))) := by
          rw [← eq.image_eq]
          intro a
          have h : (q t x,(1:ℝ)) - (p x,(1:ℝ)) = t • ((v,(1:ℝ)) - (p x,(1:ℝ))) := by
            ext <;> simp [q]
          have m := L.sub_mem a b
          rw [h] at m
          exact hv U cu.le ((L.sub_mem_iff_left b).mp ((L.smul_mem_iff (show t ≠ 0 from ht)).mp m))
        have r := (li.congr eq).insert (x := x) miss
        rw [← coe_insert,show insert x U = A from insert_erase hx] at r
        exact r
      have a := li.insert (x := x) b
      rw [← coe_insert,show insert x U = A from insert_erase hx] at a
      have f : Continuous (fun t => fun i : A => (q t i.val,(1:ℝ))) := by fun_prop
      exact f.continuousAt.continuousWithinAt
        (isOpen_setOfPred_linearIndependent.mem_nhds (by rw [z];exact a))
    have f : Continuous (fun t => fun i : T => (q t i.val,(1:ℝ))) := by fun_prop
    exact f.continuousAt.continuousWithinAt
      (isOpen_setOfPred_linearIndependent.mem_nhds (by rw [z];exact hp T (subset_univ _) hc e))
  rw [mem_closure_iff]
  intro V o m
  have a : ∀ᶠ t in 𝓝[≠] (0 : ℝ), q t ∈ V :=
    c.continuousAt.continuousWithinAt (o.mem_nhds (z.symm ▸ m))
  have b : ∀ᶠ t in 𝓝[≠] (0 : ℝ), GP (q t) univ := by
    unfold GP
    exact eventually_all.mpr (fun T => eventually_all.mpr fun _ =>
      eventually_all.mpr fun hc => ev T hc)
  obtain ⟨t,ht,gt⟩ := (a.and b).exists
  exact ⟨_,ht,gt⟩
end Singular

namespace Singular
open Allocation Finset Module
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S U V W : Finset (Fin n)}
    {p : Fin n → Fin d → ℝ} {E F : Set (Sym2 (Fin n))}

def row (p : Fin n → Fin d → ℝ) : Sym2 (Fin n) → Vec n d :=
  Sym2.lift ⟨bar p,bar_comm p⟩

abbrev space (p : Fin n → Fin d → ℝ) (E : Set (Sym2 (Fin n))) :=
  Submodule.span ℝ (row p '' E)

abbrev Free (p : Fin n → Fin d → ℝ) (E : Set (Sym2 (Fin n))) :=
  LinearIndepOn ℝ (row p) E

def edges (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  G.edgeSet ∩ region W ⊤

lemma mem_edges (x y : Fin n) :
    s(x,y) ∈ edges G W ↔ x ∈ W ∧ y ∈ W ∧ G.Adj x y := by
  change G.Adj x y ∧ s(x,y) ∈ region W ⊤ ↔ _
  rw [top_mem]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1,h.2.2.ne⟩⟩

lemma row_mem {e : Sym2 (Fin n)} (h : e ∈ E) : row p e ∈ space p E :=
  Submodule.subset_span ⟨e,h,rfl⟩

lemma bar_mem {x y : Fin n} (h : s(x,y) ∈ E) : bar p x y ∈ space p E :=
  row_mem h

lemma space_mono (p : Fin n → Fin d → ℝ) (h : E ⊆ F) : space p E ≤ space p F :=
  Submodule.span_mono (Set.image_mono h)

lemma space_union (p : Fin n → Fin d → ℝ) (E F : Set (Sym2 (Fin n))) :
    space p (E ∪ F) = space p E ⊔ space p F := by
  rw [space,Set.image_union,Submodule.span_union]

lemma free_iff : Free p E ↔ E.ncard = finrank ℝ (space p E) := by
  classical
  change LinearIndependent ℝ (fun i : E => row p i.val) ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span,Set.fintypeCard_eq_ncard]
  have e : Set.range (fun i : E => row p i.val) = row p '' E := by
    ext a
    simp
  rw [e,Set.finrank]

lemma space_le : finrank ℝ (space p E) ≤ E.ncard :=
  (finrank_span_le_ncard _ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

lemma free_of_le (h : E.ncard ≤ finrank ℝ (space p E)) : Free p E :=
  free_iff.mpr (le_antisymm h space_le)

lemma bar_cont (e : Sym2 (Fin n)) : Continuous (fun p : Fin n → Fin d → ℝ => row p e) := by
  induction e using Sym2.ind with
  | _ i j =>
    change Continuous (fun p => bar p i j)
    apply continuous_pi
    intro z
    simp only [bar,half,Pi.add_apply]
    split_ifs <;> fun_prop

lemma open_free (E : Set (Sym2 (Fin n))) :
    IsOpen {p : Fin n → Fin d → ℝ | Free p E} := by
  exact (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Vec n d) (ι := E)).preimage
    (show Continuous (fun p : Fin n → Fin d → ℝ => fun i : E => row p i.val) from
      continuous_pi (fun i => bar_cont i.val))
end Singular

namespace Singular
open Allocation Finset Atoms Module
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {U W : Finset (Fin n)}
    {p : Fin n → Fin d → ℝ} {E F : Set (Sym2 (Fin n))}

def forces (d : ℕ) (E : Set (Sym2 (Fin n))) (x y : Fin n) :=
  ∀ q : Fin n → Fin d → ℝ, inGeneralPosition q → bar q x y ∈ space q E

lemma forces_closed (d : ℕ) (U : Finset (Fin n)) (E : Set (Sym2 (Fin n))) :
    ClosedOn d U (forces d E) := by
  refine ⟨fun i q _ => by simp,?_,?_⟩
  · intro i j h q g
    rw [bar_comm]
    exact h q g
  intro B _ c x hx y hy ne k q g
  exact clique_in g B c x y hx hy ne _ (fun i hi j hj n a b => k i hi j hj n a b q g)

lemma full (good : minimalOn (d+2) G W) (hp : inGeneralPosition p)
    (i : Fin n) (hi : i ∈ W) (j : Fin n) (hj : j ∈ W) :
    bar p i j ∈ space p (edges G W) := by
  obtain ⟨x,rfl⟩ := exists_loc hi
  obtain ⟨y,rfl⟩ := exists_loc hj
  by_cases e : x = y
  · subst y;simp
  let R := forces d (edges G W)
  have h : ClosedOn d univ (fun a b => R (loc W a) (loc W b)) := by
    have t := closed_pull (forces_closed d W (edges G W)) _ (loc W).injective
    simpa only [show univ.filter (fun i => loc W i ∈ W) = univ by ext;simp] using t
  have a : ∀ i j, (G.comap (loc W)).Adj i j → R (loc W i) (loc W j) := by
    intro i j g q _
    exact bar_mem ((mem_edges _ _).mpr ⟨loc_mem _ _,loc_mem _ _,g⟩)
  exact closed_path h a (loc_good good).1 x y e p hp

lemma card_edges (W : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (edges G W).ncard = (G.comap (loc W)).edgeSet.ncard := by
  rw [← region_card W]
  have eq : G.comap (loc W) = sideGraph G W ∅ := by
    ext i j
    change G.Adj (loc W i) (loc W j) ↔ i ≠ j ∧ (G.Adj (loc W i) (loc W j) ∨ False)
    exact ⟨fun g => ⟨fun e => g.ne (congrArg _ e),.inl g⟩,fun h => h.2.elim id False.elim⟩
  congr 1
  rw [eq]
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    rw [mem_edges,side_mem]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.ne,.inl h.2.2⟩,fun h =>
      ⟨h.1,h.2.1,h.2.2.2.elim id (fun f => False.elim f)⟩⟩

lemma size_edges (good : minimalOn (d+2) G W) :
    (edges G W).ncard = d*W.card - (d+1).choose 2 := by
  rw [card_edges]
  simpa using (loc_good good).2

lemma free_gp (good : minimalOn (d+2) G W) (hp : inGeneralPosition p)
    (hw : d < W.card) : Free p (edges G W) := by
  have hn := hw.trans_le (by simpa using card_le_univ W : W.card ≤ n)
  have b := rank_lower_aux hp hn W _ (full good hp)
  apply free_of_le
  rw [size_edges good]
  omega
end Singular

namespace Singular
open Allocation Atoms Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
    {p : Fin n → Fin d → ℝ} {E F X Y : Set (Sym2 (Fin n))}

lemma forced_mem (hp : p ∈ closure {q | inGeneralPosition q}) (h : Free p E)
    {x y : Fin n} (a : forces d E x y) : row p s(x,y) ∈ space p E := by
  by_contra b
  have k : Free p (insert s(x,y) E) := h.insert b
  obtain ⟨q,hq,g⟩ := mem_closure_iff.mp hp _ (open_free _) k
  have eq : insert s(x,y) E \ ({s(x,y)} : Set (Sym2 (Fin n))) = E := by
    have e : s(x,y) ∉ E := fun e => b (row_mem e)
    ext t; simp;grind
  have t := linearIndepOn_iff_notMem_span.mp (show Free q (insert s(x,y) E) from hq)
    s(x,y) (Set.mem_insert _ _)
  rw [eq] at t
  exact t (a q g)

lemma unforced (h : ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q X)
    (sub : E ⊆ X) {x y : Fin n} (a : forces d E x y) (b : s(x,y) ∈ X) :
    s(x,y) ∈ E := by
  obtain ⟨q,g,f⟩ := h
  by_contra e
  exact linearIndepOn_iff_notMem_span.mp f _ b
    (space_mono q (show E ⊆ X \ {s(x,y)} by
      intro z hz
      exact ⟨sub hz,fun h => e ((show z = s(x,y) from h) ▸ hz)⟩) (a q g))

lemma progress (c : Cut d G W U V S)
    (u : edges G U ⊆ E) (v : edges G V ⊆ F)
    (x : E ⊆ X) (y : F ⊆ Y)
    (gx : ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q X)
    (gy : ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q Y)
    (sx : X \ E ⊆ region S ⊤) (sy : Y \ F ⊆ region S ⊤)
    (shareE : ∀ i ∈ S, ∀ j ∈ S, s(i,j) ∈ E → forces d F i j)
    (shareF : ∀ i ∈ S, ∀ j ∈ S, s(i,j) ∈ F → forces d E i j)
    (both : region S ⊤ ⊆ X ∪ Y) (ne : ¬(E = X ∧ F = Y)) :
    (∃ i j, s(i,j) ∈ X \ E ∧ forces d F i j ∧ ¬forces d E i j) ∨
    (∃ i j, s(i,j) ∈ Y \ F ∧ forces d E i j ∧ ¬forces d F i j) := by
  by_contra bad0
  have bad := not_or.mp bad0
  have share : ∀ i ∈ S, ∀ j ∈ S, forces d E i j ↔ forces d F i j := by
    intro i hi j hj
    by_cases e : i = j
    · subst j
      exact iff_of_true ((forces_closed d U E).diag _) ((forces_closed d V F).diag _)
    have b := both ((top_mem S i j).mpr ⟨hi,hj,e⟩)
    constructor
    · intro h
      by_contra a
      have f : s(i,j) ∉ F := fun g => a (fun _ _ => bar_mem g)
      rcases b with b|b
      · exact a (shareE i hi j hj (unforced gx x h b))
      exact bad.2 ⟨i,j,⟨b,f⟩,h,a⟩
    intro h
    by_contra a
    have f : s(i,j) ∉ E := fun g => a (fun _ _ => bar_mem g)
    rcases b with b|b
    · exact bad.1 ⟨i,j,⟨b,f⟩,h,a⟩
    exact a (shareF i hi j hj (unforced gy y h b))
  have all := local_agree c (forces_closed d U E) (forces_closed d V F)
    (fun i hi j hj g _ _ => bar_mem (u ((mem_edges _ _).mpr ⟨hi,hj,g⟩)))
    (fun i hi j hj g _ _ => bar_mem (v ((mem_edges _ _).mpr ⟨hi,hj,g⟩))) share
  apply ne
  constructor
  · refine Set.Subset.antisymm x ?_
    intro z hz
    by_contra b
    have a := sx ⟨hz,b⟩
    induction z using Sym2.ind with
    | _ i j =>
      obtain ⟨hi,hj,_⟩ := (top_mem _ _ _).mp a
      exact b (unforced gx x (all i hi j hj) hz)
  refine Set.Subset.antisymm y ?_
  intro z hz
  by_contra b
  have a := sy ⟨hz,b⟩
  induction z using Sym2.ind with
  | _ i j =>
    obtain ⟨hi,hj,_⟩ := (top_mem _ _ _).mp a
    exact b (unforced gy y ((share i hi j hj).mp (all i hi j hj)) hz)

lemma forces_mono (sub : E ⊆ F) {x y : Fin n} (a : forces d E x y) :
    forces d F x y := fun q h => space_mono q sub (a q h)

def Shared (d : ℕ) (S : Finset (Fin n)) (E F : Set (Sym2 (Fin n))) :=
  ∀ i ∈ S, ∀ j ∈ S, s(i,j) ∈ E → forces d F i j

lemma Shared.ins {i j : Fin n} (a : Shared d S E F) (b : forces d F i j) :
    Shared d S (insert s(i,j) E) F := by
  intro u hu v hv h
  rcases h with e|e
  · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact b
    exact (forces_closed d S F).symm b
  exact a u hu v hv e

lemma run_order (c : Cut d G W U V S)
    (u : edges G U ⊆ X) (v : edges G V ⊆ Y)
    (gx : ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q X)
    (gy : ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q Y)
    (sx : X \ edges G U ⊆ region S ⊤) (sy : Y \ edges G V ⊆ region S ⊤)
    (both : region S ⊤ ⊆ X ∪ Y)
    (P : Set (Sym2 (Fin n)) → Set (Sym2 (Fin n)) → Prop)
    (base : P (edges G U) (edges G V))
    (left : ∀ E ⊆ X, ∀ F ⊆ Y, ∀ i j, s(i,j) ∈ X \ E → forces d F i j →
      P E F → P (insert s(i,j) E) F)
    (right : ∀ E ⊆ X, ∀ F ⊆ Y, ∀ i j, s(i,j) ∈ Y \ F → forces d E i j →
      P E F → P E (insert s(i,j) F)) : P X Y := by
  classical
  let D := {a : Set (Sym2 (Fin n)) × Set (Sym2 (Fin n)) |
    edges G U ⊆ a.1 ∧ edges G V ⊆ a.2 ∧ a.1 ⊆ X ∧ a.2 ⊆ Y ∧
    Shared d S a.1 a.2 ∧ Shared d S a.2 a.1 ∧ P a.1 a.2}
  have k {U V : Finset (Fin n)} (m : U ∩ V = S) : Shared d S (edges G U) (edges G V) := by
    intro i hi j hj h q _
    rw [← m,mem_inter] at hi hj
    exact bar_mem ((mem_edges _ _).mpr ⟨hi.2,hj.2,((mem_edges _ _).mp h).2.2⟩)
  have b : (edges G U,edges G V) ∈ D :=
    ⟨Set.Subset.rfl,Set.Subset.rfl,u,v,k c.meet,k (by rw [inter_comm,c.meet]),base⟩
  obtain ⟨⟨E,F⟩,m0,max⟩ := Finset.exists_max_image D.toFinset
    (fun a => a.1.ncard + a.2.ncard) ⟨_,Set.mem_toFinset.mpr b⟩
  obtain ⟨e,f,x,y,h,t,a⟩ := Set.mem_toFinset.mp m0
  by_cases eq : E = X ∧ F = Y
  · simpa only [eq.1,eq.2] using a
  rcases progress c e f x y gx gy
    (fun _ he => sx ⟨he.1,fun g => he.2 (e g)⟩)
    (fun _ hf => sy ⟨hf.1,fun g => hf.2 (f g)⟩) h t both eq with
      ⟨i,j,ij,w,_⟩|⟨i,j,ij,w,_⟩
  · have m : (insert s(i,j) E,F) ∈ D :=
      ⟨e.trans (Set.subset_insert _ _),f,Set.insert_subset ij.1 x,y,Shared.ins h w,
       fun k hk l hl g => forces_mono (Set.subset_insert _ _) (t k hk l hl g),
       left _ x _ y _ _ ij w a⟩
    have l := max _ (Set.mem_toFinset.mpr m)
    simp only [Set.ncard_insert_of_notMem ij.2] at l
    omega
  have m : (E,insert s(i,j) F) ∈ D :=
    ⟨e,f.trans (Set.subset_insert _ _),x,Set.insert_subset ij.1 y,
      fun k hk l hl g => forces_mono (Set.subset_insert _ _) (h k hk l hl g),
      Shared.ins t w,right _ x _ y _ _ ij w a⟩
  have l := max _ (Set.mem_toFinset.mpr m)
  simp only [Set.ncard_insert_of_notMem ij.2] at l
  omega
end Singular

namespace Singular
open Allocation Finset Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {E F K X Y : Set (Sym2 (Fin n))}

lemma initial_inf (a : Free p (E ∪ F)) :
    space p E ⊓ space p F ≤ space p (E ∩ F) := by
  have h : space p (E ∩ F) ≤ space p E ⊓ space p F :=
    le_inf (space_mono p Set.inter_subset_left) (space_mono p Set.inter_subset_right)
  apply le_of_eq
  symm
  apply Submodule.eq_of_le_of_finrank_le h
  have r := Submodule.finrank_sup_add_finrank_inf_eq (space p E) (space p F)
  rw [← space_union,← free_iff.mp a,← free_iff.mp (a.mono Set.subset_union_left),
    ← free_iff.mp (a.mono Set.subset_union_right)] at r
  have i : Free p (E ∩ F) := a.mono (Set.inter_subset_left.trans Set.subset_union_left)
  rw [← free_iff.mp i]
  have z := Set.ncard_union_add_ncard_inter E F
  omega

def PairFree (p : Fin n → Fin d → ℝ) (K E F : Set (Sym2 (Fin n))) :=
  Free p E ∧ Free p F ∧ space p E ⊓ space p F ≤ space p (K ∩ (E ∪ F))

lemma PairFree.swap (a : PairFree p K E F) : PairFree p K F E := by
  refine ⟨a.2.1,a.1,?_⟩
  rw [inf_comm,Set.union_comm F E]
  exact a.2.2

lemma PairFree.start (a : Free p (E ∪ F)) (h : E ∩ F ⊆ K) : PairFree p K E F :=
  ⟨a.mono Set.subset_union_left,a.mono Set.subset_union_right,(initial_inf a).trans
    (space_mono p (Set.subset_inter h (Set.inter_subset_left.trans Set.subset_union_left)))⟩

lemma PairFree.add (a : PairFree p K E F) (k : Free p K) {e : Sym2 (Fin n)}
    (m : e ∈ K) (ne : e ∉ E ∪ F) (b : row p e ∈ space p F) :
    PairFree p K (insert e E) F := by
  have z : row p e ∉ space p E := by
    intro h
    apply linearIndepOn_iff_notMem_span.mp k _ m
    exact space_mono p (show K ∩ (E ∪ F) ⊆ K \ {e} from
      fun _ g => ⟨g.1,fun t => ne ((show _ = e from t) ▸ g.2)⟩) (a.2.2 ⟨h,b⟩)
  refine ⟨a.1.insert z,a.2.1,?_⟩
  have sub : space p {e} ≤ space p F := by
    rw [space,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
    exact b
  rw [show insert e E = {e} ∪ E by ext;simp,space_union,sup_inf_assoc_of_le _ sub]
  refine sup_le (space_mono p ?_) (a.2.2.trans (space_mono p ?_))
  · exact Set.singleton_subset_iff.mpr ⟨m,.inl (.inl rfl)⟩
  exact fun _ g => ⟨g.1,g.2.imp_left Or.inr⟩

lemma space_insert_le {e : Sym2 (Fin n)} (a : space p E ≤ space p K)
    (b : row p e ∈ space p K) : space p (insert e E) ≤ space p K := by
  rw [show insert e E = {e} ∪ E by ext;simp,space_union]
  apply sup_le _ a
  rw [space,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
  exact b
end Singular

namespace Singular
open Atoms Allocation Finset
variable {n d : ℕ} {G H J : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
    {F : Set (Sym2 (Fin n))}

structure Aug (d : ℕ) (G H J : SimpleGraph (Fin n)) (W U V S : Finset (Fin n))
    : Prop extends Cut d G W U V S where
  first : minimalOn (d+2) H U
  second : minimalOn (d+2) J V
  leU : edges G U ⊆ edges H U
  leV : edges G V ⊆ edges J V
  extU : edges H U \ edges G U ⊆ region S ⊤
  extV : edges J V \ edges G V ⊆ region S ⊤
  both : region S ⊤ ⊆ edges H U ∪ edges J V
  excl : edges H U \ edges G U ⊆ (edges J V)ᶜ
  excl' : edges J V \ edges G V ⊆ (edges H U)ᶜ

lemma make_aug (c : Cut d G W U V S) (hf : F ⊆ missing G S)
    (h : minimalOn (d+2) (attachEdges G F) U)
    (k : minimalOn (d+2) (attachEdges G (missing G S \ F)) V) :
    Aug d G (attachEdges G F) (attachEdges G (missing G S \ F)) W U V S := by
  refine ⟨c,h,k,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro z
    induction z using Sym2.ind with
    | _ x y =>
      have ix : x ∈ S ↔ x ∈ U ∧ x ∈ V := by rw [← c.meet,mem_inter]
      have iy : y ∈ S ↔ y ∈ U ∧ y ∈ V := by rw [← c.meet,mem_inter]
      have g : G.Adj x y → x ≠ y := fun g => g.ne
      have p : s(x,y) ∈ F → x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬G.Adj x y :=
        fun b => (miss_iff x y).mp (hf b)
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_compl_iff,top_mem,mem_edges,
        attachEdges,miss_iff]
      grind

lemma Aug.swap (a : Aug d G H J W U V S) : Aug d G J H W V U S := by
  refine ⟨⟨a.good,a.sep,by rw [union_comm,a.cover],by rw [inter_comm,a.meet],a.right,
    a.left,fun i hi j hj g => a.apart _ hj _ hi g.symm⟩,a.second,a.first,a.leV,a.leU,
    a.extV,a.extU,?_,a.excl',a.excl⟩
  rw [Set.union_comm];exact a.both

lemma Aug.su (a : Aug d G H J W U V S) : S ⊆ U := by
  rw [← a.meet];exact inter_subset_left

lemma Aug.large (a : Aug d G H J W U V S) : d < U.card := by
  rw [← a.sep]
  apply card_lt_card
  obtain ⟨i,hi⟩ := a.left
  exact ⟨a.su,fun b => (mem_sdiff.mp hi).2 (b (mem_sdiff.mp hi).1)⟩

lemma Aug.union (a : Aug d G H J W U V S) : edges G U ∪ edges G V = edges G W := by
  ext z
  induction z using Sym2.ind with
  | _ x y =>
    have l : x ∈ U → x ∉ V → y ∈ V → y ∉ U → ¬ G.Adj x y := by
      intro hx nx hy ny
      apply a.apart x _ y
      · rw [mem_sdiff,← a.meet,mem_inter];tauto
      rw [mem_sdiff,← a.meet,mem_inter];tauto
    have r : y ∈ U → y ∉ V → x ∈ V → x ∉ U → ¬ G.Adj x y := by
      intro hy ny hx nx g
      apply a.apart y _ x _ g.symm <;> rw [mem_sdiff,← a.meet,mem_inter] <;> tauto
    simp only [Set.mem_union,mem_edges,← a.cover,mem_union]
    tauto

lemma Aug.inter (a : Aug d G H J W U V S) : edges G U ∩ edges G V ⊆ region S ⊤ := by
  intro z
  induction z using Sym2.ind with
  | _ x y =>
    rw [Set.mem_inter_iff,mem_edges,mem_edges,top_mem,← a.meet,mem_inter,mem_inter]
    exact fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2.1,h.2.2.1⟩,h.1.2.2.ne⟩
end Singular

namespace Singular
open Allocation Finset Module AnyDim SimpleGraph
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {S T V : Finset (Fin n)}

lemma independent_on (x : Fin n) (T : Finset (Fin n))
    (hx : x ∉ T)
    (hp : AffineIndependent ℝ (fun i : ↥(insert x T) => p i.val)) :
    LinearIndepOn ℝ (fun i => p i - p x) ↑T := by
  let S := insert x T
  let a : S := ⟨x,mem_insert_self _ _⟩
  have h := hp
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ _ a).mp h
  let e : T → {i : S // i ≠ a} := fun t =>
    ⟨⟨t.val,mem_insert_of_mem t.property⟩,fun eq =>
      hx ((show t.val = x from congrArg Subtype.val eq) ▸ t.property)⟩
  exact li.comp e (fun _ _ eq => Subtype.ext (congrArg (fun i => i.val.val) eq))
lemma projected_rank
    (L : Submodule ℝ (Vec n d)) (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (hp : AffineIndependent ℝ (fun i : ↥(insert x S) => p i.val))
    (h : ∀ i ∈ S, bar p x i ∈ L) :
    S.card ≤ finrank ℝ (LinearMap.range (atVertex L x)) := by
  classical
  have hli : LinearIndependent ℝ (fun i : S => p i.val - p x) :=
    independent_on x S hx hp
  have hle : Submodule.span ℝ (Set.range (fun i : S => p i - p x)) ≤
      LinearMap.range (atVertex L x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : x ≠ i.val := fun e => hx (e.symm ▸ i.property)
    refine ⟨⟨_, h i i.property⟩,?_⟩
    ext j
    simp [atVertex, bar, half, he]
  have b := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli,Fintype.card_coe] at b


lemma clique_dim (h : AffineIndependent ℝ (fun i : S => p i.val))
    (L : Submodule ℝ (Vec n d))
    (cl : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ L) :
    S.card.choose 2 ≤ finrank ℝ L := by
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert x S hx ih =>
    let f := atVertex L x
    have hr := projected_rank L x S hx h
      (fun i hi => cl x (mem_insert_self _ _) i (mem_insert_of_mem hi))
    let K := (LinearMap.ker f).map L.subtype
    have hk : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ K := by
      intro i hi j hj
      have hxi : x ≠ i := by rintro rfl; contradiction
      have hxj : x ≠ j := by rintro rfl; contradiction
      refine ⟨⟨_, cl i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hxi,hxj]
    have a : AffineIndependent ℝ (fun i : S => p i.val) :=
      (equiv_gp p S).mpr (((equiv_gp p _).mp h).mono (by simp))
    have hb := ih a K hk
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.choose_succ_succ,Nat.choose_one_right]
    rw [show Nat.succ 1 = 2 from rfl]
    omega

lemma complete_free (h : AffineIndependent ℝ (fun i : S => p i.val)) :
    Free p (region S ⊤) := by
  apply free_of_le
  rw [region_card,← Set.fintypeCard_eq_ncard,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  have b := clique_dim h (space p (region S ⊤)) (by
    intro i hi j hj
    by_cases e : i = j
    · subst j;simp
    exact bar_mem ((top_mem S i j).mpr ⟨hi,hj,e⟩))
  exact b

lemma gain {G : SimpleGraph (Fin n)} (dis : Disjoint T V) (sub : S ⊆ V)
    (a : ∀ x ∈ T, AffineIndependent ℝ (fun i : ↥(insert x S) => p i.val))
    (L : Submodule ℝ (Vec n d))
    (cl : ∀ x ∈ T, ∀ i ∈ S, bar p x i ∈ L) (b : space p (edges G V) ≤ L) :
    finrank ℝ (space p (edges G V)) + S.card*T.card ≤ finrank ℝ L := by
  induction T using Finset.induction_on generalizing L with
  | empty => simpa using Submodule.finrank_mono b
  | @insert x T hx ih =>
    obtain ⟨xv,tv⟩ := disjoint_insert_left.mp dis
    let f := atVertex L x
    have hr := projected_rank L x S (fun h => xv (sub h)) (a x (mem_insert_self _ _))
      (cl x (mem_insert_self _ _))
    let K := (LinearMap.ker f).map L.subtype
    have mem (i j : Fin n) (hi : x ≠ i) (hj : x ≠ j) (g : bar p i j ∈ L) : bar p i j ∈ K := by
      refine ⟨⟨_,g⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hi,hj]
    have k : space p (edges G V) ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      induction z using Sym2.ind with
      | _ i j =>
        obtain ⟨hi,hj,_⟩ := (mem_edges _ _).mp hz
        exact mem i j (by rintro rfl;contradiction) (by rintro rfl;contradiction) (b (bar_mem hz))
    have hb := ih tv (fun i hi => a i (mem_insert_of_mem hi)) K
      (fun i hi j hj => mem i j (by rintro rfl;contradiction) (by rintro rfl;exact xv (sub hj))
        (cl i (mem_insert_of_mem hi) j hj)) k
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.mul_succ]
    omega
end Singular

namespace Singular
open Atoms Allocation Finset AnyDim Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G H J : SimpleGraph (Fin n)}
    {A W U V S : Finset (Fin n)}

lemma approx (ca : A.card = d+1) (hp : ExceptAt A p univ) :
    p ∈ closure {q | inGeneralPosition q} := by
  apply closure_mono _ (perturb ca hp)
  intro q g T t
  exact (equiv_gp q T).mpr (g T (subset_univ _) t)

lemma Aug.gp (a : Aug d G H J W U V S) :
    ∃ q : Fin n → Fin d → ℝ, inGeneralPosition q ∧ Free q (edges H U) := by
  obtain ⟨q,g⟩ := gp_exists n d
  have h : inGeneralPosition q := fun T t => (equiv_gp q T).mpr (g T (subset_univ _) t)
  exact ⟨q,h,free_gp a.first h a.large⟩

lemma forward (a : Aug d G H J W U V S) (ca : A.card = d+1)
    (hp : ExceptAt A p univ) (g : Free p (edges G W)) :
    Free p (edges H U) ∧ Free p (edges J V) := by
  have k : Free p (region S ⊤) := complete_free ((equiv_gp _ _).mpr
    (hp S (subset_univ _) (by rw [a.sep];omega) (by intro e;have := a.sep;rw [e] at this;omega)))
  have b : PairFree p (region S ⊤) (edges G U) (edges G V) :=
    PairFree.start (by rwa [a.union]) a.inter
  let P := fun E F => edges G U ⊆ E ∧ edges G V ⊆ F ∧ PairFree p (region S ⊤) E F
  have z := approx ca hp
  have t : P (edges H U) (edges J V) := by
    apply run_order a.toCut a.leU a.leV a.gp a.swap.gp a.extU a.extV a.both P
    · exact ⟨Set.Subset.rfl,Set.Subset.rfl,b⟩
    · intro E e F f i j ij w h
      have r : s(i,j) ∈ edges H U \ edges G U := ⟨ij.1,fun m => ij.2 (h.1 m)⟩
      exact ⟨h.1.trans (Set.subset_insert _ _),h.2.1,
        PairFree.add h.2.2 k (a.extU r) (fun t => t.elim ij.2 (fun m => a.excl r (f m)))
          (forced_mem z h.2.2.2.1 w)⟩
    intro E e F f i j ij w h
    have r : s(i,j) ∈ edges J V \ edges G V := ⟨ij.1,fun m => ij.2 (h.2.1 m)⟩
    exact ⟨h.1,h.2.1.trans (Set.subset_insert _ _),
      (h.2.2.swap.add k (a.extV r) (fun t => t.elim ij.2 (fun m => a.excl' r (e m)))
        (forced_mem z h.2.2.1 w)).swap⟩
  exact ⟨t.2.2.1,t.2.2.2.1⟩

lemma span_sides (a : Aug d G H J W U V S) (ca : A.card = d+1)
    (hp : ExceptAt A p univ) (u : Free p (edges H U)) (v : Free p (edges J V)) :
    space p (edges H U) ≤ space p (edges G W) ∧ space p (edges J V) ≤ space p (edges G W) := by
  let P := fun E F => space p E ≤ space p (edges G W) ∧ space p F ≤ space p (edges G W)
  have z := approx ca hp
  apply run_order a.toCut a.leU a.leV a.gp a.swap.gp a.extU a.extV a.both P
  · unfold P
    rw [← a.union,space_union]
    exact ⟨le_sup_left,le_sup_right⟩
  · intro E e F f i j _ w h
    exact ⟨space_insert_le h.1 (h.2 (forced_mem z (v.mono f) w)),h.2⟩
  intro E e F f i j _ w h
  exact ⟨h.1,space_insert_le h.2 (h.1 (forced_mem z (u.mono e) w))⟩
lemma back_one (a : Aug d G H J W U V S) (ca : A.card = d+1)
    (hp : ExceptAt A p univ) (u : Free p (edges H U)) (v : Free p (edges J V))
    (bad : ¬ A ⊆ U) : Free p (edges G W) := by
  obtain ⟨left,right⟩ := span_sides a ca hp u v
  have li (x : Fin n) (hx : x ∈ U \ S) :
      AffineIndependent ℝ (fun i : ↥(insert x S) => p i.val) := by
    apply (equiv_gp _ _).mpr
    apply hp _ (subset_univ _)
    · rw [card_insert_of_notMem (mem_sdiff.mp hx).2,a.sep]
    intro e
    exact bad (e ▸ insert_subset (mem_sdiff.mp hx).1 a.su)
  have bars : ∀ x ∈ U \ S, ∀ i ∈ S, bar p x i ∈ space p (edges G W) := by
    intro x hx i hi
    exact left (forced_mem (approx ca hp) u
      (show forces d (edges H U) x i from fun _ g =>
        full a.first g x (mem_sdiff.mp hx).1 i (a.su hi)))
  have dis : Disjoint (U \ S) V := by
    rw [disjoint_left]
    intro x hx h
    exact (mem_sdiff.mp hx).2 (a.meet ▸ mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have b := gain dis a.swap.su li _ bars right
  have count := card_union_add_card_inter U V
  rw [a.cover,a.meet,a.sep] at count
  have sz : W.card = V.card + (U \ S).card := by
    rw [card_sdiff_of_subset a.su,a.sep]
    have := a.large
    omega
  rw [← free_iff.mp v,size_edges a.second,a.sep] at b
  apply free_of_le
  rw [size_edges a.good,sz,Nat.mul_add]
  omega

lemma criterion (a : Aug d G H J W U V S) (ca : A.card = d+1)
    (hp : ExceptAt A p univ) :
    Free p (edges G W) ↔ Free p (edges H U) ∧ Free p (edges J V) := by
  refine ⟨forward a ca hp,?_⟩
  rintro ⟨u,v⟩
  by_cases b : A ⊆ U
  · apply back_one a.swap ca hp v u
    intro e
    have z := card_le_card (subset_inter b e)
    rw [a.meet,a.sep,ca] at z
    omega
  exact back_one a ca hp u v b
end Singular

namespace Singular
open Allocation Atoms Finset AnyDim
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G : SimpleGraph (Fin n)}
    {A W : Finset (Fin n)}

lemma leaf_edges (hd : 2 ≤ d) (c : W.card = d+1) (g : minimalOn (d+2) G W) :
    edges G W = region W ⊤ := by
  ext z
  induction z using Sym2.ind with
  | _ i j =>
    rw [mem_edges,top_mem]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.ne⟩,fun h =>
      ⟨h.1,h.2.1,clique (by omega) (by omega) g h.1 h.2.1 h.2.2⟩⟩

lemma bad (dep : ¬LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (A : Set (Fin n))) :
    ¬ Free p (region A ⊤) := by
  intro h
  obtain ⟨c,hc,x,hx,nx⟩ := not_linearIndepOn_finset_iff.mp dep
  have h0 : ∑ i ∈ A, c i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hc
  have h1 : ∑ i ∈ A, c i • p i = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have other : ∃ y ∈ A, y ≠ x ∧ c y ≠ 0 := by
    by_contra! z
    rw [← add_sum_erase A c hx,Finset.sum_eq_zero (fun i hi =>
      z i (mem_erase.mp hi).2 (mem_erase.mp hi).1),add_zero] at h0
    exact nx h0
  obtain ⟨y,hy,ne,ny⟩ := other
  let L := space p (region A ⊤ \ {s(x,y)})
  apply linearIndepOn_iff_notMem_span.mp h s(x,y) ((top_mem A x y).mpr ⟨hx,hy,ne.symm⟩)
  change bar p x y ∈ L
  apply (L.smul_mem_iff (mul_ne_zero nx ny)).mp
  refine pair_in A x y hx hy ne.symm L (fun i j => (c i*c j) • bar p i j)
    ?_ (stress_cancel p A c h0 h1) ?_
  · rw [mul_comm,bar_comm]
  intro i hi j hj a b
  apply L.smul_mem
  by_cases e : i = j
  · subst j;simp
  apply bar_mem
  exact ⟨(top_mem A i j).mpr ⟨hi,hj,e⟩,fun z =>
    (not_or.mpr ⟨a,b⟩) (Sym2.eq_iff.mp z)⟩
end Singular

namespace Singular
open Atoms Allocation Finset AnyDim
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G : SimpleGraph (Fin n)}
    {A W : Finset (Fin n)} {L M : Multiset (Finset (Fin n))}

theorem detect (hd : 2 ≤ d) (ca : A.card = d+1) (hp : ExceptAt A p univ)
    (dep : ¬LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (A : Set (Fin n)))
    (h : Leaves (d+2) G W L) : Free p (edges G W) ↔ A ∉ L := by
  induction h with
  | @leaf G W size good =>
    rw [leaf_edges hd size good,Multiset.mem_singleton]
    by_cases e : W = A
    · subst W
      exact iff_of_false (bad dep) (fun f => f rfl)
    exact iff_of_true (complete_free ((equiv_gp _ _).mpr (hp W (subset_univ _) size.le e))) (Ne.symm e)
  | @split G W U V S F L M good sep cover meet l r apart hf left right a b =>
    have c : Cut d G W U V S := ⟨good,sep,cover,meet,l,r,apart⟩
    have z := make_aug c hf (leaf_info (by omega) left).1 (leaf_info (by omega) right).1
    rw [criterion z ca hp,a,b,Multiset.mem_add,not_or]

theorem unique (hd : 2 ≤ d) (h : Leaves (d+2) G W L) (k : Leaves (d+2) G W M) : M = L := by
  have a := leaf_info (by omega) h
  have b := leaf_info (by omega) k
  apply (Multiset.Nodup.ext b.2.2.2.2 a.2.2.2.2).mpr
  intro A
  by_cases ca : A.card = d+1
  · obtain ⟨p,hp,dep⟩ := special (by omega) ca
    exact not_iff_not.mp ((detect hd ca hp dep k).symm.trans (detect hd ca hp dep h))
  exact iff_of_false (fun e => ca (b.2.2.2.1 A e).2) (fun e => ca (a.2.2.2.1 A e).2)
end Singular
