import Mathlib

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

def missing {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y ∧ e = s(x,y)}

def attachEdges {n : ℕ} (G : SimpleGraph (Fin n)) (F : Set (Sym2 (Fin n))) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ s(x,y) ∈ F)
  symm := by
    constructor
    intro x y h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2.imp_left (fun hxy => hxy.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def minimalOn {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  minimalSat r (G.induce (W : Set (Fin n)))

inductive Leaves {n : ℕ} (r : ℕ) :
    SimpleGraph (Fin n) → Finset (Fin n) → Multiset (Finset (Fin n)) → Prop where
  | leaf {G W} (size : W.card = r-1) (good : minimalOn r G W) : Leaves r G W {W}
  | split {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
      {F : Set (Sym2 (Fin n))} {L M : Multiset (Finset (Fin n))}
      (good : minimalOn r G W) (sep : S.card = r-2)
      (cover : U ∪ V = W) (meet : U ∩ V = S)
      (left : (U \ S).Nonempty) (right : (V \ S).Nonempty)
      (apart : ∀ u ∈ U \ S, ∀ v ∈ V \ S, ¬ G.Adj u v)
      (edges : F ⊆ missing G S)
      (first : Leaves r (attachEdges G F) U L)
      (second : Leaves r (attachEdges G (missing G S \ F)) V M) :
      Leaves r G W (L + M)

def wishpool_target_prop : Prop :=
  ∀ r n : ℕ, 4 ≤ r → r-1 ≤ n → ∀ G : SimpleGraph (Fin n), minimalSat r G →
    ∃ L : Multiset (Finset (Fin n)), Leaves r G Finset.univ L ∧
      (∀ M, Leaves r G Finset.univ M → M = L) ∧
      L.Nodup ∧ L.card + r = n + 2 ∧
      (∀ v : Fin n, (L.filter (v ∈ ·)).card + r = (G.neighborSet v).ncard + 3) ∧
      ∀ H : SimpleGraph (Fin n), minimalSat r H →
        ∀ M, Leaves r H Finset.univ M → M.toFinset = L.toFinset → H = G