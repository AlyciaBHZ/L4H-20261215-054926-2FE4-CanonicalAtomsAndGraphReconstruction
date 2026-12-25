import Target
import AtomProof

open Atoms Finset in
theorem wishpool_solution : wishpool_target_prop := by
  intro r n hr hn G hg
  obtain ⟨L,h⟩ := exists_leaves hr hn hg
  have a := leaf_info hr h
  refine ⟨L,h,?_,a.2.2.2.2,by simpa using a.2.2.1,degree hr h,?_⟩
  · intro M k
    obtain ⟨d,rfl⟩ : ∃ d, r = d+2 := ⟨r-2,by omega⟩
    exact Singular.unique (by omega) h k
  exact fun H _ M k e => reconstruct hr h k e
