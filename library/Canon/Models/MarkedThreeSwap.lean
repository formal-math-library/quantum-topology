import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

open CategoryTheory

namespace MarkedThreeSwap

/-- The based map `⟨3⟩ → ⟨3⟩` exchanging `1` and `3` and fixing `2` (reversal of `Fin 3`). -/
def swap : FinPointed.of 3 ⟶ FinPointed.of 3 :=
  FinPointed.ofPartial fun i => some i.rev

/-- The exchange of `1` and `3` fixes the middle element `2` (index `1`). -/
theorem swap_apply_mid : swap.hom.toFun (some 1) = some 1 := rfl

/-- The exchange of `1` and `3` sends `1` (index `0`) to `3` (index `2`). -/
theorem swap_apply_first : swap.hom.toFun (some 0) = some 2 := rfl

/-- The exchange of `1` and `3` is not the identity of `⟨3⟩`. -/
theorem swap_ne_id : swap ≠ 𝟙 (FinPointed.of 3) := fun h => by
  have h₀ := congrArg (fun f : FinPointed.of 3 ⟶ FinPointed.of 3 => f.hom.toFun (some 0)) h
  exact absurd (swap_apply_first.symm.trans h₀) (by decide)

/-- The exchange of `1` and `3` is an involution. -/
theorem swap_comp_swap : swap ≫ swap = 𝟙 (FinPointed.of 3) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · rfl
  · fin_cases x <;> rfl

/-- `ρ² : ⟨3⟩ → ⟨1⟩` sends `2` (index `1`) to `1` (index `0`). -/
theorem proj_mid_apply_mid : (FinPointed.proj 3 1).hom.toFun (some 1) = some 0 := rfl

/-- `ρ¹ : ⟨3⟩ → ⟨1⟩` sends `2` (index `1`) to the base point. -/
theorem proj_first_apply_mid : (FinPointed.proj 3 0).hom.toFun (some 1) = none := rfl

/-- The identity of `⟨3⟩` sends `2` to `j` only for `j = 2`. -/
theorem id_apply_mid_eq {j : Fin 3} (f : FinPointed.of 3 ⟶ FinPointed.of 3)
    (hf : f = 𝟙 (FinPointed.of 3)) (h : f.hom.toFun (some 1) = some j) : j = 1 := by
  subst hf
  exact (Option.some_injective _ h).symm

/-- Every based map `⟨1⟩ → ⟨1⟩` that fixes `1` is the identity. -/
theorem eq_id_of_fix_one (f : FinPointed.of 1 ⟶ FinPointed.of 1)
    (h : f.hom.toFun (some 0) = some 0) : f = 𝟙 (FinPointed.of 1) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | x
  · exact f.hom.map_point
  · rw [Subsingleton.elim x 0]
    exact h

end MarkedThreeSwap
