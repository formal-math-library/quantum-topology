/-
Coefficients in a basis from membership in a span over a subsemiring.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Coefficients in a basis

An element of the span, over a subsemiring `S` of the scalars, of the members of a basis has all
its coefficients in `S`.

## Main results

* `StandardForms.BigonBases.repr_mem_of_mem_span`: coefficients of a member of such a span.
* `StandardForms.BigonBases.repr_piTensorProduct_mem_of_mem_span`: the same for tensors of two
  members.
-/

open Module
namespace StandardForms.BigonBases

/-- If an element lies in the span over a subsemiring `S` of the members of a basis, then all its
coefficients in the basis lie in `S`. -/
theorem repr_mem_of_mem_span {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (b : Basis ι R M) (S : Subsemiring R) {x : M}
    (hx : x ∈ Submodule.span S (Set.range b)) (i : ι) : b.repr x i ∈ S := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Finsupp.add_apply]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [Subsemiring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem a.2 hy

/-- Coefficients of an element of the span over a subsemiring `S` of the elementary tensors of
pairs of members of a basis, in the basis of these tensors, lie in `S`. -/
theorem repr_piTensorProduct_mem_of_mem_span {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (b : Basis ι R M) (S : Subsemiring R)
    {x : PiTensorProduct R fun _ : Fin 2 => M}
    (hx : x ∈ Submodule.span S
      {z | ∃ u ∈ Set.range b, ∃ v ∈ Set.range b, z = PiTensorProduct.tprod R ![u, v]})
    (p : Fin 2 → ι) : (Basis.piTensorProduct fun _ : Fin 2 => b).repr x p ∈ S := by
  refine repr_mem_of_mem_span _ S (Submodule.span_mono ?_ hx) p
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  refine ⟨![i, j], ?_⟩
  rw [Basis.piTensorProduct_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

end StandardForms.BigonBases
