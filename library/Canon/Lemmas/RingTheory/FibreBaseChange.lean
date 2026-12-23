/-
The fibre algebra at a point is the base change along the point.
-/
import Canon.RingTheory.FibreAlgebra
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Fibre algebras and base change

The fibre of an algebra `U` over `Z` at a character `χ : Z → k` is the base change `k ⊗ U` along
`χ`.

## Main results

* `Algebra.FibreAlgebra.exists_equiv_baseChange`.
-/

open TensorProduct

namespace Algebra.FibreAlgebra

variable {k Z U : Type*} [CommRing k] [CommRing Z] [Algebra k Z] [Ring U] [Algebra Z U]
  [Algebra k U] [IsScalarTower k Z U]

/-- **The fibre algebra is a base change.**  Let `k` be an algebra over `Z` by a character `χ`.
The class of `u` in the fibre of `U` at `χ` corresponds to `1 ⊗ u` under an isomorphism of the fibre
with `k ⊗ U`. -/
theorem exists_equiv_baseChange [Algebra Z k] (χ : Z →ₐ[k] k) (hχ : ∀ z, algebraMap Z k z = χ z) :
    ∃ e : FibreAlgebra U χ ≃ₐ[k] k ⊗[Z] U, ∀ u, e (mk U χ u) = 1 ⊗ₜ u := by
  have hk (c : k) (u : U) : (1 : k) ⊗ₜ[Z] (c • u) = c ⊗ₜ u := by
    rw [← algebraMap_smul Z c u, ← smul_tmul, ← algebraMap_smul k, hχ, χ.commutes, smul_eq_mul]
    simp
  have hz (z : Z) (u : U) : mk U χ (z • u) = χ z • mk U χ u := by
    refine ((TwoSidedIdeal.span _).ringCon.eq).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
    change z • u - χ z • u ∈ _
    rw [← algebraMap_smul Z (χ z) u, ← sub_smul, Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨_, by simp, rfl⟩)
  let g : U →+* k ⊗[Z] U := (Algebra.TensorProduct.includeRight : U →ₐ[Z] k ⊗[Z] U)
  have hg : TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0}) ≤ TwoSidedIdeal.ker g := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine (TwoSidedIdeal.mem_ker _).2
      ((Algebra.TensorProduct.tmul_one_eq_one_tmul z).symm.trans ?_)
    rw [hχ, show χ z = 0 from hz, zero_tmul]
  let f : FibreAlgebra U χ →ₐ[k] k ⊗[Z] U :=
    { RingCon.lift _ g fun x y h =>
        (TwoSidedIdeal.rel_iff _ _ _).2 (hg ((TwoSidedIdeal.rel_iff _ _ _).1 h)) with
      commutes' c := (congrArg g (Algebra.algebraMap_eq_smul_one c)).trans (hk c 1) }
  let h : k ⊗[Z] U →+ FibreAlgebra U χ :=
    liftAddHom (.mk' (fun c => .comp (DistribSMul.toAddMonoidHom _ c) (mk U χ).toAddMonoidHom)
      fun c d => AddMonoidHom.ext fun u => add_smul c d (mk U χ u)) fun z c u => by
        change (z • c) • mk U χ u = c • mk U χ (z • u)
        rw [hz, smul_smul, Algebra.smul_def z c, hχ, mul_comm]
  have hf (x) : h (f x) = x := by
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective _ x
    exact one_smul k (mk U χ u)
  refine ⟨.ofBijective f ⟨fun x y e => (hf x).symm.trans ((congrArg h e).trans (hf y)),
    fun x => ?_⟩, fun u => rfl⟩
  induction x with
  | zero => exact ⟨0, map_zero f⟩
  | tmul c u => exact ⟨mk U χ (c • u), hk c u⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add f x y⟩

end Algebra.FibreAlgebra
