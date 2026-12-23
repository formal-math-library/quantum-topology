/-
Families with a constant Lie algebra of derivations are versal.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.ConstantAlgebra

/-!
# Families with constant Lie algebras are versal

A constant Lie algebra of derivations is a basis of the Atiyah algebra of the family, so the Atiyah
algebra is finite and projective if the Lie algebra has finite dimension, and the family is versal
at every point of its parameters.

## Main results

* `SatakeTheory.CoarseFunctor.IsConstantAlgebra.finite_projective`
* `SatakeTheory.CoarseFunctor.IsConstantAlgebra.isVersal`
-/

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.IsConstantAlgebra

open FamilyDerivation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R} {𝔤 : Type*} [LieRing 𝔤]
  [LieAlgebra k 𝔤] {θ : 𝔤 →ₗ⁅k⁆ Atiyah T}

/-- A constant Lie algebra is a basis of the Atiyah algebra. -/
theorem isBaseChange (hθ : IsConstantAlgebra θ) : IsBaseChange R (θ : 𝔤 →ₗ[k] Atiyah T) := by
  refine (congrArg (IsBaseChange R) (LinearMap.ext fun x ↦ ?_)).mp (hθ (TwoChartTorsor.Hom.id T))
  rfl

/-- **The Atiyah algebra is finite and projective** if a constant Lie algebra of finite dimension
acts. -/
theorem finite_projective [Module.Finite k 𝔤] (hθ : IsConstantAlgebra θ) :
    Module.Finite R (Atiyah T) ∧ Module.Projective R (Atiyah T) :=
  have := Module.Free.of_equiv hθ.isBaseChange.equiv
  ⟨.equiv hθ.isBaseChange.equiv, inferInstance⟩

/-- **The family is versal** if a constant Lie algebra acts. -/
theorem isVersal (hθ : IsConstantAlgebra θ) {F : TwoChartTorsor H C k} {z : R →ₐ[k] k}
    (h : TwoChartTorsor.Hom z T F) : IsVersal h := by
  have hb : Function.Bijective fun x ↦ ofSource h (θ x) := by
    have h₁ := (hθ h).equiv.bijective.comp (TensorProduct.lid k 𝔤).symm.bijective
    convert h₁ using 2 with x
    simp [ofSourceScalars]
  -- modulo the ideal of the point every derivation comes from the Lie algebra
  have key (x : Atiyah T) : ∃ y, x - θ y ∈ RingHom.ker z • (⊤ : Submodule R (Atiyah T)) := by
    induction x using hθ.isBaseChange.inductionOn with
    | zero => exact ⟨0, by simp⟩
    | tmul y => exact ⟨y, by simp⟩
    | smul r x hx =>
      obtain ⟨y, hy⟩ := hx
      refine ⟨z r • y, ?_⟩
      have e : r • x - θ (z r • y) = r • (x - θ y) + (r - algebraMap k R (z r)) • θ y := by
        rw [map_smul, sub_smul, smul_sub, algebraMap_smul]
        abel
      exact e ▸ add_mem (Submodule.smul_mem _ _ hy)
        (Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial)
    | add x x' hx hx' =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨y', hy'⟩ := hx'
      exact ⟨y + y', by rw [map_add, add_sub_add_comm]; exact add_mem hy hy'⟩
  refine ⟨fun y ↦ (hb.2 y).imp' _ fun _ ↦ id, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := key x
  have h₀ : ofSource h (x - θ y) = 0 := by
    refine Submodule.smul_induction_on hy (fun r hr v _ ↦ ?_) fun v w hv hw ↦ ?_
    · rw [(ofSource h).map_smulₛₗ]
      exact (congrArg (· • _) hr).trans (zero_smul _ _)
    · rw [map_add, hv, hw, add_zero]
  rw [map_sub, hx, zero_sub, neg_eq_zero] at h₀
  have h₁ : y = 0 := hb.1 (h₀.trans
    ((congrArg (ofSource h) θ.map_zero).trans (ofSource h).map_zero).symm)
  simpa [h₁] using hy

end SatakeTheory.CoarseFunctor.IsConstantAlgebra
