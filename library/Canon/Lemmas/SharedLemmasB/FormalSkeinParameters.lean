/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Skein.FormalParameter
import Canon.Skein.QuantumParameter

/-!
# The two formal parameters of the Kauffman bracket

One source takes the unit `-exp (iħ/4)` of the ring of formal power series as the parameter of the
bracket, another one the unit `-exp (h/4)`.  The substitution `h = iħ` is an automorphism of the
ring which carries the second to the first.  It identifies the skein algebras of every oriented
surface at the two parameters, link by link.
-/

open PowerSeries
open scoped Manifold ContDiff

namespace SharedLemmasB.FormalSkeinParameters

open Skein

/-- The substitution `h = iħ` carries `-exp (h/4)` to `-exp (iħ/4)`. -/
theorem rescale_quantumParameter :
    rescale Complex.I (quantumParameter : PowerSeries ℂ) = (formalParameter : PowerSeries ℂ) := by
  refine (map_neg (rescale Complex.I) _).trans (congrArg Neg.neg ?_)
  rw [rescale_rescale, one_div, inv_mul_eq_div]

/-- The substitution `ħ = -ih` carries `-exp (iħ/4)` to `-exp (h/4)`. -/
theorem rescale_formalParameter :
    rescale (-Complex.I) (formalParameter : PowerSeries ℂ) =
      (quantumParameter : PowerSeries ℂ) := by
  refine (map_neg (rescale (-Complex.I)) _).trans (congrArg Neg.neg ?_)
  rw [rescale_rescale, div_mul_eq_mul_div, mul_neg, Complex.I_mul_I, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **The skein algebras at the two parameters.**  For every oriented surface there is exactly one
ring isomorphism that keeps the framed links and substitutes `iħ` for `h` in the coefficients. -/
theorem existsUnique_ringEquiv [T2Space F] (o : Manifold.Orientation I F) :
    ∃! e : SkeinAlgebra o (PowerSeries ℂ) quantumParameter ≃+*
        SkeinAlgebra o (PowerSeries ℂ) formalParameter,
      (∀ L, e (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ L) ∧
        ∀ c x, e (c • x) = rescale Complex.I c • e x := by
  let φ := SkeinModule.coeffChange (thickenedOrientation o) (rescale Complex.I)
    rescale_quantumParameter
  let ψ := SkeinModule.coeffChange (thickenedOrientation o) (rescale (-Complex.I))
    rescale_formalParameter
  have hφL (L) : φ (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ L :=
    SkeinModule.coeffChange_mk _ _ rescale_quantumParameter L
  have hψL (L) : ψ (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ L :=
    SkeinModule.coeffChange_mk _ _ rescale_formalParameter L
  have h₁ (c : PowerSeries ℂ) : rescale (-Complex.I) (rescale Complex.I c) = c := by
    rw [rescale_rescale, mul_neg, Complex.I_mul_I, neg_neg, rescale_one, RingHom.id_apply]
  have h₂ (c : PowerSeries ℂ) : rescale Complex.I (rescale (-Complex.I) c) = c := by
    rw [rescale_rescale, neg_mul, Complex.I_mul_I, neg_neg, rescale_one, RingHom.id_apply]
  have hψ (x) : ψ (φ x) = x := by
    induction x using SkeinModule.induction_on with
    | hmk L => rw [hφL, hψL]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, h₁, hx]
  have hφ (x) : φ (ψ x) = x := by
    induction x using SkeinModule.induction_on with
    | hmk L => rw [hψL, hφL]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, h₂, hx]
  refine ⟨⟨⟨φ, ψ, hψ, hφ⟩, SkeinAlgebra.coeffChange_mul o _ rescale_quantumParameter, map_add φ⟩,
    ⟨hφL, map_smulₛₗ φ⟩, fun e he => RingEquiv.ext fun x => ?_⟩
  induction x using SkeinModule.induction_on with
  | hmk L => exact (he.1 L).trans (hφL L).symm
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => exact (he.2 c x).trans ((congrArg _ hx).trans (map_smulₛₗ φ c x).symm)

end SharedLemmasB.FormalSkeinParameters
