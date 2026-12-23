/-
The mirror map of a skein algebra with conjugated coefficients.
-/
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.ModuleCoefficientHom
import Mathlib.Analysis.Complex.Basic

/-!
# Mirror images with conjugated coefficients

For a root `A` with conjugate `A⁻¹`, the reflection of the height followed by the conjugation of
the coefficients is a semilinear map of the skein algebra that reverses products.

* `QuantumRep.mirrorConj`: the reflection followed by the conjugation of the coefficients.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Skein

section Mirror

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) {A : ℂˣ} (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))

/-- The mirror map of a skein algebra followed by the conjugation of the coefficients. -/
def mirrorConj : SkeinModule (thickenedOrientation o) ℂ A →ₛₗ[starRingEnd ℂ]
    SkeinModule (thickenedOrientation o) ℂ A :=
  (SkeinModule.coeffHom (A := A⁻¹) (A' := A) _ (starRingEnd ℂ)
    (by rw [← hc, starRingEnd_self_apply])).comp (SkeinAlgebra.mirror o ℂ A)

/-- The mirror map with conjugation sends the class of a link to the class of its mirror image. -/
theorem mirrorConj_mk {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : (K' : Set (S × ℝ)) = heightMirror '' (K : Set (S × ℝ))) :
    mirrorConj o hc (SkeinModule.mk (thickenedOrientation o) ℂ A K) =
      SkeinModule.mk (thickenedOrientation o) ℂ A K' := by
  rw [mirrorConj, LinearMap.comp_apply, SkeinAlgebra.mirror_mk_of_coe_eq _ ℂ A h,
    SkeinModule.coeffHom_mk]

/-- The mirror map with conjugation reverses products. -/
theorem mirrorConj_mul (x y : SkeinModule (thickenedOrientation o) ℂ A) :
    mirrorConj o hc (x * y) = mirrorConj o hc y * mirrorConj o hc x := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, mirrorConj_mk o hc (SkeinAlgebra.coe_map_heightMirror o _),
        mirrorConj_mk o hc (SkeinAlgebra.coe_map_heightMirror o _),
        mirrorConj_mk o hc (SkeinAlgebra.coe_map_heightMirror o _),
        SkeinAlgebra.mk_mul_mk, SkeinAlgebra.map_heightMirror_stack o]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, smul_mul_assoc, h]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
  | hsmul r x h => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, mul_smul_comm, h]

/-- The mirror map with conjugation fixes the unit. -/
theorem mirrorConj_one : mirrorConj o hc (1 : SkeinModule (thickenedOrientation o) ℂ A) = 1 := by
  rw [SkeinAlgebra.one_def, mirrorConj_mk o hc]
  rw [FramedLink.coe_empty, image_empty]

/-- The mirror map with conjugation commutes with powers. -/
theorem mirrorConj_pow (x : SkeinModule (thickenedOrientation o) ℂ A) (n : ℕ) :
    mirrorConj o hc (x ^ n) = mirrorConj o hc x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mirrorConj_one o hc]
  | succ n ih => rw [pow_succ, mirrorConj_mul o hc, ih, pow_succ']

end Mirror

end QuantumRep
