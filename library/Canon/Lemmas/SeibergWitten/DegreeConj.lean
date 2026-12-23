/-
The degree with the complex conjugate of a map to the circle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.WedgeOneSMul
import Canon.Lemmas.SeibergWitten.HalfChernPairing
import Canon.SeibergWitten.TuraevClass
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FreeModule.PID
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmul
import Canon.Lemmas.Manifold.Integral.Properties
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Int.Star
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The degree with the conjugate map to the circle

The angular form of the complex conjugate of a map to the circle is the opposite form, so the
degree of `(θ, n)` changes sign when `θ` is replaced by its conjugate.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
/-- The angular form of the conjugate map is the opposite form. -/
theorem angularForm_conj {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) :
    angularForm I (fun x => (starRingEnd ℂ) (θ x)) = (-1 : ℝ) • angularForm I θ := by
  funext x
  have hd : mfderiv I 𝓘(ℝ, ℂ) (fun x => (starRingEnd ℂ) (θ x)) x =
      (Complex.conjCLE.toContinuousLinearMap).comp (mfderiv I 𝓘(ℝ, ℂ) θ x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x
      ((hθ x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  ext v
  show _ = (-1 : ℝ) • angularForm I θ x v
  simp only [angularForm, hd]
  show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) ((starRingEnd ℂ) (θ x)) *
      (starRingEnd ℂ) (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ x (v 0))).im =
    (-1 : ℝ) * ((2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ x) *
      (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ x (v 0))).im)
  rw [← map_mul, Complex.conj_im]
  ring

/-- The degree changes sign with the conjugate map. -/
theorem degree_conj (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ : M → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (u : (x : M) → TangentSpace I x) :
    IsTuraevClass.degree o he (fun x => (starRingEnd ℂ) (θ x)) u =
      -IsTuraevClass.degree o he θ u := by
  unfold IsTuraevClass.degree
  rw [angularForm_conj hθ, Manifold.wedgeOne_smul_left]
  set W := wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ)
    (IsHalfChernClass.halfChernForm he u)
  by_cases h : 1 + 2 = finrank ℝ (EuclideanSpace ℝ (Fin 3))
  · show Manifold.integral I o (fun x => (-1 : ℝ) • W x) = _
    unfold Manifold.integral
    rw [dif_pos h, dif_pos h]
    refine (chartSum_smul I o (-1 : ℝ) W h (finBasis ℝ _) (finBasis ℝ _).addHaar
      (fun c => ⇑((chartPartition I M).1 c)) id).trans (neg_one_smul ℝ _)
  · exact absurd finrank_euclideanSpace_fin.symm h

end SeibergWitten
