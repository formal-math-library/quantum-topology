import Canon.Lemmas.Port.Manifold.Orientation.Family
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.TQFT.BHMV.Handlebody
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Pushing space outwards along the standard handlebodies

The union of standard handlebodies in space can be pushed slightly outwards by an isotopy of
space, so that afterwards only points of a compact subset land in it.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology Manifold

namespace Port

/-- The plane coordinate of a point of space. -/
def planeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

lemma planeCoord_apply (p : EuclideanSpace ℝ (Fin 3)) : planeCoord p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [planeCoord]

lemma mem_standardHandlebodyUnion {genera : List ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion genera ↔ ∃ k : Fin genera.length,
      ‖planeCoord p‖ < 3 * genera.get k + 2 ∧
        (∀ i : Fin (genera.get k), 1 < ‖planeCoord p - 3 * ((i : ℂ) + 1)‖) ∧
          p 2 - 2 * k ∈ Ioo (0 : ℝ) 1 := by
  have hint : ∀ g : ℕ, interior (standardHandlebody g) =
      (ball (0 : ℂ) (3 * g + 2) \ ⋃ i : Fin g, closedBall (3 * ((i : ℂ) + 1)) 1) ×ˢ
        Ioo (0 : ℝ) 1 := fun g => by
    rw [standardHandlebody, interior_prod_eq, interior_Icc, discWithHoles, sdiff_eq,
      interior_inter, interior_closedBall (0 : ℂ) (by positivity : (3 * g + 2 : ℝ) ≠ 0),
      interior_compl, closure_iUnion_of_finite, sdiff_eq]
    simp [closure_ball]
  change p ∈ (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  simp only [standardHandlebodyUnion, TopologicalSpace.Opens.coe_mk, mem_iUnion, mem_preimage,
    standardHandlebodyInterior, hint,
    spaceToPlaneTimesLine]
  simp [planeCoord_apply, dist_eq_norm, and_assoc]

end Port
