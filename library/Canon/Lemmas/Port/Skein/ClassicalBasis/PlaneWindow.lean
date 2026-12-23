import Canon.Lemmas.Port.Manifold.Disc.Orientation
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.SmoothDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Port.Manifold.Open.Immersion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Sequences
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Port.Skein.MarkedOrderCharacter

/-!
# Windows from immersions of the plane

An injective immersion of the plane in the interior, away from the marked points, is a planar
window, possibly after the two coordinates are interchanged.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Port.MarkedSurface

variable {S : MarkedSurface}

/-- The plane with its coordinates interchanged. -/
def swapPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Port.planePoint (z 1) (z 0)

@[simp] lemma swapPlane_swapPlane (z : EuclideanSpace ℝ (Fin 2)) : swapPlane (swapPlane z) = z := by
  ext i; fin_cases i <;> simp [swapPlane]

/-- The images of the unit vectors are a positive frame exactly where an immersion of the plane
preserves orientations. -/
lemma isPositiveFrame_iff_preservesOrientationAt {ψ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    {z : EuclideanSpace ℝ (Fin 2)}
    (himm : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z)) :
    IsPositiveFrame (ψ z) (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (EuclideanSpace.single 0 1))
        (mfderiv (𝓡 2) (𝓡∂ 2) ψ z (EuclideanSpace.single 1 1)) ↔
      PreservesOrientationAt (standardOrientation 2) S.orientation ψ z := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  have hbij : Function.Bijective (differential (𝓡 2) (𝓡∂ 2) ψ z) :=
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡∂ 2) ψ z).toLinearMap
    ⟨himm, (LinearMap.injective_iff_surjective (f := A)).1 himm⟩
  let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    fun i => e (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)
  have hv : Port.IsPositiveFrame (euclideanOrientation 2) v := by
    have h := isPositiveFrame_orientation_self
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))
    have he : v = ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)) := by
      funext i
      simp [v, e, EuclideanSpace.basisFun_apply]
    rw [he]
    exact h
  have hframe : frameMap (differential (𝓡 2) (𝓡∂ 2) ψ z).toLinearMap rfl v = fun i =>
      ![mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 0), mfderiv (𝓡 2) (𝓡∂ 2) ψ z (e 1)]
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2,
        Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm j = i :=
      ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i, by simp⟩
    fin_cases j <;> simp [frameMap, v, differential] <;> rfl
  refine ⟨fun h => preservesOrientation_of_isPositiveFrame hbij hv rfl ?_, ?_⟩
  · rw [hframe]
    exact h
  · rintro ⟨h, hh⟩
    have := (hh v).1 hv
    rw [show frameMap _ h v = _ from hframe] at this
    exact this

end Port.MarkedSurface

end
