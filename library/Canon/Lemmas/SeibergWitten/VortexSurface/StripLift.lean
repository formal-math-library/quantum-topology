/-
Functions on a strip that move the points of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart

/-!
# Functions on a strip

The surface of a holomorphic disc in a symmetric product lies over a strip, with one point for each
point of the tuples. So functions on the strip with values in `ℂ^g` move the points of the surface:
they are normal fields. The linearised equation of the surface is an operator on these functions.

## Main definitions

* `SeibergWitten.VortexSurface.IsStripLift`: functions on the strip as fields along a curve.
-/

open MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- The zeros `p` of `σ` lie over the places `π p` of the plane. A function `a` on the plane with
values in `ℂ^g`, whose components have supports in the sets `W i`, is the normal field
`L p (a (π p))`, and the linearised equation at this field is `L' p (D a (π p))`, where `D` is the
operator with the coefficients `A`, `A'`, `C`. The norms in mean square of these fields are bounded
by the ones of the functions, with the factor `K`. -/
structure IsStripLift (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (K : ℝ) (W : Fin g → Set ℂ)
    (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
    (A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop where
  mem_interior (i : Fin g) (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : π (t, y) ∈ W i) :
    (t, y) ∈ interior Ω
  exists_field (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ t y, σ t y = 0 → η t y = L (t, y) (a (π (t, y))) ∧
        w t y = L' (t, y) (planeOperator A A' C a (π (t, y))) ∧
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
      ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot η)
  exists_conormal (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsConormal he u v σ w ∧
      (∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y)))) ∧
      ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot w)
  curveIntegral_le (φ : ℝ → Y → ℍ[ℝ]) (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
    (h : (∀ t y, σ t y = 0 → φ t y = L (t, y) (a (π (t, y)))) ∨
      ∀ t y, σ t y = 0 → φ t y = L' (t, y) (a (π (t, y)))) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2

end SeibergWitten.VortexSurface
