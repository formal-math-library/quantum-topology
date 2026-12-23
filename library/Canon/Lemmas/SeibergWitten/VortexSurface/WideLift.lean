/-
Functions on a wide strip that move the points of a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift

/-!
# Functions on a wide strip

The surface of a holomorphic disc goes on behind the edges of the pages. There it has one sheet for
each handle. So the linearised equation of the surface is an operator on functions on a wide strip,
with walls behind the edges.

## Main definitions

* `SeibergWitten.VortexSurface.stripPart`: the places over which the sheets are.
* `SeibergWitten.VortexSurface.IsWideLift`: functions on a wide strip as fields along a curve.
-/

open Complex FloerAnalysis MeasureTheory FurtherProofs.InstantonKnot SeibergWitten.LargeField Set
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} (r ℓ : ℝ) (Z : Set ℂ) (p q : Fin g → Bool → ℝ)

/-- The places off `Z` that are at most `r` behind the numbers `q j`, on both sides. -/
def stripPart (j : Fin g) : Set ℂ :=
  {z | z ∉ Z ∧ z.re ∈ Ioo (q j false - r) (q j true + r)}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Functions on a wide strip are normal fields along the zeros of `σ`, as in `IsStripLift`. The
linearised equation is the operator with the potential `S` on `[0, 1] × ℝ` and with the walls `m`,
`c` behind the edges, up to bounded terms between the edges and the numbers `p j`. Behind the edges
each zero of `σ` belongs to one component. The norms of the functions are bounded by those of the
fields, and those of the values by those of the fields; near the edges the norms of the fields are
bounded, too. These bounds `K` do not depend on `Z`. -/
structure IsWideLift (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (K : ℝ) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g))
    (m c : Fin g → ℝ × ℝ →ᵇ ℝ)
    (A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop where
  exists_isStripLift : ∃ K', IsStripLift he u v Ω σ P B d foot K' (stripPart r Z q) π L L'
    (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) A C
  integral_le {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : Continuous a) (hac : HasCompactSupport a)
    (h : ∀ j, tsupport (fun z => a z j) ⊆ stripPart r Z q j) :
    ∫ z, ‖a z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2
  curveIntegral_value_le {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : Continuous a)
    (hac : HasCompactSupport a) (h : ∀ j, tsupport (fun z => a z j) ⊆ stripPart r Z q j) :
    curveIntegral e σ foot (fun t y => ‖L' (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2
  curveIntegral_edge_le {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : Continuous a)
    (hac : HasCompactSupport a) (h : ∀ j, tsupport (fun z => a z j) ⊆ stripPart r Z q j)
    (h0 : ∀ z : ℂ, z.re ∈ Icc ℓ (1 - ℓ) → a z = 0) :
    curveIntegral e σ foot (fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2) ≤ K * ∫ z, ‖a z‖ ^ 2
  continuousOn (b : EuclideanSpace ℂ (Fin g)) (j : Fin g) :
    ContinuousOn (fun z => A z b j) (stripPart r Z q j) ∧
      ContinuousOn (fun z => C z b j) (stripPart r Z q j)
  eq_page {z : ℂ} (h : z.re ∈ Icc 0 1) (b : EuclideanSpace ℂ (Fin g)) :
    A z b = b ∧ C z b = S (z.re, z.im) b
  norm_layer_le {z : ℂ} (h : z.re ∉ Icc 0 1) (j : Fin g) (b : EuclideanSpace ℂ (Fin g)) :
    ‖(A z b - b) j‖ ≤ ‖b j‖ / 8 ∧
      ‖(C z b - wallField m c (z.re, z.im) b) j‖ ≤ K * ‖b j‖ ∧
      (z.re ∉ Icc (p j false) (p j true) →
        (A z b - b) j = 0 ∧ (C z b - wallField m c (z.re, z.im) b) j = 0)
  exists_eq {t : ℝ} {y : Y} (h0 : σ t y = 0) {i : Fin g} (hi : π (t, y) ∈ stripPart r Z q i)
    (h : (π (t, y)).re ∉ Icc 0 1) : ∃ j, π (t, y) ∈ stripPart r Z q j ∧
      ∀ a b : EuclideanSpace ℂ (Fin g), a j = b j →
        L (t, y) a = L (t, y) b ∧ L' (t, y) a = L' (t, y) b

end SeibergWitten.VortexSurface
