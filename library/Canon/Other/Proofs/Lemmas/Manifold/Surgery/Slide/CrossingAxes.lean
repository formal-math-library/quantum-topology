import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlideChart
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# A band at a crossing seen from above

The band runs down a vertical segment from height `1` to height `-1` and turns by a quarter on the
way. Its two sides are horizontal; seen from above they cross positively, the upper one running
along `(1, 1)` and the lower one along `(-1, 1)`, and both turn anticlockwise about every point far
out to the west.

At a crossing site of a framed link a component `i` runs straight over a component `j`, and
nothing else meets a box about the crossing, though it may pass above or below. Both are framed by
horizontal normals, `i` to its right and `j` to its left, as the normal of the band requires when
the two sides are to be joined with their directions. The copy of `j` pushed off by `ε` then
crosses `i` at `(p.1 - ε, p.2 - ε)`, where the band stands.

## Main definitions

* `Canon.BandAxes.crossing`, `Canon.BandAxes.crossingBand`
* `Canon.SpatialFramedLink.CrossingSite`
* `Canon.SpatialFramedLink.IsSlideAt`, `Canon.SpatialFramedLink.IsOrientedSlideAt`,
  `Canon.SpatialFramedLink.IsSiteMove`
-/

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff
open Filter

namespace Canon

/-- The vertical segment from height `1` to height `-1` over a point of the plane, with the
horizontal directions `(1, 1)` at the top and `(-1, 1)` at the bottom. -/
def BandAxes.crossing (p : ℝ × ℝ) : BandAxes where
  start := !₂[p.1, p.2, 1]
  axis := !₂[0, 0, -2]
  first := !₂[1, 1, 0]
  second := !₂[-1, 1, 0]
  normal_first := by simp [PiLp.inner_apply, Fin.sum_univ_three]
  normal_second := by simp [PiLp.inner_apply, Fin.sum_univ_three]
  independent := by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    exact ⟨by linarith, by linarith⟩
  axis_ne_zero h := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp at this

/-- The chart of the band at a crossing: it covers the heights from `-2` to `2`, the height being
the negative of the first coordinate, and is squeezed horizontally by `κ`, so that bands of all
sizes turn in the same way. -/
def BandAxes.crossingBand (p : ℝ × ℝ) (κ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (BandAxes.crossing p).chart (1 / 2) !₂[q 0, 2 * κ * q 1, 2 * κ * q 2]

namespace SpatialFramedLink

/-- A crossing site of radius `r` over `p`: component `i` runs straight along `(1, 1)` at height
`1` over component `j`, which runs along `(-1, 1)` at height `-1`, the upper one is framed to its
right and the lower one to its left, and nothing else meets the box over the square of radius `r`
between the heights `-2` and `2`. -/
structure CrossingSite (L : SpatialFramedLink) (i j : Fin L.numComponents) (p : ℝ × ℝ) (r : ℝ)
    where
  /-- The parameter of the upper branch at the crossing. -/
  upper : ℝ
  /-- The parameter of the lower branch at the crossing. -/
  lower : ℝ
  ne : i ≠ j
  pos : 0 < r
  upper_eq : ∀ s, |s| ≤ r → L.curve i (upper + s) = !₂[p.1 + s, p.2 + s, 1] ∧
    L.framing i (upper + s) = !₂[1, -1, 0]
  lower_eq : ∀ s, |s| ≤ r → L.curve j (lower + s) = !₂[p.1 - s, p.2 + s, -1] ∧
    L.framing j (lower + s) = !₂[-1, -1, 0]
  clear : ∀ k t, ‖L.toLink.shadow k t - p‖ ≤ r → |L.curve k t 2| ≤ 2 → ∃ s, |s| ≤ r ∧ ∃ m : ℤ,
    (k = i ∧ t = upper + s + m) ∨ (k = j ∧ t = lower + s + m)

/-- The link `B` is got by sliding component `i` over component `j` at the point `p`: for all small
offsets and band sizes it is, up to isotopy without directions, banded along the vertical band of
the crossing with the copy of `j`. -/
def IsSlideAt (L : SpatialFramedLink) (i j : Fin L.numComponents) (p : ℝ × ℝ)
    (B : SpatialFramedLink) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ B' e,
    B.IsIsotopicUnoriented B' ∧
      L.IsBandedAlong B' e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ)

/-- The link `B` is got by sliding component `i` over component `j` at the point `p`, the
component `σ k` coming from `k` and running the same way: for all small offsets and band sizes it
is, up to isotopy with directions, banded along the vertical band of the crossing with the copy of
`j`, and the banded component runs the same way as component `i` outside the band. -/
def IsOrientedSlideAt (L : SpatialFramedLink) (i j : Fin L.numComponents) (p : ℝ × ℝ)
    (B : SpatialFramedLink) (σ : Fin L.numComponents ≃ Fin B.numComponents) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ B' e,
    L.IsBandedAlong B' e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) ∧
      KeepsFraming (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube)
        (L.curve i) (deriv (L.curve i)) (B'.curve (e i)) (deriv (B'.curve (e i))) ∧
      B.IsIsotopicVia B' (σ.symm.trans e)

/-- An ambient isotopy carries the parametrised link `L` to `M`, the framings up to homotopy, and
is the translation from `p` to `p'` on a box over `p`. -/
def IsSiteMove (L M : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin M.numComponents)
    (p p' : ℝ × ℝ) : Prop :=
  ∃ (ψ : AmbientIsotopy) (r : ℝ), 0 < r ∧
    (∀ k t, ψ.toFun 1 (L.curve k t) = M.curve (e k) t) ∧
    (∀ k, AreFramingsHomotopic (M.curve (e k))
      (fun t => fderiv ℝ (ψ.toFun 1) (L.curve k t) (L.framing k t)) (M.framing (e k))) ∧
    ∀ q : EuclideanSpace ℝ (Fin 3), ‖(q 0, q 1) - p‖ ≤ r → |q 2| ≤ 2 →
      ψ.toFun 1 q = q + !₂[p'.1 - p.1, p'.2 - p.2, 0]

end SpatialFramedLink

end Canon

end
