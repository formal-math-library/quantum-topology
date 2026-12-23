/-
The model of a crossing of two components of a framed link: tubes adapted to the ball of the
crossing, and the embedding of the thickened once-punctured torus that they carry.
-/
import Canon.Lemmas.Skein.Punctured.SpaceDescent
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.Punctured.CrossSqueeze

/-!
# The model of a crossing of two components

Let two different bands of a framed link in an oriented three-manifold `M` cross in an oriented
ball `φ` as the two strands of the standard crossing.  This file fixes the vocabulary in which a
neighbourhood of the two bands and of the ball is described as the image of the thickened
once-punctured torus `T₀ × ℝ`:

* a *tube adapted to the ball* around a band which passes the ball along a strip: a covering
  `π : ℝ³ → M` of a neighbourhood of the core, with the band as its flat strip, which on the window
  of the ball is given by the chart `φ`;
* the *cross model*: two adapted tubes, around the upper and the lower band, and an embedding `j`
  of `T₀ × ℝ` in `M` which near the curve `y = 1/2` of the punctured torus is the first tube, near
  the curve `x = 1/2` the second tube, and near their crossing the chart of the ball, with
  explicit heights.

The coordinate `x` of the plane along the curve `y = 1/2` corresponds to the coordinate
`X = 8 (x - 1/2)` along the first axis of the ball, so the window `|X| ≤ 5/2` of the ball is the
window `|x - 1/2| ≤ 5/16` of the curve; likewise for `y` and the second axis.

## Main definitions

* `Skein.KCF.alongFirst`, `Skein.KCF.alongSecond`: the frames of the ball along a strip.
* `Skein.KCF.IsAdaptedTube`: a tube adapted to the ball.
* `Skein.KCF.slabPoint`: the model of the thickened crossing in the ball.
* `Skein.KCF.IsCrossModel`: the model of a crossing of two bands.
* `Skein.KCF.crossMap`, `Skein.KCF.IsCrossData`, `Skein.KCF.crossEmbedding`: the model map over
  the cross of the plane given by a ball and two adapted tubes, and the map of the thickened
  punctured torus that it induces.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-- A smooth increasing function of `t` with values in the open interval `(-r, r)`, zero at
`0`. -/
def level (r t : ℝ) : ℝ :=
  r * t / Real.sqrt (1 + t * t)

/-- A smooth nondecreasing function equal to `-1` for `t ≤ -2/3`, to `0` for `|t| ≤ 1/3` and to
`1` for `t ≥ 2/3`. -/
def tilt (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t + 2) + Real.smoothTransition (3 * t - 1) - 1

/-- The height in the ball of the point of the model at the height `t` over the point `(X, Y)`:
`level r t + tilt t * (hill X * hill Y)`.  For `t ≥ 2/3` it is `level r t` above the strand
`Z = hill X` on the first axis and above the strand `Z = hill Y` on the second; for `t ≤ -2/3` it
is `level r t` above the strand `Z = -hill X` on the first axis and above the strand `Z = -hill Y`
on the second; for `|t| ≤ 1/3`, and wherever `X² ≥ 1` or `Y² ≥ 1`, it is `level r t`.  It is
strictly increasing in `t`. -/
def slabHeight (r X Y t : ℝ) : ℝ :=
  level r t + tilt t * (hill X * hill Y)

/-- The point of `ℝ³` over the point `(x, y)` of the plane at the height `t` of the model of the
thickened crossing: `(8 (x - 1/2), 8 (y - 1/2), slabHeight r (8 (x - 1/2)) (8 (y - 1/2)) t)`. -/
def slabPoint (r x y t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[8 * (x - 1 / 2), 8 * (y - 1 / 2), slabHeight r (8 * (x - 1 / 2)) (8 * (y - 1 / 2)) t]

/-- The frame of `ℝ³` along a strip `(t, s) ↦ (t, s / 4, h t)` which runs along the first axis:
the point `(8 (x - 1/2), 8 u, h (8 (x - 1/2)) + z)`.  The variable `x` runs along the strip, `u`
across it and `z` is the height above it. -/
def alongFirst (h : ℝ → ℝ) (x u z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[8 * (x - 1 / 2), 8 * u, h (8 * (x - 1 / 2)) + z]

/-- The frame of `ℝ³` along a strip `(t, s) ↦ (s / 4, t, h t)` which runs along the second axis:
the point `(-8 u, 8 (y - 1/2), h (8 (y - 1/2)) + z)`.  The variable `y` runs along the strip, `u`
across it and `z` is the height above it; the sign makes the frame positively oriented. -/
def alongSecond (h : ℝ → ℝ) (y u z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(8 * u), 8 * (y - 1 / 2), h (8 * (y - 1 / 2)) + z]

/-- The inner cube of `ℝ³`: the points all of whose coordinates lie in `[-5/2, 5/2]`.  It lies in
the interior of the standard ball and contains the model of the thickened crossing. -/
def innerCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ k, |p k| ≤ 5 / 2}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `π : ℝ³ → M` is a tube around the band `c`, adapted to the ball `φ` along the frame
`F`.  It is an orientation-preserving smooth map with injective differential whose fibres are the
classes modulo the translation by `1` of the first coordinate.  Its flat strip of half-width `r`
is the band, reparametrised: `π (x, u, 0) = c (S x, e u)`, for a smooth `S` with nowhere zero
derivative which shifts by `1` or `-1` when `x` grows by `1`.  On the window `|x - 1/2| ≤ 5/16` and
for `|u|, |z| ≤ r` it is the frame seen through the ball: `π (x, u, z) = φ (F x u z)`; over the
rest of a period, `5/16 < |x - 1/2| ≤ 1/2`, it misses the image of the inner cube. -/
structure IsAdaptedTube (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (F : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ × ℝ → M) (S : ℝ → ℝ) (e r : ℝ)
    (π : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  radius_pos : 0 < r
  radius_le : |e| * r ≤ 1
  cover : IsLatticeCover I π
    (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
  preserves : (Manifold.Orientation.euclidean 3).Preserves o π
  contDiff : ContDiff ℝ ∞ S
  deriv_ne : ∀ x, deriv S x ≠ 0
  shift : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S (x + 1) = S x + m
  flat : ∀ x u : ℝ, |u| ≤ r → π !₂[x, u, 0] = c (S x, e * u)
  adapted : ∀ x u z : ℝ, |x - 1 / 2| ≤ 5 / 16 → |u| ≤ r → |z| ≤ r → π !₂[x, u, z] = φ (F x u z)
  notMem_innerCube : ∀ x u z : ℝ, 5 / 16 < |x - 1 / 2| → |x - 1 / 2| ≤ 1 / 2 →
    π !₂[x, u, z] ∉ φ '' innerCube

open Skein.Punctured in
/-- The model of a crossing of the bands `b i₁` (upper) and `b i₂` (lower) in the ball `φ`: tubes
`π₁`, `π₂` around the two bands, adapted to the ball along the upper and the lower strand of the
standard crossing, with disjoint ranges which miss the other bands; and a smooth injective
orientation-preserving map `j` of the thickened once-punctured torus to `M` whose range misses the
other bands.  Over the points of the plane at distance at most `r` from the line `y = 1/2`, away
from the window of the crossing, `j` is the first tube, with the height `level r t`; over the
points at distance at most `r` from the line `x = 1/2`, away from the window, it is the second
tube; and over the points of the window at distance at most `r` from one of the two lines it is
the ball after `Skein.KCF.slabPoint`. -/
structure IsCrossModel (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (S₁ S₂ : ℝ → ℝ) (e₁ e₂ r : ℝ)
    (π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M) (j : Surface.puncturedTorus × ℝ → M) : Prop where
  tube₁ : IsAdaptedTube o φ (alongFirst hill) (b i₁) S₁ (32 * e₁) r π₁
  tube₂ : IsAdaptedTube o φ (alongSecond fun t => -hill t) (b i₂) S₂ (-(32 * e₂)) r π₂
  disjoint_tubes : Disjoint (range π₁) (range π₂)
  notMem_tube₁ : ∀ k, k ≠ i₁ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ range π₁
  notMem_tube₂ : ∀ k, k ≠ i₂ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ range π₂
  contMDiff : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j
  injective : Function.Injective j
  preserves :
    (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)).Preserves
      o j
  notMem_range : ∀ k, k ≠ i₁ → k ≠ i₂ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b k p ∉ range j
  arm₁ : ∀ x y t : ℝ, 1 / 4 ≤ |x - 1 / 2| → |x - 1 / 2| ≤ 1 / 2 → |y - 1 / 2| ≤ r →
    j (proj (x, y), t) = π₁ !₂[x, y - 1 / 2, level r t]
  arm₂ : ∀ x y t : ℝ, |x - 1 / 2| ≤ r → 1 / 4 ≤ |y - 1 / 2| → |y - 1 / 2| ≤ 1 / 2 →
    j (proj (x, y), t) = π₂ !₂[y, 1 / 2 - x, level r t]
  window : ∀ x y t : ℝ, |x - 1 / 2| ≤ 5 / 16 ∧ |y - 1 / 2| ≤ r ∨
      |x - 1 / 2| ≤ r ∧ |y - 1 / 2| ≤ 5 / 16 →
    j (proj (x, y), t) = φ (slabPoint r x y t)

/-! ### The model map -/

open Skein.Punctured

/-- The model map over the cross, in the coordinates of `ℝ³`.  With `x'`, `y'` the differences of
the first two coordinates from the nearest half-integers: over the window `|x'|, |y'| ≤ 5/16` it is
the ball `φ` after `slabPoint`; elsewhere it is the first tube at `(x, y', level r t)` where
`|y'| < |x'|` and the second tube at `(y, -x', level r t)` otherwise. -/
def crossMap (φ π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    M :=
  if |p 0 - 1 / 2 - round (p 0 - 1 / 2)| ≤ 5 / 16 ∧ |p 1 - 1 / 2 - round (p 1 - 1 / 2)| ≤ 5 / 16
  then φ (slabPoint r (1 / 2 + (p 0 - 1 / 2 - round (p 0 - 1 / 2)))
    (1 / 2 + (p 1 - 1 / 2 - round (p 1 - 1 / 2))) (p 2))
  else if |p 1 - 1 / 2 - round (p 1 - 1 / 2)| < |p 0 - 1 / 2 - round (p 0 - 1 / 2)|
  then π₁ !₂[p 0, p 1 - 1 / 2 - round (p 1 - 1 / 2), level r (p 2)]
  else π₂ !₂[p 1, -(p 0 - 1 / 2 - round (p 0 - 1 / 2)), level r (p 2)]

/-- The hypotheses shared by the CROSSMAP packages: the ball, two tubes of radius `6 r` adapted
along the two strands of the standard crossing, with disjoint ranges. -/
structure IsCrossData (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (c₁ c₂ : ℝ × ℝ → M) (S₁ S₂ : ℝ → ℝ) (e₁ e₂ r : ℝ)
    (π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  ball : IsOrientedBall o φ
  tube₁ : IsAdaptedTube o φ (alongFirst hill) c₁ S₁ (32 * e₁) (6 * r) π₁
  tube₂ : IsAdaptedTube o φ (alongSecond fun t => -hill t) c₂ S₂ (-(32 * e₂)) (6 * r) π₂
  side₁ : |e₁| = 1
  side₂ : |e₂| = 1
  disjoint_tubes : Disjoint (range π₁) (range π₂)

/-- The embedding of the thickened punctured torus carried by the model map. -/
def crossEmbedding (φ π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) :
    Surface.puncturedTorus × ℝ → M :=
  spaceDescent fun p : EuclideanSpace ℝ (Fin 3) =>
    crossMap φ π₁ π₂ r !₂[(squeeze (6 * r) (p 0, p 1)).1, (squeeze (6 * r) (p 0, p 1)).2, p 2]

end Skein.KCF
