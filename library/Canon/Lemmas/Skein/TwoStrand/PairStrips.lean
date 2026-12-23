/-
The strips of the orbit picture of two strands and of its relatives.
-/
import Canon.Lemmas.Skein.TwoStrand.Profile
import Canon.Lemmas.Skein.TwoStrand.ModelBasic
import Canon.Lemmas.Skein.Kauffman.DiamondLoop
import Canon.Lemmas.Skein.Kauffman.StandardCrossing

/-!
# The orbit picture of two strands

Two parallel bands twisted once about each other are, after the two framing turns are taken out,
a pair of bands crossing twice.  This file draws this *orbit picture*, and the pictures which
its skein expansion needs, in the coordinates `(u, v, z) = (p 0, p 1, p 2)` of `ℝ³`, inside the
standard ball `|u|, |v|, |z| ≤ 3`.

All bands are *graph strips*: images of the rectangle `[-3, 3] × [-1, 1]` under maps
`(u, s) ↦ (u, Y u + s / 16, Z (u, s))`, of width `1/8` in the direction of `v`.  The two strands
carry a sign `ς = ±1`; the centre line of the strand `ς` is the graph `v = ς * profile u`, so that
the strands cross over `u = -1` and over `u = 1`, and run along `v = ς` near the two ends
`u = ±3`.

## Main definitions

* `Skein.TwoStrand.pairStrip e₁ e₂ θ ς`: the strand `ς` of the picture in which the strand `e₁`
  passes over the other one at `u = -1` and the strand `e₂` passes over at `u = 1`, deformed
  with the parameters `θ = (θ₁, θ₂, θ₃)`: at `θ = 0` it is the picture itself, at `θ = (1, 1, 1)`
  the straight strip `Skein.TwoStrand.strip ς (1/16)`.
* `Skein.TwoStrand.pairSet e₁ e₂`: the picture, the union of its two strands.
* `Skein.TwoStrand.orbitPair = pairSet 1 (-1)`: the orbit picture.  At each of its crossings the
  strand which runs towards smaller `v` as `u` increases is the upper one.
* `Skein.TwoStrand.capPair`: the two turn-backs: planar bands, each joining the two ends of the
  straight pair on one side, with their tips at `|u| = 1 + 1/8`.
* `Skein.TwoStrand.crossChart u₀ σ`: the affine chart of a crossing: a turn by one eighth of a
  full turn to the right (`σ = 1`) or to the left (`σ = -1`), the scale `1/8 · √2` and the
  translation to `(u₀, 0, 0)`.
* `Skein.TwoStrand.orbitStrip`, `Skein.TwoStrand.placeFamily`, `Skein.TwoStrand.moveFamily`,
  `Skein.TwoStrand.throughFamily`: the strips and the one-parameter families of strips used in
  the proof of the skein expansion of the orbit picture.
* `Skein.TwoStrand.smoothPair a b`: the four pictures obtained by smoothing both crossings.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

/-- The height function of the strand `ς` of a picture with two crossings: a hill of sign `e₁`
over the crossing at `u = -1` and a hill of sign `e₂` over the crossing at `u = 1`, both constant
along the lines which are orthogonal to the strand there. -/
def height (e₁ e₂ ς : ℝ) (q : ℝ × ℝ) : ℝ :=
  e₁ * hill (8 * (q.1 + 1) - ς * q.2 / 4) + e₂ * hill (8 * (q.1 - 1) + ς * q.2 / 4)

/-- The strand `ς` of the pictures of two strands crossing twice, with three deformation
parameters `θ = (θ₁, θ₂, θ₃)`: the point `pairStrip e₁ e₂ θ ς (u, s)` is

`(u, ς ((1 - θ₂) profile u + θ₂) + s / 16,
  ς ((1 - θ₁) height e₁ e₂ ς (u, s) + θ₁ (1 - θ₃) e₁ bump u))`.

At `θ = 0` the strand `e₁` is the upper one at the crossing over `u = -1` and the strand `e₂` is
the upper one at the crossing over `u = 1`.  The parameter `θ₁` replaces the hills by a plateau
which lifts the whole middle part of the strand `e₁` above the other strand (this needs
`e₁ = e₂`), the parameter `θ₂` then pulls the centre lines apart to the lines `v = ±1`, and the
parameter `θ₃` finally lowers the plateau. -/
def pairStrip (e₁ e₂ : ℝ) (θ : ℝ × ℝ × ℝ) (ς : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, ς * ((1 - θ.2.1) * profile q.1 + θ.2.1) + q.2 / 16,
    ς * ((1 - θ.1) * height e₁ e₂ ς q + θ.1 * (1 - θ.2.2) * e₁ * bump q.1)]

/-- The picture of two strands crossing twice: the strand `e₁` passes over the other one at
`u = -1`, the strand `e₂` at `u = 1`. -/
def pairSet (e₁ e₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  pairStrip e₁ e₂ 0 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
    pairStrip e₁ e₂ 0 (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)

/-- **The orbit picture of two strands**: two bands of width `1/8` in the standard ball, with
the centre lines `v = profile u` and `v = -profile u` over `-3 ≤ u ≤ 3`.  They cross over
`u = -1`, where the first strand is the upper one, and over `u = 1`, where the second strand is
the upper one: at both crossings the upper strand is the one which runs towards smaller `v` as
`u` increases.  Away from the crossings the bands lie in the plane `z = 0`, and for
`35/16 ≤ |u|` they are the straight pair `Skein.TwoStrand.straightPair 1 (1/16) 3`. -/
def orbitPair : Set (EuclideanSpace ℝ (Fin 3)) :=
  pairSet 1 (-1)

/-- **The turn-backs of the orbit picture**: two bands of width `1/8` in the plane `z = 0`,
mirror images of each other in the plane `u = 0`.  Each is a cap with its tip at
`|u| = 1 + 1/8`, around the curve `profile u = corner (1/8) v`, `1 ≤ |u|`, whose two legs run into
the two bands of the straight pair `Skein.TwoStrand.straightPair 1 (1/16) 3` on its side. -/
def capPair : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 1 ≤ |p 0| ∧ |p 0| ≤ 3 ∧ |profile (p 0) - corner (1 / 8) (p 1)| ≤ 1 / 16}

/-- The two bands of the pictures `Skein.TwoStrand.pairSet` pressed into the plane `z = 0`. -/
def flatPair : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |p 0| ≤ 3 ∧ (|p 1 - profile (p 0)| ≤ 1 / 16 ∨ |p 1 + profile (p 0)| ≤ 1 / 16)}

/-- The two bands in the plane `z = 0` with the centre lines `v = ± throughProfile u`: the
pictures `Skein.TwoStrand.pairSet` with both crossings smoothed in the way which lets each
strand stay on its side. -/
def throughPair : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |p 0| ≤ 3 ∧ |(|p 1|) - throughProfile (p 0)| ≤ 1 / 16}

/-- The shear of the rectangle `[-3, 3] × [-1, 1]` which makes the cross-sections of the strand
`ς` orthogonal to its centre line near the two crossings: `(u, s) ↦ (u - ς slope u s / 32, s)`.
It is the identity for `5/2 ≤ |u|`. -/
def shear (ς : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - ς * slope q.1 * q.2 / 32, q.2)

/-- The strand `ς` of the picture `Skein.TwoStrand.pairSet e₁ e₂`, parametrised so that near the
crossings its cross-sections are orthogonal to its centre line: there it is the image of a band
of the standard crossing under `Skein.TwoStrand.crossChart`. -/
def orbitStrip (e₁ e₂ ς : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pairStrip e₁ e₂ 0 ς (shear ς q)

/-- The segment from the straight strip `ς` to the strand `ς` of the picture
`Skein.TwoStrand.pairSet e₁ e₂` in the parametrisation `Skein.TwoStrand.orbitStrip`; only its
two ends, at the parameters `0` and `1`, are used. -/
def placeFamily (e₁ e₂ ς : ℝ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - x.1) • strip ς (1 / 16) x.2 + x.1 • orbitStrip e₁ e₂ ς x.2

/-- The path of deformation parameters from `(1, 1, 1)` at the time `0` to `(0, 0, 0)` at the
time `1`: first `θ₃` goes from `1` to `0`, then `θ₂`, then `θ₁`. -/
def moveAngle (τ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - Real.smoothTransition (3 * τ - 2), 1 - Real.smoothTransition (3 * τ - 1),
    1 - Real.smoothTransition (3 * τ))

/-- The isotopy from the straight strip `ς`, at the time `0`, to the strand `ς` of the picture
`Skein.TwoStrand.pairSet e e` in which one strand passes over the other at both crossings, at
the time `1`. -/
def moveFamily (e ς : ℝ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pairStrip e e (moveAngle x.1) ς x.2

/-- The isotopy in the plane `z = 0` from the straight strip `ς`, at the time `0`, to the band
`ς` of `Skein.TwoStrand.throughPair`, at the time `1`. -/
def throughFamily (ς : ℝ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.2.1, ς * ((1 - x.1) + x.1 * throughProfile x.2.1) + x.2.2 / 16, 0]

/-- The affine chart of a crossing of the pictures of two strands: the standard crossing, turned
by one eighth of a full turn and scaled by `1/8` along its two diagonals, is put at the point
`(u₀, 0, 0)`: `crossChart u₀ σ p = (u₀ + (p 0 + σ p 1) / 8, (p 1 - σ p 0) / 8, p 2)`,
`σ = ±1`. -/
def crossChart (u₀ σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u₀ + (p 0 + σ * p 1) / 8, (p 1 - σ * p 0) / 8, p 2]

/-- The four pictures obtained from the pictures `Skein.TwoStrand.pairSet` by smoothing both
crossings: at the crossing over `u = -1` in the way `a`, at the crossing over `u = 1` in the way
`b`, where `0` is the smoothing which lets each strand stay on its side and `1` the smoothing
which turns both strands back. -/
def smoothPair (a b : Fin 2) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (flatPair \ (crossChart (-1) 1 '' KauffmanSphere.crossBox ∪
      crossChart 1 1 '' KauffmanSphere.crossBox)) ∪
    crossChart (-1) 1 '' (![zeroSmoothing, inftySmoothing] a ∩ KauffmanSphere.crossBox) ∪
    crossChart 1 1 '' (![zeroSmoothing, inftySmoothing] b ∩ KauffmanSphere.crossBox)

/-- A one-parameter family of pairs of strips `F ς : (τ, u, s) ↦ F ς (τ, u, s)`, `ς = ±1`, which
does not move near the two ends `u = ±3` and at every time of the set `S` consists of two
disjoint embedded strips in the standard ball. -/
structure IsPairFamily (F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (S : Set ℝ) : Prop where
  /-- The strips depend smoothly on the time and the point. -/
  contDiff : ∀ ς, ContDiff ℝ ∞ (F ς)
  /-- Near the two ends the strips do not move. -/
  ends : ∀ ς, ς = 1 ∨ ς = -1 → ∀ τ u s, u ∈ Icc (-3 : ℝ) 3 → u ≤ -3 + 1 / 2 ∨ 3 - 1 / 2 ≤ u →
    |s| ≤ 1 → F ς (τ, u, s) = F ς (0, u, s)
  /-- At the times of `S` the strips lie in the standard ball. -/
  mem : ∀ τ ∈ S, ∀ ς, ς = 1 ∨ ς = -1 → ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
    F ς (τ, q) ∈ standardBall
  /-- At the times of `S` the strips are immersed. -/
  imm : ∀ τ ∈ S, ∀ ς, ς = 1 ∨ ς = -1 → ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F ς (τ, q)) q)
  /-- At the times of `S` the strips are embedded and disjoint. -/
  inj : ∀ τ ∈ S, ∀ ς, ς = 1 ∨ ς = -1 → ∀ ς', ς' = 1 ∨ ς' = -1 →
    ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
    F ς (τ, q) = F ς' (τ, q') → ς = ς' ∧ q = q'

/-- The set swept out at the time `τ` by a one-parameter family of pairs of strips. -/
def pairImage (F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun q : ℝ × ℝ => F 1 (τ, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
    (fun q : ℝ × ℝ => F (-1) (τ, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)

end TwoStrand

end Skein
