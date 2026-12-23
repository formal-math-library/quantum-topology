/-
The pictures with turn-backs in the computation of the full twist of three strands.
-/
import Canon.Lemmas.Skein.TripleTwistPicture

/-!
# The pictures with turn-backs of the full twist of three strands

The full twist of three parallel strips is computed by three uses of the two-strand twist
lemma: for the pair `out`, `far` in a round tube about the axis of the cylinder, for the pair
`out`, `inn` in a round tube over the zone `A` and for the pair `far`, `inn` in a round tube
over the zone `B`.  Each use leaves a picture in which the two strips of the pair are replaced,
inside the tube, by the turn-backs `Skein.TwoStrand.turnBacks`.  This file names the three
tubes, the three pairs of turn-backs and the four pictures with turn-backs which occur in the
result.

## Main definitions

* `Skein.TripleTwist.tubeAxis`, `Skein.TripleTwist.tubeA`, `Skein.TripleTwist.tubeB`: the
  round tubes of radius `7 s / 2` about the axis, about the line through the midpoint of `out`
  and `inn` over the heights `[-7a/8, -a/8]`, and about the line through the midpoint of `far`
  and `inn` over the heights `[a/8, 7a/8]`.
* `Skein.TripleTwist.capAxis`, `Skein.TripleTwist.capA`, `Skein.TripleTwist.capB`: the
  turn-backs of the three pairs, in the plane through the two strips of the pair.
* `Skein.TripleTwist.picAxis`, `Skein.TripleTwist.picA`, `Skein.TripleTwist.picB`,
  `Skein.TripleTwist.picAB`: the pictures with the turn-backs of `out` and `far`, of `out` and
  `inn`, of `far` and `inn`, and with the turn-backs both of `out` and `inn` and of `far` and
  `inn`.
-/

open Set
open Complex (I exp)

noncomputable section

namespace Skein.TripleTwist

open StripTube

/-- The round tube of radius `7 s / 2` about the axis of the cylinder, over the heights
`[-δ, δ]`: it contains the strips `out` and `far` and misses the strip `inn`. -/
def tubeAxis (s δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ctube (Icc (-δ) δ) 0 (7 * s / 2)

/-- The round tube of radius `7 s / 2` about the line through the midpoint of `out` and `inn`,
over the heights `[-7a/8, -a/8]` of the zone `A`: it misses the strip `far`. -/
def tubeA (s a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ctube (Icc (-(7 * a / 8)) (-(a / 8))) (midA s) (7 * s / 2)

/-- The round tube of radius `7 s / 2` about the line through the midpoint of `far` and `inn`,
over the heights `[a/8, 7a/8]` of the zone `B`: it misses the strip `out`. -/
def tubeB (s a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ctube (Icc (a / 8) (7 * a / 8)) (midB s) (7 * s / 2)

/-- The turn-backs of the strips `out` and `far` of half-width `w`: two bands in the plane
through the two strips, inside the tube about the axis. -/
def capAxis (s w δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  aff 0 0 1 '' TwoStrand.turnBacks (3 * s) w (2 * w) δ

/-- The turn-backs of the strips `out` and `inn` of half-width `w`: two bands in the plane
through the two strips, inside the tube of the zone `A`. -/
def capA (s w a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
    TwoStrand.turnBacks (5 * s / 2) w (2 * w) (3 * a / 8)

/-- The turn-backs of the strips `far` and `inn` of half-width `w`: two bands in the plane
through the two strips, inside the tube of the zone `B`. -/
def capB (s w a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
    TwoStrand.turnBacks (5 * s / 2) w (2 * w) (3 * a / 8)

/-- The picture with the turn-backs of `out` and `far`: the static triple with the strips `out`
and `far` replaced by their turn-backs. -/
def picAxis (s w δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (triPic w δ (fun k _ => pos s k) (fun _ _ => 0) \ tubeAxis s δ) ∪ capAxis s w δ

/-- The picture with the turn-backs of `out` and `inn`: the three strips at their static
positions, the bands of `out` and `inn` tilted into the plane of this pair over the zone `A`
and those of `far` and `inn` into the plane of that pair over the zone `B`, with the strips
`out` and `inn` replaced in the tube of the zone `A` by their turn-backs. -/
def picA (s w a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (triPic w δ (pairPos s 0 0) (pairAngle a 1 1 0 0) \ tubeA s a) ∪ capA s w a

/-- The picture with the turn-backs of `far` and `inn`: the three strips at their static
positions, the bands of `far` and `inn` tilted into the plane of this pair over the zone `B`,
with the strips `far` and `inn` replaced in the tube of the zone `B` by their turn-backs. -/
def picB (s w a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (triPic w δ (pairPos s 0 0) (pairAngle a 0 1 0 0) \ tubeB s a) ∪ capB s w a

/-- The picture with both the turn-backs of `out` and `inn` and those of `far` and `inn`: the
picture `Skein.TripleTwist.picA` with the strips `far` and `inn` replaced in the tube of the
zone `B` by their turn-backs. -/
def picAB (s w a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (picA s w a δ \ tubeB s a) ∪ capB s w a

/-- The centre lines of the pictures with turn-backs are those of the static triple. -/
theorem pairPos_zero (s : ℝ) (k : Fin 3) (y : ℝ) : pairPos s 0 0 k y = pos s k := by
  fin_cases k <;> simp [pairPos, pos, turn]

end Skein.TripleTwist
