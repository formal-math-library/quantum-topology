/-
The immersion of the plumbing of two bands in the plane, in the coordinates of the universal
cover of the punctured torus.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingFold
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingProfiles
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plumbing of two bands in the plane

In the plane with coordinates `(u, v)`, the horizontal band `|v - 1/2| < 1/4` and the vertical
strip `|u - 1/2| < 1/30`, with their translates by the integer lattice, cover a neighbourhood of
two simple closed curves of the once-punctured torus which cross once: two annuli plumbed along a
square.  This file defines a map `planeMap` of the plane to the plane, invariant under the
lattice, which immerses this neighbourhood in the twice-punctured disc, and a height function
`planeHeight` which separates the two sheets of the immersion.

The map is the fold `(μ, ϑ) ↦ fold μ ϑ` of `Skein.TwicePuncturedDisc.Plumbing.foldX` after a map
`(u, v) ↦ (μ, ϑ)`:

* on the band, `ϑ = 2πu - π + 2/5 + π shear ν` and `μ = sin ϑ + 1/40 sin (πν)`, where `ν` is the
  signed distance of `v` to the nearest half-integer: the band is a neighbourhood of the sine
  curve, which the fold sends to the figure-eight curve, and the band turns by half a turn across
  its core;
* on the strip outside the band, `ϑ = -ϑ₀ turn (sin (πw))` and `μ = sin ϑ₀ + 1/40 cos (πw)`, where
  `ϑ₀ = 2πa + 2/5`, `a` is the signed distance of `u` to the nearest half-integer and `w` is the
  signed distance of `v` to the nearest integer: an arch over the branch point `(2, 0)` of the
  fold joining the two edges of the band.

## Main definitions

* `Skein.TwicePuncturedDisc.Plumbing.band`, `Skein.TwicePuncturedDisc.Plumbing.strip`: the two
  regions of the plane.
* `Skein.TwicePuncturedDisc.Plumbing.planeMap`, `Skein.TwicePuncturedDisc.Plumbing.planeHeight`:
  the map and the height.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The horizontal bands: the points of the plane whose second coordinate is at distance less than
`1/4` from a half-integer. -/
def band : Set (ℝ × ℝ) :=
  {q | |offHalf q.2| < 1 / 4}

/-- The vertical strips: the points of the plane whose first coordinate is at distance less than
`1/30` from a half-integer. -/
def strip : Set (ℝ × ℝ) :=
  {q | |offHalf q.1| < 1 / 30}

/-- The angle of a point of the band. -/
def bandAngle (q : ℝ × ℝ) : ℝ :=
  2 * π * q.1 - π + 2 / 5 + π * shear (offHalf q.2)

/-- The transverse coordinate of a point of the band in the cylinder. -/
def bandMu (q : ℝ × ℝ) : ℝ :=
  sin (bandAngle q) + 1 / 40 * sin (π * offHalf q.2)

/-- The angle at which a vertical strip leaves the band. -/
def stripBase (q : ℝ × ℝ) : ℝ :=
  2 * π * offHalf q.1 + 2 / 5

/-- The angle of a point of the strip. -/
def stripAngle (q : ℝ × ℝ) : ℝ :=
  -(stripBase q * turn (sin (π * offInt q.2)))

/-- The transverse coordinate of a point of the strip in the cylinder. -/
def stripMu (q : ℝ × ℝ) : ℝ :=
  sin (stripBase q) + 1 / 40 * cos (π * offInt q.2)

/-- The transverse coordinate in the cylinder of a point of the plane: that of the band on the
band, that of the strip elsewhere. -/
def planeMu (q : ℝ × ℝ) : ℝ :=
  if |offHalf q.2| < 1 / 4 then bandMu q else stripMu q

/-- The angle of a point of the plane: that of the band on the band, that of the strip
elsewhere. -/
def planeAngle (q : ℝ × ℝ) : ℝ :=
  if |offHalf q.2| < 1 / 4 then bandAngle q else stripAngle q

/-- The map of the plane which immerses the plumbing of the band and the strip in the
twice-punctured disc: the fold of the cylinder after the coordinates `planeMu`, `planeAngle`. -/
def planeMap (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[foldX (planeMu q) (planeAngle q), foldY (planeMu q) (planeAngle q)]

/-- The height over the plumbing of the band and the strip: the lift of the angle on the band,
and `0` elsewhere.  It is `1` on the part of the band near the angles `0` modulo `2π` and `0` near
the angles `π`, where the band passes a second time. -/
def planeHeight (q : ℝ × ℝ) : ℝ :=
  if |offHalf q.2| < 1 / 4 then lift (bandAngle q) else 0

/-- A point of the plane lies in `band` exactly when its second coordinate is at distance less than
`1/4` from a half-integer. -/
theorem mem_band {q : ℝ × ℝ} : q ∈ band ↔ |offHalf q.2| < 1 / 4 := Iff.rfl

/-- A point of the plane lies in `strip` exactly when its first coordinate is at distance less than
`1/30` from a half-integer. -/
theorem mem_strip {q : ℝ × ℝ} : q ∈ strip ↔ |offHalf q.1| < 1 / 30 := Iff.rfl

/-! ### The map on the band and off the band -/

/-- On the band, `planeMap` is the fold of the coordinates `bandMu`, `bandAngle` of the band. -/
theorem planeMap_of_mem_band {q : ℝ × ℝ} (hq : q ∈ band) :
    planeMap q = !₂[foldX (bandMu q) (bandAngle q), foldY (bandMu q) (bandAngle q)] := by
  rw [planeMap, planeMu, planeAngle, if_pos (mem_band.1 hq), if_pos (mem_band.1 hq)]

/-- Off the band, `planeMap` is the fold of the coordinates `stripMu`, `stripAngle` of the strip. -/
theorem planeMap_of_notMem_band {q : ℝ × ℝ} (hq : q ∉ band) :
    planeMap q = !₂[foldX (stripMu q) (stripAngle q), foldY (stripMu q) (stripAngle q)] := by
  rw [planeMap, planeMu, planeAngle, if_neg (mt mem_band.2 hq), if_neg (mt mem_band.2 hq)]

/-- On the band, the height `planeHeight` is the lift of the angle `bandAngle`. -/
theorem planeHeight_of_mem_band {q : ℝ × ℝ} (hq : q ∈ band) :
    planeHeight q = lift (bandAngle q) :=
  if_pos hq

/-- Off the band, the height `planeHeight` vanishes. -/
theorem planeHeight_of_notMem_band {q : ℝ × ℝ} (hq : q ∉ band) : planeHeight q = 0 :=
  if_neg hq

/-! ### Invariance under the lattice -/

/-- The set `band` is invariant under translations by vectors with integer coordinates. -/
theorem add_mem_band_iff {q : ℝ × ℝ} (m n : ℤ) : q + ((m : ℝ), (n : ℝ)) ∈ band ↔ q ∈ band := by
  simp only [mem_band, Prod.snd_add, offHalf_add_intCast]

/-- A translation by the integer vector `(m, n)` adds `m * (2 * π)` to the angle `bandAngle`. -/
theorem bandAngle_add (q : ℝ × ℝ) (m n : ℤ) :
    bandAngle (q + ((m : ℝ), (n : ℝ))) = bandAngle q + m * (2 * π) := by
  simp only [bandAngle, Prod.fst_add, Prod.snd_add, offHalf_add_intCast]
  ring

/-- The coordinate `bandMu` is invariant under translations by vectors with integer coordinates. -/
theorem bandMu_add (q : ℝ × ℝ) (m n : ℤ) : bandMu (q + ((m : ℝ), (n : ℝ))) = bandMu q := by
  simp only [bandMu, bandAngle_add, Prod.snd_add, offHalf_add_intCast, sin_add_int_mul_two_pi]

/-- The angle `stripBase` is invariant under translations by vectors with integer coordinates. -/
theorem stripBase_add (q : ℝ × ℝ) (m n : ℤ) :
    stripBase (q + ((m : ℝ), (n : ℝ))) = stripBase q := by
  simp only [stripBase, Prod.fst_add, offHalf_add_intCast]

/-- The angle `stripAngle` is invariant under translations by vectors with integer coordinates. -/
theorem stripAngle_add (q : ℝ × ℝ) (m n : ℤ) :
    stripAngle (q + ((m : ℝ), (n : ℝ))) = stripAngle q := by
  simp only [stripAngle, stripBase_add, Prod.snd_add, offInt_add_intCast]

/-- The coordinate `stripMu` is invariant under translations by vectors with integer coordinates. -/
theorem stripMu_add (q : ℝ × ℝ) (m n : ℤ) : stripMu (q + ((m : ℝ), (n : ℝ))) = stripMu q := by
  simp only [stripMu, stripBase_add, Prod.snd_add, offInt_add_intCast]

/-- The first coordinate of the fold does not change when an integer multiple of `2 * π` is added to
the angle. -/
theorem foldX_add_int_mul_two_pi (μ ϑ : ℝ) (m : ℤ) : foldX μ (ϑ + m * (2 * π)) = foldX μ ϑ := by
  simp only [foldX, sin_add_int_mul_two_pi]

/-- The second coordinate of the fold does not change when an integer multiple of `2 * π` is added
to the angle. -/
theorem foldY_add_int_mul_two_pi (μ ϑ : ℝ) (m : ℤ) : foldY μ (ϑ + m * (2 * π)) = foldY μ ϑ := by
  simp only [foldY, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- The map of the plane is invariant under the translations by the vectors of the integer
lattice. -/
theorem planeMap_add (q : ℝ × ℝ) (m n : ℤ) : planeMap (q + ((m : ℝ), (n : ℝ))) = planeMap q := by
  by_cases hq : q ∈ band
  · rw [planeMap_of_mem_band hq, planeMap_of_mem_band ((add_mem_band_iff m n).2 hq), bandMu_add,
      bandAngle_add, foldX_add_int_mul_two_pi, foldY_add_int_mul_two_pi]
  · rw [planeMap_of_notMem_band hq, planeMap_of_notMem_band (mt (add_mem_band_iff m n).1 hq),
      stripMu_add, stripAngle_add]

/-- The height is invariant under the translations by the vectors of the integer lattice. -/
theorem planeHeight_add (q : ℝ × ℝ) (m n : ℤ) :
    planeHeight (q + ((m : ℝ), (n : ℝ))) = planeHeight q := by
  by_cases hq : q ∈ band
  · rw [planeHeight_of_mem_band hq, planeHeight_of_mem_band ((add_mem_band_iff m n).2 hq),
      bandAngle_add]
    exact lift_add_int_mul_two_pi _ _
  · rw [planeHeight_of_notMem_band hq,
      planeHeight_of_notMem_band (mt (add_mem_band_iff m n).1 hq)]

/-! ### The core of the band -/

/-- On the core line `v = 1/2` of the band the map of the plane is the figure-eight curve
`s ↦ (10/3 sin 2πs, 10/3 sin 2πs cos 2πs)`. -/
theorem planeMap_core (s : ℝ) :
    planeMap (s, 1 / 2) = !₂[10 / 3 * sin (2 * π * s), 10 / 3 * sin (2 * π * s) * cos (2 * π * s)] := by
  have h0 : offHalf (1 / 2 : ℝ) = 0 := by
    have := offHalf_of_abs_lt (x := 1 / 2) (k := 0) (by norm_num)
    simpa using this
  have hb : ((s, 1 / 2) : ℝ × ℝ) ∈ band := by
    rw [mem_band, h0]
    norm_num
  have ha : bandAngle (s, 1 / 2) = 2 * π * s := by
    simp only [bandAngle, h0, shear_zero]
    field_simp
    ring
  have hm : bandMu (s, 1 / 2) = sin (2 * π * s) := by
    simp only [bandMu, ha, h0]
    simp
  rw [planeMap_of_mem_band hb, ha, hm, foldX_sin, foldY_sin]

/-- On the core line `v = 1/2` of the band the height is the lift of the angle `2πs`. -/
theorem planeHeight_core (s : ℝ) : planeHeight (s, 1 / 2) = lift (2 * π * s) := by
  have h0 : offHalf (1 / 2 : ℝ) = 0 := by
    have := offHalf_of_abs_lt (x := 1 / 2) (k := 0) (by norm_num)
    simpa using this
  have hb : ((s, 1 / 2) : ℝ × ℝ) ∈ band := by
    rw [mem_band, h0]
    norm_num
  have ha : bandAngle (s, 1 / 2) = 2 * π * s := by
    simp only [bandAngle, h0, shear_zero]
    field_simp
    ring
  rw [planeHeight_of_mem_band hb, ha]

end Skein.TwicePuncturedDisc.Plumbing
