/-
The six framed links of a 5/2-skein relation on a torus in three-space.
-/
import Canon.Lemmas.Skein.FiveHalves.TwistBands
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.OrientedBall

/-!
# Six links of `ℝ³` which differ by the rational tangles `2`, `1`, `0`, `∞`, `-1`, `-1/2`

In the periodic chart of a thickened torus of `Canon.Lemmas.Skein.HopfTriple`, the cube
`[-3, 3]³` shows the standard crossing in the Hopf link `L₊`, the crossing with the other strand
on top in the link `L₋` of the same two bands, and the two smoothings in the knots `L₀` and
`L∞`.  Here are four more framed knots which agree with these links outside the cube: inside it
they show the two arcs of the `0`-smoothing turned about each other by a full turn in one
direction (`Skein.HopfTriple.twoLink`) or in the other (`Skein.HopfTriple.minusTwoLink`), and
the same for the `∞`-smoothing (`Skein.HopfTriple.minusHalfLink`, `Skein.HopfTriple.halfLink`).

## Main results

* `Skein.HopfTriple.exists_sextuple`: in the chart, the links `twoLink`, `L₊`, `L₀`, `L∞`, `L₋`,
  `minusHalfLink` show the rational tangles `2`, `1`, `0`, `∞`, `-1`, `-1/2`.
* `Skein.HopfTriple.exists_sextuple_neg`: in the chart with its first two coordinates
  exchanged, an oriented ball for the opposite orientation of `ℝ³`, the links `minusTwoLink`,
  `L₋`, `L₀`, `L∞`, `L₊`, `halfLink` show the same six tangles.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Skein.HopfTriple

open Skein.TorusChart

/-- The framed knot of `ℝ³` which is the knot `L₀` with its two arcs in the cube turned about
each other by a full turn, so that they cross twice as in the standard crossing. -/
def twoLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet (twistBands 1), 1, twistBands 1, isBandFamily_twistBands one_ne_zero, rfl⟩

/-- The framed knot of `ℝ³` which is the knot `L₀` with its two arcs in the cube turned about
each other by a full turn in the other direction. -/
def minusTwoLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet (twistBands (-1)), 1, twistBands (-1),
    isBandFamily_twistBands (neg_ne_zero.2 one_ne_zero), rfl⟩

/-- The framed knot of `ℝ³` which is the mirror image of `minusTwoLink`: the knot `L∞` with its
two arcs in the cube turned about each other by a full turn. -/
def minusHalfLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet (halfBands (-1)), 1, halfBands (-1),
    isBandFamily_halfBands (neg_ne_zero.2 one_ne_zero), rfl⟩

/-- The framed knot of `ℝ³` which is the mirror image of `twoLink`: the knot `L∞` with its two
arcs in the cube turned about each other by a full turn in the other direction. -/
def halfLink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bandSet (halfBands 1), 1, halfBands 1, isBandFamily_halfBands one_ne_zero, rfl⟩

/-- **Six links of a 5/2-skein relation in `ℝ³`.**  The torus chart is an oriented coordinate
ball of `ℝ³` in which the links `twoLink`, `L₊`, `L₀`, `L∞`, `L₋`, `minusHalfLink` are the two
positive half twists, the standard crossing, its two smoothings, the crossing with the other
strand on top and the quarter turn of the two positive half twists; outside it they coincide,
and the two bands of each of the two crossings are pieces of the bands of `L₊` and of `L₋` run
through lengthwise. -/
theorem exists_sextuple :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
      (plusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
      (minusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
      IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip) ∧
    (twoLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (({p |
          |p 1 - p 0 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1))} ∪
        {p | |p 1 - p 0 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = -(smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1)))}) ∩
          standardBall) ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (crossingTangle ∩ standardBall) ∧
    (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (zeroSmoothing ∩ standardBall) ∧
    (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (inftySmoothing ∩ standardBall) ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    (minusHalfLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (({p |
          |p 0 + p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0))} ∪
        {p | |p 0 + p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = -(smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0)))}) ∩
          standardBall) ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (twoLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (minusHalfLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall := by
  have hI : ∀ t ∈ Set.Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := bandSet_twistBands_inter 1
  simp only [one_mul] at h2
  have hh := bandSet_halfBands_inter (-1)
  simp only [neg_one_mul, neg_neg] at hh
  rw [Set.union_comm] at hh
  refine ⟨torusChart, ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    ⟨2, plusBands, isBandFamily_plusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    ⟨2, minusBands, isBandFamily_minusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    h2, bandSet_plusBands_inter, bandSet_zeroBands_inter, bandSet_inftyBands_inter,
    bandSet_minusBands_inter, hh, bandSet_plusBands_diff_eq_twistBands (by simp),
    bandSet_plusBands_diff_eq_zeroBands, bandSet_plusBands_diff_eq_inftyBands,
    bandSet_plusBands_diff_eq_minusBands, bandSet_plusBands_diff_eq_halfBands (by simp)⟩
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_zero_apply (hI t ht)]
    rfl
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_one_apply (hI t ht)]
    rfl

/-! ### The chart with its first two coordinates exchanged -/

/-- The exchange of the first two coordinates, on a point given by its coordinates. -/
theorem swap_vec (a b c : ℝ) : swap !₂[a, b, c] = !₂[b, a, c] := by
  ext k
  fin_cases k
  · show swap !₂[a, b, c] 0 = b
    rw [swap_apply_zero]
    rfl
  · show swap !₂[a, b, c] 1 = a
    rw [swap_apply_one]
    rfl
  · show swap !₂[a, b, c] 2 = c
    rw [swap_apply_two]
    rfl

/-- The torus chart with its first two coordinates exchanged is an oriented coordinate ball of
`ℝ³` with the opposite orientation. -/
theorem isOrientedBall_torusChart_comp_swap :
    IsOrientedBall (-Manifold.Orientation.euclidean 3) (torusChart ∘ swap) := by
  have h0 : IsOrientedBall (-(-Manifold.Orientation.euclidean 3)) torusChart := by
    rw [Manifold.Orientation.neg_neg]
    exact ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩
  have h1 := (IsOrientedBall.comp_crossingMirror h0).comp_quarterTurn
  have e : torusChart ∘ swap = (torusChart ∘ crossingMirror) ∘ quarterTurn := by
    funext p
    simp only [Function.comp_apply]
    congr 1
    rw [quarterTurn_apply, crossingMirror_apply]
    ext k
    fin_cases k
    · show swap p 0 = -(!₂[-p 1, p 0, p 2] : EuclideanSpace ℝ (Fin 3)) 0
      rw [swap_apply_zero]
      exact (neg_neg (p 1)).symm
    · show swap p 1 = p 0
      rw [swap_apply_one]
    · show swap p 2 = p 2
      rw [swap_apply_two]
  rw [e]
  exact h1

/-- The image of the standard cube under the chart with its first two coordinates exchanged. -/
theorem image_comp_swap_standardBall :
    (torusChart ∘ swap) '' standardBall = torusChart '' {p | ∀ k, |p k| ≤ 3} := by
  rw [Set.image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, h2⟩ := forall_abs_le_iff.1 hq
    exact forall_abs_le_iff.2 ⟨by simpa using h1, by simpa using h0, by simpa using h2⟩
  · intro hp
    obtain ⟨h0, h1, h2⟩ := forall_abs_le_iff.1 hp
    exact ⟨swap p, forall_abs_le_iff.2 ⟨by simpa using h1, by simpa using h0, by simpa using h2⟩,
      swap_swap p⟩

/-- A picture in the chart is a picture in the chart with its first two coordinates exchanged:
the picture with its first two coordinates exchanged. -/
theorem inter_image_comp_swap {X T T' : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : ∀ p, swap p ∈ T ↔ p ∈ T')
    (h : X ∩ torusChart '' {p | ∀ k, |p k| ≤ 3} = torusChart '' (T' ∩ {p | ∀ k, |p k| ≤ 3})) :
    X ∩ (torusChart ∘ swap) '' standardBall = (torusChart ∘ swap) '' (T ∩ standardBall) := by
  rw [image_comp_swap_standardBall, h, Set.image_comp]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hb⟩
    obtain ⟨h0, h1, h2⟩ := forall_abs_le_iff.1 hb
    exact ⟨swap p, ⟨(hT p).2 hp,
      forall_abs_le_iff.2 ⟨by simpa using h1, by simpa using h0, by simpa using h2⟩⟩, swap_swap p⟩
  · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
    obtain ⟨h0, h1, h2⟩ := forall_abs_le_iff.1 hb
    refine ⟨(hT (swap q)).1 (by rwa [swap_swap]), ?_⟩
    exact forall_abs_le_iff.2 ⟨by simpa using h1, by simpa using h0, by simpa using h2⟩

/-- **Six links of a 5/2-skein relation in `ℝ³` with the opposite orientation.**  The torus
chart with its first two coordinates exchanged is an oriented coordinate ball of `ℝ³` with the
opposite orientation, in which the links `minusTwoLink`, `L₋`, `L₀`, `L∞`, `L₊`, `halfLink` are
the two positive half twists, the standard crossing, its two smoothings, the crossing with the
other strand on top and the quarter turn of the two positive half twists; outside it they
coincide. -/
theorem exists_sextuple_neg :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsOrientedBall (-Manifold.Orientation.euclidean 3) φ ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
      (minusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
      (plusLink : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b ∧
      IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip) ∧
    (minusTwoLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (({p |
          |p 1 - p 0 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1))} ∪
        {p | |p 1 - p 0 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))| ≤ 1 / 2 ∧
            p 2 = -(smoothAbs (p 0 + p 1) * Real.sin (twistAngle (p 0 + p 1)))}) ∩
          standardBall) ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (crossingTangle ∩ standardBall) ∧
    (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (zeroSmoothing ∩ standardBall) ∧
    (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (inftySmoothing ∩ standardBall) ∧
    (plusLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    (halfLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (({p |
          |p 0 + p 1 + smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0))} ∪
        {p | |p 0 + p 1 - smoothAbs (p 1 - p 0) * Real.cos (twistAngle (p 1 - p 0))| ≤ 1 / 2 ∧
            p 2 = -(smoothAbs (p 1 - p 0) * Real.sin (twistAngle (p 1 - p 0)))}) ∩
          standardBall) ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (minusTwoLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (plusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall ∧
    (minusLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (halfLink : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall := by
  have hI : ∀ t ∈ Set.Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := bandSet_twistBands_inter (-1)
  simp only [neg_one_mul, neg_neg] at h2
  have hh := bandSet_halfBands_inter 1
  simp only [one_mul] at hh
  have hm := bandSet_plusBands_diff_eq_minusBands
  refine ⟨torusChart ∘ swap, isOrientedBall_torusChart_comp_swap,
    ⟨2, minusBands, isBandFamily_minusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    ⟨2, plusBands, isBandFamily_plusBands, rfl, ⟨0, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, abs_one, ?_⟩⟩,
    inter_image_comp_swap (fun p => ?_) h2,
    inter_image_comp_swap (fun p => ?_) bandSet_minusBands_inter,
    inter_image_comp_swap (fun p => ?_) bandSet_zeroBands_inter,
    inter_image_comp_swap (fun p => ?_) bandSet_inftyBands_inter,
    inter_image_comp_swap (fun p => ?_) bandSet_plusBands_inter,
    inter_image_comp_swap (fun p => ?_) hh, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_zero_apply (hI t ht)]
    exact congrArg torusChart (swap_vec _ _ _).symm
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_one_apply (hI t ht)]
    exact congrArg torusChart (swap_vec _ _ _).symm
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    exact congrArg torusChart (swap_vec _ _ _).symm
  · intro t ht s _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    exact congrArg torusChart (swap_vec _ _ _).symm
  · -- the two half twists
    simp only [Set.mem_union, Set.mem_ofPred_eq, swap_apply_zero, swap_apply_one,
      swap_apply_two, add_comm (p 1) (p 0)]
    rw [show p 0 - p 1 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1)) =
        -(p 1 - p 0 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))) by ring,
      show p 0 - p 1 + smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1)) =
        -(p 1 - p 0 - smoothAbs (p 0 + p 1) * Real.cos (twistAngle (p 0 + p 1))) by ring,
      abs_neg, abs_neg]
    exact or_comm
  · -- the crossing
    simp only [Set.mem_union, Set.mem_ofPred_eq, crossingTangle, swap_apply_zero, swap_apply_one,
      swap_apply_two]
    exact or_comm
  · -- the `0`-smoothing
    simp only [zeroSmoothing, Set.mem_ofPred_eq, swap_apply_zero, swap_apply_one, swap_apply_two,
      add_comm (p 1) (p 0), abs_sub_comm (p 0) (p 1)]
    rfl
  · -- the `∞`-smoothing
    simp only [inftySmoothing, Set.mem_ofPred_eq, swap_apply_zero, swap_apply_one,
      swap_apply_two, add_comm (p 1) (p 0)]
    rw [← smoothAbs_neg (p 0 - p 1), neg_sub]
    rfl
  · -- the crossing with the other strand on top
    simp only [Set.mem_union, Set.mem_ofPred_eq, oppositeCrossingTangle, swap_apply_zero,
      swap_apply_one, swap_apply_two]
    exact or_comm
  · -- the quarter turn of the two half twists
    simp only [Set.mem_union, Set.mem_ofPred_eq, swap_apply_zero, swap_apply_one,
      swap_apply_two, add_comm (p 1) (p 0)]
    rw [← neg_sub (p 1) (p 0), smoothAbs_neg, cos_twistAngle_neg, sin_twistAngle_neg]
    simp only [mul_neg, neg_neg]
    exact or_comm
  · rw [image_comp_swap_standardBall]
    exact hm.symm.trans (bandSet_plusBands_diff_eq_twistBands (by simp))
  · rw [image_comp_swap_standardBall]
    exact hm.symm.trans bandSet_plusBands_diff_eq_zeroBands
  · rw [image_comp_swap_standardBall]
    exact hm.symm.trans bandSet_plusBands_diff_eq_inftyBands
  · rw [image_comp_swap_standardBall]
    exact hm.symm
  · rw [image_comp_swap_standardBall]
    exact hm.symm.trans (bandSet_plusBands_diff_eq_halfBands (by simp))

end Skein.HopfTriple
