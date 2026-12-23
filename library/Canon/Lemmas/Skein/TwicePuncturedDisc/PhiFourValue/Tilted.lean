/-
The link of a tilted circle around the left hole and a loop around the right hole.
-/
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Clasp

/-!
# A tilted circle around the left hole and a loop around the right hole

The curve `Φ₄`, pushed into the thickened twice-punctured disc, is a tilted circle: a knot over a
round circle at the height `2 sin θ` over the point of angle `θ`.  This file identifies the
threading of two polynomials along the shrunk loop around the right hole and a knot over this
circle at the height `d sin θ`, for `d = -2`, with the threading along the two loops of the
plumbing of two bands, and relates `d = 2` and `d = -2` by the reflection in the height.

## Main definitions and results

* `Skein.TwicePuncturedDisc.tiltedPair`: the shrunk loop and the tilted circle.
* `Skein.TwicePuncturedDisc.thread_loopPair`: the two loops of the plumbing.
* `Skein.TwicePuncturedDisc.mirror_thread_tiltedPair`: the reflection in the height.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The two bands -/

/-- The shrunk band of the loop around the right hole, and the vertically framed knot over the
circle of radius `39 / 16` about `(-3 / 2, 0)` at the height `d sin θ` over the point of angle
`θ`. -/
def tiltedPair (d : ℝ) : Fin 2 → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  ![fun p => phiFourShrink (sideBand p), verticalBand
    (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
    (fun t => d * sin (angle t)) (1 / 4)]

/-- The two bands are those of the shrunk loop and of the tilted circle, one after the other. -/
theorem tiltedPair_eq_append (d : ℝ) :
    tiltedPair d = Fin.append (fun _ : Fin 1 => fun p => phiFourShrink (sideBand p))
      (fun _ : Fin 1 => verticalBand
        (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
        (fun t => d * sin (angle t)) (1 / 4)) := by
  funext i
  fin_cases i <;> rfl

/-- The set swept out by the two bands. -/
theorem bandSet_tiltedPair (d : ℝ) :
    bandSet (tiltedPair d) = phiFourShrink '' bandSet (fun _ : Fin 1 => sideBand) ∪
      bandSet fun _ : Fin 1 => verticalBand
        (fun t => toDisc !₂[-3 / 2 + 39 / 16 * cos (angle t), 39 / 16 * sin (angle t)])
        (fun t => d * sin (angle t)) (1 / 4) := by
  rw [tiltedPair_eq_append, bandSet_append, bandSet_comp]

/-- For `|d| = 2` the two bands form a family of bands. -/
theorem isBandFamily_tiltedPair {d : ℝ} (hd : |d| = 2) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) (tiltedPair d) := by
  rw [tiltedPair_eq_append]
  refine (isBandFamily_sideBand.comp_of_preserves contMDiff_phiFourShrink
    injective_phiFourShrink preserves_phiFourShrink).append
      (isBandFamily_phiFourCircle (by unfold angle; fun_prop) fun t => by
        simp only [angle, mul_add, mul_one, sin_add_two_pi]) ?_
  rw [bandSet_comp]
  refine (disjoint_range_phiFourShrink_of_height fun t ht => ?_).mono_left (image_subset_range _ _)
  rw [abs_mul, hd] at ht
  linarith

/-- The heights of the shrunk loop around the right hole fill an interval. -/
theorem image_heightSquash :
    (fun s : ℝ => heightSquash (1, 1 / 4 * s)) '' {s | |s| ≤ 1} =
      (fun s : ℝ => heightSquash (1, 1 / 4 * 1) * s) '' {s | |s| ≤ 1} := by
  obtain ⟨hη, -, hneg⟩ := heightSquash_one_quarter
  have hmono : Monotone fun s : ℝ => heightSquash (1, 1 / 4 * s) := fun s s' hs => by
    simp only [heightSquash_one]
    exact div_le_div_of_nonneg_right (arctan_strictMono.monotone (by linarith)) two_pi_pos.le
  have hcont : Continuous fun s : ℝ => heightSquash (1, 1 / 4 * s) := by
    simp only [heightSquash_one]
    fun_prop
  ext z
  constructor
  · rintro ⟨s, hs : |s| ≤ 1, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    refine ⟨heightSquash (1, 1 / 4 * s) / heightSquash (1, 1 / 4 * 1), ?_,
      mul_div_cancel₀ _ hη.ne'⟩
    change |heightSquash (1, 1 / 4 * s) / heightSquash (1, 1 / 4 * 1)| ≤ 1
    rw [abs_div, abs_of_pos hη, div_le_one hη, abs_le, ← hneg]
    exact ⟨hmono h1, hmono h2⟩
  · rintro ⟨s, hs : |s| ≤ 1, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    obtain ⟨s', hs', e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn
      (show heightSquash (1, 1 / 4 * 1) * s ∈ Icc (heightSquash (1, 1 / 4 * -1))
          (heightSquash (1, 1 / 4 * 1)) by
        rw [hneg]
        constructor <;> nlinarith)
    exact ⟨s', abs_le.2 hs', e⟩

namespace Plumbing.IsLoopPolar

variable {R : Type*} [CommRing R] (A : Rˣ) {ρ φ φ' : Fin 2 → ℝ → ℝ}

/-- The two bands form a family of bands. -/
theorem isBandFamily_circlePair (h : IsLoopPolar ρ φ φ') {d : ℝ} (hd : |d| = 2) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) (circlePair φ d) := by
  obtain ⟨hη, hη', -⟩ := heightSquash_one_quarter
  have hy : ContDiff ℝ ∞ fun t => leftRadius (φ 1 t) * sin (φ 1 t) :=
    (contDiff_leftRadius.comp (h.contDiff_angle 1)).mul (contDiff_sin.comp (h.contDiff_angle 1))
  refine isBandFamily_polarPair (a := ![2, -2]) (φ := φ) (φ' := φ')
    (ρ := fun i t => ![fun _ => 7 / 4, leftRadius] i (φ i t))
    (h := ![fun _ => 0, fun t => 16 / 39 * d * (leftRadius (φ 1 t) * sin (φ 1 t))])
    (r := ![heightSquash (1, 1 / 4 * 1), 1 / 4]) (fun i => ?_) h.contDiff_angle (fun i => ?_)
    (fun i t => ?_) h.angle_add_one (fun i t => ?_) h.hasDerivAt_angle h.deriv_angle_pos
    (fun i t => ?_) (fun i t => ?_) (fun i => ?_) (fun t t' e1 e2 => ?_)
  · fin_cases i
    exacts [contDiff_const, contDiff_leftRadius.comp (h.contDiff_angle 1)]
  · fin_cases i
    exacts [contDiff_const, contDiff_const.mul hy]
  · fin_cases i
    · rfl
    · change leftRadius (φ 1 (t + 1)) = leftRadius (φ 1 t)
      rw [h.angle_add_one, leftRadius, leftRadius, cos_add_two_pi]
  · fin_cases i
    · rfl
    · change 16 / 39 * d * (leftRadius (φ 1 (t + 1)) * sin (φ 1 (t + 1))) =
        16 / 39 * d * (leftRadius (φ 1 t) * sin (φ 1 t))
      rw [h.angle_add_one, leftRadius, leftRadius, cos_add_two_pi, sin_add_two_pi]
  · fin_cases i
    exacts [(by norm_num : (0 : ℝ) < 7 / 4), zero_lt_one.trans (leftRadius_mem (φ 1 t)).1]
  · fin_cases i
    exacts [sideCircle_mem _, leftRadius_mem_interior _]
  · fin_cases i
    exacts [hη, by norm_num]
  · change heightSquash (1, 1 / 4 * 1) + 1 / 4 <
      |0 - 16 / 39 * d * (leftRadius (φ 1 t') * sin (φ 1 t'))|
    rw [zero_sub, abs_neg, abs_mul, abs_mul, hd, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 39)]
    linarith [one_lt_abs_of_circles e1 e2]

/-- The angles take all values up to full turns. -/
theorem exists_cos_eq_sin_eq (h : IsLoopPolar ρ φ φ') (i : Fin 2) (θ : ℝ) :
    ∃ t, cos (φ i t) = cos θ ∧ sin (φ i t) = sin θ := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ (φ i 0)
  have h1 := h.angle_add_one i 0
  rw [zero_add] at h1
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one
    (h.contDiff_angle i).continuous.continuousOn
    (show θ - k • (2 * π) ∈ Icc (φ i 0) (φ i 1) by
      rw [h1]
      exact Ico_subset_Icc_self hk)
  refine ⟨t, ?_, ?_⟩
  · rw [ht, zsmul_eq_mul, cos_sub_int_mul_two_pi]
  · rw [ht, zsmul_eq_mul, sin_sub_int_mul_two_pi]

/-- The two circles with their bands are the shrunk loop around the right hole and the tilted
circle. -/
theorem band_circlePair (h : IsLoopPolar ρ φ φ') (d : ℝ) (i : Fin 2) :
    Skein.band (circlePair φ d) i = Skein.band (tiltedPair d) i := by
  have hpi : 2 * π ≠ 0 := two_pi_pos.ne'
  -- the angles of the points of the second circle about its own centre
  have hcentre : ∀ θ, ∃ t, -3 / 2 + 39 / 16 * cos (2 * π * t) = -2 + leftRadius θ * cos θ ∧
      39 / 16 * sin (2 * π * t) = leftRadius θ * sin θ := fun θ => by
    obtain ⟨α, h1, h2⟩ := Knot.exists_cos_sin_of_sq_add_sq_eq_one
      (a := (leftRadius θ * cos θ - 1 / 2) / (39 / 16)) (b := leftRadius θ * sin θ / (39 / 16)) (by
        linear_combination
          (leftRadius_sq θ + leftRadius θ ^ 2 * sin_sq_add_cos_sq θ) / (39 / 16) ^ 2)
    refine ⟨α / (2 * π), ?_⟩
    rw [mul_div_cancel₀ _ hpi, h1, h2]
    constructor <;> ring
  have hcentre' : ∀ t, ∃ θ, -3 / 2 + 39 / 16 * cos (2 * π * t) = -2 + leftRadius θ * cos θ ∧
      39 / 16 * sin (2 * π * t) = leftRadius θ * sin θ := fun t => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √((1 / 2 + 39 / 16 * cos (2 * π * t)) ^ 2 +
      (39 / 16 * sin (2 * π * t)) ^ 2) := ⟨_, rfl⟩
    have hcs := sin_sq_add_cos_sq (2 * π * t)
    have hpos : 0 < (1 / 2 + 39 / 16 * cos (2 * π * t)) ^ 2 + (39 / 16 * sin (2 * π * t)) ^ 2 := by
      linarith [neg_one_le_cos (2 * π * t)]
    have hr0 : 0 < r := by
      rw [hr]
      exact Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = (1 / 2 + 39 / 16 * cos (2 * π * t)) ^ 2 +
        (39 / 16 * sin (2 * π * t)) ^ 2 := by
      rw [hr, Real.sq_sqrt hpos.le]
    obtain ⟨θ, h1, h2⟩ := Knot.exists_cos_sin_of_sq_add_sq_eq_one
      (a := (1 / 2 + 39 / 16 * cos (2 * π * t)) / r) (b := 39 / 16 * sin (2 * π * t) / r) (by
        rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_pos hr0 2).ne'])
    have e1 : r * cos θ = 1 / 2 + 39 / 16 * cos (2 * π * t) := by
      rw [h1, mul_div_cancel₀ _ hr0.ne']
    have e2 : r * sin θ = 39 / 16 * sin (2 * π * t) := by
      rw [h2, mul_div_cancel₀ _ hr0.ne']
    have e3 := eq_leftRadius (θ := θ) hr0 (by
      rw [e1, hr2]
      linear_combination (39 / 16) ^ 2 * hcs)
    refine ⟨θ, ?_, ?_⟩
    · rw [← e3, e1]
      ring
    · rw [← e3, e2]
  -- the points of the two families of bands
  have p0 : ∀ t s, ((circlePair φ d 0 (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 7 / 4 * cos (φ 0 t), 7 / 4 * sin (φ 0 t)] := fun t s => coe_toDisc (sideCircle_mem _)
  have p1 : ∀ t s, ((circlePair φ d 1 (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + leftRadius (φ 1 t) * cos (φ 1 t), leftRadius (φ 1 t) * sin (φ 1 t)] :=
    fun t s => coe_toDisc (leftRadius_mem_interior _)
  have hsame : ∀ t t' s s', cos (2 * π * t') = cos (φ 0 t) → sin (2 * π * t') = sin (φ 0 t) →
      heightSquash (1, 1 / 4 * s') = heightSquash (1, 1 / 4 * 1) * s →
      tiltedPair d 0 (t', s') = circlePair φ d 0 (t, s) := by
    intro t t' s s' h1 h2 h3
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [p0, ← h1, ← h2]
      exact coe_phiFourShrink_sideBand_fst t' s'
    · change (phiFourShrink (sideBand (t', s'))).2 = 0 + heightSquash (1, 1 / 4 * 1) * s
      rw [phiFourShrink_sideBand_snd, h3, zero_add]
  have hsame' : ∀ t t' s, -3 / 2 + 39 / 16 * cos (2 * π * t') =
        -2 + leftRadius (φ 1 t) * cos (φ 1 t) →
      39 / 16 * sin (2 * π * t') = leftRadius (φ 1 t) * sin (φ 1 t) →
      tiltedPair d 1 (t', s) = circlePair φ d 1 (t, s) := by
    intro t t' s h1 h2
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [p1, ← h1, ← h2]
      exact coe_verticalKnot_phiFourCircle_fst (fun t => d * sin (angle t)) t' s
    · change d * sin (2 * π * t') + 1 / 4 * s =
        16 / 39 * d * (leftRadius (φ 1 t) * sin (φ 1 t)) + 1 / 4 * s
      rw [← h2]
      ring
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    fin_cases i
    · obtain ⟨s', hs', e⟩ := image_heightSquash.ge ⟨s, abs_le.2 hs, rfl⟩
      exact ⟨(φ 0 t / (2 * π), s'), ⟨mem_univ _, abs_le.1 hs'⟩,
        hsame t _ s s' (by rw [mul_div_cancel₀ _ hpi]) (by rw [mul_div_cancel₀ _ hpi]) e⟩
    · obtain ⟨t', e1, e2⟩ := hcentre (φ 1 t)
      exact ⟨(t', s), ⟨mem_univ _, hs⟩, hsame' t t' s e1 e2⟩
  · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    fin_cases i
    · obtain ⟨t', e1, e2⟩ := h.exists_cos_eq_sin_eq 0 (2 * π * t)
      obtain ⟨s', hs', e⟩ := image_heightSquash.le ⟨s, abs_le.2 hs, rfl⟩
      exact ⟨(t', s'), ⟨mem_univ _, abs_le.1 hs'⟩, (hsame t' t s' s e1.symm e2.symm e.symm).symm⟩
    · obtain ⟨θ, e1, e2⟩ := hcentre' t
      obtain ⟨t', e3, e4⟩ := h.exists_cos_eq_sin_eq 1 θ
      have e5 : leftRadius (φ 1 t') = leftRadius θ := by rw [leftRadius, leftRadius, e3]
      refine ⟨(t', s), ⟨mem_univ _, hs⟩, (hsame' t' t s ?_ ?_).symm⟩
      · rw [e5, e3, e1]
      · rw [e5, e4, e2]

/-- Threading along the two circles is threading along the shrunk loop and the tilted circle. -/
theorem thread_circlePair (h : IsLoopPolar ρ φ φ') {d : ℝ} (hd : |d| = 2) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (circlePair φ d) =
      threadFamily (thickenedOrientation orientation) A P (tiltedPair d) := by
  rw [thread_eq_threadSum, thread_eq_threadSum]
  congr 1
  funext k
  exact SkeinModule.mk_eq_of_isotopic _ R A
    (FramedLink.isotopic_cable_of_band_eq (isBandFamily_tiltedPair hd)
      (h.isBandFamily_circlePair hd) (fun i => (h.band_circlePair d i).symm) k)

end Plumbing.IsLoopPolar

/-! ### Threading along the two bands -/

variable {R : Type*} [CommRing R] (A : Rˣ)

open Plumbing in
/-- **The two loops of the plumbing and the tilted circle.**  Threading two polynomials along the
two loops of the plumbing of two bands, with the first loop above the second one over the crossing
of the two curves in the torus, is threading them along the shrunk loop around the right hole and
the tilted circle with `d = -2`. -/
theorem thread_loopPair {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k) (hm : m 1 + r 1 < m 0 - r 0)
    (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (fun k =>
        verticalBand (fun t => toDisc (planeMap (![loopY, loopX] k t)))
          (fun t => planeHeight (![loopY, loopX] k t) +
            (level (m k + r k) + level (m k - r k)) / 2)
          ((level (m k + r k) - level (m k - r k)) / 2)) =
      threadFamily (thickenedOrientation orientation) A P (tiltedPair (-2)) := by
  obtain ⟨ρ, φ, φ', h⟩ := exists_isLoopPolar
  rw [h.thread_loopPair_eq A hr hm, h.thread_circlePair A (by norm_num)]

/-- **The reflection in the height** exchanges the tilted circles with `d` and `-d`. -/
theorem mirror_thread_tiltedPair {d : ℝ} (hd : |d| = 2) (P : Fin 2 → R[X]) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A P (tiltedPair d)) =
      threadFamily (thickenedOrientation orientation) A⁻¹ P (tiltedPair (-d)) := by
  refine SkeinAlgebra.mirror_thread_of_reflect A P (isBandFamily_tiltedPair hd)
    (isBandFamily_tiltedPair (by rw [abs_neg, hd])) (τ := id) Function.surjective_id fun i s t => ?_
  fin_cases i
  · refine Prod.ext (Subtype.ext ?_) ?_
    · exact (coe_phiFourShrink_sideBand_fst s t).trans (coe_phiFourShrink_sideBand_fst s (-t)).symm
    · change -(phiFourShrink (sideBand (s, t))).2 = (phiFourShrink (sideBand (s, -t))).2
      rw [phiFourShrink_sideBand_snd, phiFourShrink_sideBand_snd, heightSquash_one,
        heightSquash_one, mul_neg, arctan_neg, neg_div]
  · refine Prod.ext rfl ?_
    change -(d * sin (angle s) + 1 / 4 * t) = -d * sin (angle s) + 1 / 4 * -t
    ring

end Skein.TwicePuncturedDisc
