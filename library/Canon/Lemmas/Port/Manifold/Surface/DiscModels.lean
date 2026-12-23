import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Port.Topology.CircleArcs

/-!
# Halves and bands of the closed disc

Embeddings of the closed disc onto its halves and onto a horizontal band, fixing the arcs of the
circle in them, and parametrisations of the two caps beside the band.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real ComplexConjugate

namespace Port

/-- Half the height of the standard band. -/
def bandHalfWidth : ℝ := √2 / 2

/-- The square of the half width of the band is one half. -/
lemma bandHalfWidth_sq : bandHalfWidth ^ 2 = 1 / 2 := by
  rw [bandHalfWidth, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The half width of the band is positive. -/
lemma bandHalfWidth_pos : 0 < bandHalfWidth := by unfold bandHalfWidth; positivity

/-- The half width of the band is less than one. -/
lemma bandHalfWidth_lt_one : bandHalfWidth < 1 := by nlinarith [bandHalfWidth_sq, bandHalfWidth_pos]

/-- The closed disc in coordinates. -/
lemma norm_le_one_iff {z : ℂ} : ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg z), ← normSq_eq_norm_sq, normSq_apply, sq, sq]

/-- The unit circle in coordinates. -/
lemma norm_eq_one_iff_sq {z : ℂ} : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, ← normSq_eq_norm_sq, normSq_apply,
    sq, sq]

/-- The real part of the point of an angle is its cosine. -/
lemma anglePoint_re (t : ℝ) : (anglePoint t).re = Real.cos t := by
  rw [anglePoint, exp_ofReal_mul_I_re]

/-- The imaginary part of the point of an angle is its sine. -/
lemma anglePoint_im (t : ℝ) : (anglePoint t).im = Real.sin t := by
  rw [anglePoint, exp_ofReal_mul_I_im]

/-- The lower arc is the part of the circle of non-positive imaginary part. -/
lemma mem_lowerArc_iff {z : ℂ} : z ∈ lowerArc ↔ ‖z‖ = 1 ∧ z.im ≤ 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨norm_anglePoint t, ?_⟩
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := t - 2 * π) (by linarith [ht.2])
      (by linarith [ht.1])
    rwa [anglePoint_im, ← Real.sin_sub_two_pi]
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq 0 h1
    rw [anglePoint_im] at h2
    rcases lt_or_ge t π with h | h
    · rcases eq_or_lt_of_le ht.1 with h0 | h0
      · refine ⟨2 * π, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
        rw [← h0]
        simpa using anglePoint_add_two_pi 0
      · linarith [Real.sin_pos_of_pos_of_lt_pi h0 h]
    · exact ⟨t, ⟨h, by linarith [ht.2]⟩, rfl⟩

/-- Angles up to an eighth turn have sine within the half width and non-negative cosine. -/
lemma im_mem_of_abs_le {t : ℝ} (ht : t ∈ Icc (-(π / 4)) (π / 4)) :
    |Real.sin t| ≤ bandHalfWidth ∧ 0 ≤ Real.cos t := by
  have hπ := Real.pi_pos
  have h4 : Real.sin (π / 4) = bandHalfWidth := Real.sin_pi_div_four
  refine ⟨abs_le.2 ⟨?_, ?_⟩, Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · rw [← h4, ← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2]) ht.1
  · rw [← h4]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith) ht.2

/-- The right arc is the right part of the circle inside the band. -/
lemma mem_rightArc_iff {z : ℂ} : z ∈ rightArc ↔ ‖z‖ = 1 ∧ |z.im| ≤ bandHalfWidth ∧ 0 ≤ z.re := by
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := im_mem_of_abs_le (t := t - 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.sin_sub_two_pi, Real.cos_sub_two_pi] at h
    exact ⟨norm_anglePoint t, by rw [anglePoint_im]; exact h.1, by rw [anglePoint_re]; exact h.2⟩
  · rintro ⟨h1, h2, h3⟩
    have hb := bandHalfWidth_lt_one
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    set θ := Real.arcsin z.im
    have hsin : Real.sin θ = z.im := Real.sin_arcsin (by linarith) (by linarith)
    have hcos : Real.cos θ = z.re := by
      rw [Real.cos_arcsin, ← Real.sqrt_sq h3]
      congr 1
      linarith [norm_eq_one_iff_sq.1 h1]
    have h4 : Real.arcsin bandHalfWidth = π / 4 := by
      rw [show bandHalfWidth = Real.sin (π / 4) from Real.sin_pi_div_four.symm,
        Real.arcsin_sin (by linarith) (by linarith)]
    have hlo : -(π / 4) ≤ θ := by
      rw [← h4, ← Real.arcsin_neg]; exact Real.monotone_arcsin h2a
    have hhi : θ ≤ π / 4 := by rw [← h4]; exact Real.monotone_arcsin h2b
    refine ⟨θ + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    rw [anglePoint_add_two_pi]
    exact Complex.ext (by rw [anglePoint_re, hcos]) (by rw [anglePoint_im, hsin])

/-- The left arc is the left part of the circle inside the band. -/
lemma mem_leftArc_iff {z : ℂ} : z ∈ leftArc ↔ ‖z‖ = 1 ∧ |z.im| ≤ bandHalfWidth ∧ z.re ≤ 0 := by
  have hneg : z ∈ leftArc ↔ -z ∈ rightArc := by
    have hshift : ∀ t : ℝ, anglePoint (t + π) = -anglePoint t := fun t ↦ by
      simp [anglePoint, add_mul, exp_add]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t + π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hshift t⟩
    · rintro ⟨t, ht, hz⟩
      refine ⟨t - π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have := hshift (t - π)
      rw [sub_add_cancel, hz, neg_inj] at this
      exact this.symm
  rw [hneg, mem_rightArc_iff, norm_neg, neg_im, abs_neg, neg_re, neg_nonneg]

/-- The disc squashed onto its lower half along vertical lines, the lower semicircle fixed. -/
def squashDown (z : ℂ) : ℂ := ⟨z.re, (z.im - √(1 - z.re ^ 2)) / 2⟩

/-- Squashing down maps the disc into the lower half disc and fixes the lower arc. -/
lemma squashDown_props {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squashDown z‖ ≤ 1 ∧ (squashDown z).im ≤ 0 ∧ (‖squashDown z‖ = 1 → ‖z‖ = 1 ∧ z.im ≤ 0) ∧
      (‖z‖ = 1 → z.im ≤ 0 → squashDown z = z) ∧ (‖z‖ < 1 → (squashDown z).im < 0) := by
  rw [norm_le_one_iff] at hz
  set w := √(1 - z.re ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hww : w ^ 2 = 1 - z.re ^ 2 := Real.sq_sqrt (by nlinarith)
  have him : |z.im| ≤ w := abs_le_of_sq_le_sq (by nlinarith) hw0
  obtain ⟨hlo, hhi⟩ := abs_le.1 him
  refine ⟨norm_le_one_iff.2 ?_, by simp only [squashDown, ← hw]; linarith, fun h ↦ ?_,
    fun h hle ↦ ?_, fun h ↦ ?_⟩
  · simp only [squashDown, ← hw]
    nlinarith
  · rw [norm_eq_one_iff_sq] at h ⊢
    simp only [squashDown, ← hw] at h
    have heq : z.im = -w := by nlinarith
    exact ⟨by rw [heq, neg_sq, hww]; ring, by linarith⟩
  · rw [norm_eq_one_iff_sq] at h
    have heq : w = -z.im := by nlinarith
    refine Complex.ext rfl ?_
    simp only [squashDown, ← hw]
    linarith
  · have h' : z.re ^ 2 + z.im ^ 2 < 1 :=
      lt_of_le_of_ne hz fun h1 ↦ h.ne (norm_eq_one_iff_sq.2 h1)
    simp only [squashDown, ← hw]
    nlinarith

/-- Squashing down is a disc map. -/
lemma isDiscMap_squashDown : IsDiscMap squashDown where
  continuousOn := by
    refine Continuous.continuousOn ?_
    have : squashDown = fun z : ℂ ↦ (z.re : ℂ) + ((z.im - √(1 - z.re ^ 2)) / 2 : ℝ) * I := by
      funext z
      apply Complex.ext <;> simp [squashDown]
    rw [this]
    fun_prop
  injOn z _ w _ h := by
    have h1 : z.re = w.re := by simpa [squashDown] using congrArg Complex.re h
    have h2 : (z.im - √(1 - z.re ^ 2)) / 2 = (w.im - √(1 - w.re ^ 2)) / 2 := by
      simpa [squashDown] using congrArg Complex.im h
    rw [h1] at h2
    exact Complex.ext h1 (by linarith)

/-- Squashing down covers the lower half disc. -/
lemma exists_squashDown_eq {y : ℂ} (hy : ‖y‖ ≤ 1) (him : y.im ≤ 0) :
    ∃ z, ‖z‖ ≤ 1 ∧ squashDown z = y ∧ (‖y‖ < 1 → y.im < 0 → ‖z‖ < 1) := by
  rw [norm_le_one_iff] at hy
  set w := √(1 - y.re ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hww : w ^ 2 = 1 - y.re ^ 2 := Real.sq_sqrt (by nlinarith)
  have hlo : -y.im ≤ w :=
    (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith : (-y.im) ^ 2 ≤ w ^ 2) hw0)).2
  refine ⟨⟨y.re, 2 * y.im + w⟩, norm_le_one_iff.2 ?_, ?_, fun h hlt ↦ ?_⟩
  · simp only
    nlinarith [mul_nonneg (neg_nonneg.2 him) (sub_nonneg.2 hlo)]
  · apply Complex.ext <;> simp [squashDown, ← hw]
  · refine lt_of_le_of_ne (norm_le_one_iff.2 (by simp only; nlinarith)) fun h1 ↦ h.ne ?_
    rw [norm_eq_one_iff_sq] at h1 ⊢
    simp only at h1
    nlinarith

/-- The disc squashed onto its upper half, the upper semicircle fixed. -/
def squashUp (z : ℂ) : ℂ := conj (squashDown (conj z))

/-- Squashing up maps the disc into the upper half disc and fixes the upper arc. -/
lemma squashUp_props {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squashUp z‖ ≤ 1 ∧ 0 ≤ (squashUp z).im ∧ (‖squashUp z‖ = 1 → ‖z‖ = 1 ∧ 0 ≤ z.im) ∧
      (‖z‖ = 1 → 0 ≤ z.im → squashUp z = z) ∧ (‖z‖ < 1 → 0 < (squashUp z).im) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := squashDown_props (z := conj z) (by simpa using hz)
  simp only [norm_conj, conj_im, neg_nonpos] at h3 h4 h5
  refine ⟨by simpa [squashUp] using h1, by simpa [squashUp] using h2,
    fun h ↦ h3 (by simpa [squashUp] using h), fun h hi ↦ ?_, fun h ↦ by
      simpa [squashUp] using h5 h⟩
  rw [squashUp, h4 h hi, conj_conj]

/-- Squashing up is a disc map. -/
lemma isDiscMap_squashUp : IsDiscMap squashUp where
  continuousOn := continuous_conj.comp_continuousOn
    (isDiscMap_squashDown.continuousOn.comp continuous_conj.continuousOn fun z hz ↦ by
      simpa using hz)
  injOn z hz w hw h := star_injective
    (isDiscMap_squashDown.injOn (by simpa using hz) (by simpa using hw) (star_injective h))

/-- Squashing up covers the upper half disc. -/
lemma exists_squashUp_eq {y : ℂ} (hy : ‖y‖ ≤ 1) (him : 0 ≤ y.im) :
    ∃ z, ‖z‖ ≤ 1 ∧ squashUp z = y ∧ (‖y‖ < 1 → 0 < y.im → ‖z‖ < 1) := by
  obtain ⟨z, hz, hzy, hlt⟩ := exists_squashDown_eq (y := conj y) (by simpa using hy)
    (by simpa using him)
  refine ⟨conj z, by simpa using hz, by simp [squashUp, hzy], fun h h0 ↦ ?_⟩
  simpa using hlt (by simpa using h) (by simpa using h0)

/-- The disc squashed onto its left half, the left semicircle fixed. -/
def squashLeft (z : ℂ) : ℂ := -I * squashDown (I * z)

/-- Squashing left maps the disc into the left half disc and fixes the left arc. -/
lemma squashLeft_props {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squashLeft z‖ ≤ 1 ∧ (squashLeft z).re ≤ 0 ∧ (‖squashLeft z‖ = 1 → ‖z‖ = 1 ∧ z.re ≤ 0) ∧
      (‖z‖ = 1 → z.re ≤ 0 → squashLeft z = z) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := squashDown_props (z := I * z) (by simpa using hz)
  simp only [norm_mul, norm_I, one_mul, mul_im, I_re, zero_mul, I_im, zero_add] at h3 h4
  refine ⟨by simpa [squashLeft] using h1, by simpa [squashLeft] using h2,
    fun h ↦ h3 (by simpa [squashLeft] using h), fun h hi ↦ ?_⟩
  rw [squashLeft, h4 h hi, ← mul_assoc]
  simp

/-- Squashing left is a disc map. -/
lemma isDiscMap_squashLeft : IsDiscMap squashLeft where
  continuousOn := continuousOn_const.mul (isDiscMap_squashDown.continuousOn.comp
    (by fun_prop) fun z hz ↦ by simpa using hz)
  injOn z hz w hw h := mul_left_cancel₀ I_ne_zero (isDiscMap_squashDown.injOn
    (by simpa using hz) (by simpa using hw) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) h))

/-- The disc squashed onto its right half, the right semicircle fixed. -/
def squashRight (z : ℂ) : ℂ := -squashLeft (-z)

/-- Squashing right maps the disc into the right half disc and fixes the right arc. -/
lemma squashRight_props {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squashRight z‖ ≤ 1 ∧ 0 ≤ (squashRight z).re ∧
      (‖squashRight z‖ = 1 → ‖z‖ = 1 ∧ 0 ≤ z.re) ∧ (‖z‖ = 1 → 0 ≤ z.re → squashRight z = z) := by
  obtain ⟨h1, h2, h3, h4⟩ := squashLeft_props (z := -z) (by simpa using hz)
  simp only [norm_neg, neg_re, neg_nonpos] at h3 h4
  refine ⟨by simpa [squashRight] using h1, by simpa [squashRight] using h2,
    fun h ↦ h3 (by simpa [squashRight] using h), fun h hi ↦ ?_⟩
  rw [squashRight, h4 h hi, neg_neg]

/-- Squashing right is a disc map. -/
lemma isDiscMap_squashRight : IsDiscMap squashRight where
  continuousOn := (isDiscMap_squashLeft.continuousOn.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa using hz).neg
  injOn z hz w hw h := neg_injective (isDiscMap_squashLeft.injOn (by simpa using hz)
    (by simpa using hw) (neg_injective h))

/-- The disc squashed vertically onto the standard band, the arcs in the band fixed. -/
def squashBand (z : ℂ) : ℂ :=
  ⟨z.re, z.im * (bandHalfWidth / max √(1 - z.re ^ 2) bandHalfWidth)⟩

/-- Squashing to the band maps the disc into the band and fixes the arcs inside it. -/
lemma squashBand_props {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squashBand z‖ ≤ 1 ∧ |(squashBand z).im| ≤ bandHalfWidth ∧
      (‖squashBand z‖ = 1 → ‖z‖ = 1 ∧ |z.im| ≤ bandHalfWidth) ∧
      (‖z‖ = 1 → |z.im| ≤ bandHalfWidth → squashBand z = z) := by
  rw [norm_le_one_iff] at hz
  have hc := bandHalfWidth_pos
  set w := √(1 - z.re ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hww : w ^ 2 = 1 - z.re ^ 2 := Real.sq_sqrt (by nlinarith)
  have him : |z.im| ≤ w := abs_le_of_sq_le_sq (by nlinarith) hw0
  rcases le_or_gt w bandHalfWidth with h | h
  · have he : squashBand z = z := by
      apply Complex.ext <;> simp [squashBand, ← hw, max_eq_right h, hc.ne']
    rw [he]
    exact ⟨norm_le_one_iff.2 hz, him.trans h, fun h1 ↦ ⟨h1, him.trans h⟩, fun _ _ ↦ rfl⟩
  · have hw' : 0 < w := hc.trans h
    set y := z.im * (bandHalfWidth / w) with hy
    have he : squashBand z = ⟨z.re, y⟩ := by simp [squashBand, ← hw, max_eq_left h.le, hy]
    have hyb : |y| ≤ bandHalfWidth := by
      rw [hy, abs_mul, abs_of_pos (div_pos hc hw'), mul_div_assoc', div_le_iff₀ hw']
      nlinarith
    have hlt : z.re ^ 2 + y ^ 2 < 1 := by nlinarith [abs_nonneg y, sq_abs y]
    rw [he]
    refine ⟨norm_le_one_iff.2 hlt.le, hyb,
      fun h1 ↦ absurd (norm_eq_one_iff_sq.1 h1) hlt.ne, fun h1 h2 ↦ ?_⟩
    exfalso
    rw [norm_eq_one_iff_sq] at h1
    nlinarith [abs_nonneg z.im, sq_abs z.im]

/-- Squashing to the band is a disc map. -/
lemma isDiscMap_squashBand : IsDiscMap squashBand where
  continuousOn := by
    refine Continuous.continuousOn ?_
    have : squashBand = fun z : ℂ ↦ (z.re : ℂ) +
        (z.im * (bandHalfWidth / max √(1 - z.re ^ 2) bandHalfWidth) : ℝ) * I := by
      funext z
      apply Complex.ext <;> simp [squashBand]
    rw [this]
    have hne : ∀ z : ℂ, max √(1 - z.re ^ 2) bandHalfWidth ≠ 0 := fun z ↦
      (lt_max_of_lt_right bandHalfWidth_pos).ne'
    fun_prop (disch := exact hne)
  injOn z _ w _ h := by
    have h1 : z.re = w.re := by simpa [squashBand] using congrArg Complex.re h
    have h2 : z.im * (bandHalfWidth / max √(1 - z.re ^ 2) bandHalfWidth)
        = w.im * (bandHalfWidth / max √(1 - w.re ^ 2) bandHalfWidth) := by
      simpa [squashBand] using congrArg Complex.im h
    rw [h1] at h2
    exact Complex.ext h1 (mul_right_cancel₀
      (div_pos bandHalfWidth_pos (lt_max_of_lt_right bandHalfWidth_pos)).ne' h2)

/-- Squashing to the band covers the band in the disc. -/
lemma exists_squashBand_eq {y : ℂ} (hy : ‖y‖ ≤ 1) (him : |y.im| ≤ bandHalfWidth) :
    ∃ z, ‖z‖ ≤ 1 ∧ squashBand z = y := by
  rw [norm_le_one_iff] at hy
  have hc := bandHalfWidth_pos
  set w := √(1 - y.re ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hww : w ^ 2 = 1 - y.re ^ 2 := Real.sq_sqrt (by nlinarith)
  set k := bandHalfWidth / max w bandHalfWidth with hk
  have hk0 : 0 < k := div_pos hc (lt_max_of_lt_right hc)
  refine ⟨⟨y.re, y.im / k⟩, norm_le_one_iff.2 ?_, ?_⟩
  · simp only
    rcases le_or_gt w bandHalfWidth with h | h
    · rw [hk, max_eq_right h, div_self hc.ne', div_one]
      exact hy
    · have hw' : 0 < w := hc.trans h
      have : |y.im / k| ≤ w := by
        rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0, hk, max_eq_left h.le,
          mul_div_cancel₀ _ hw'.ne']
        exact him
      nlinarith [sq_abs (y.im / k), abs_nonneg (y.im / k)]
  · apply Complex.ext <;> simp [squashBand, ← hw, ← hk, div_mul_cancel₀ _ hk0.ne']

/-- A convex body is an embedded disc whose open disc is its interior. -/
lemma exists_discMap_of_convex {C : Set ℂ} (hc : Convex ℝ C) (hC : IsCompact C)
    (hne : (interior C).Nonempty) :
    ∃ c : ℂ → ℂ, IsDiscMap c ∧ c '' closedBall 0 1 = C ∧ c '' ball 0 1 = interior C := by
  obtain ⟨φ, hφi, hφc, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hC.isBounded
  rw [hC.isClosed.closure_eq] at hφc
  refine ⟨φ.symm, ⟨φ.symm.continuous.continuousOn, φ.symm.injective.injOn⟩, ?_, ?_⟩
  · rw [← hφc, ← image_comp]; simp
  · rw [← hφi, ← image_comp]; simp

/-- The cap of the disc above the band. -/
lemma exists_capTop :
    ∃ c : ℂ → ℂ, IsDiscMap c ∧ c '' closedBall 0 1 = closedBall 0 1 ∩ {z | bandHalfWidth ≤ z.im} ∧
      c '' ball 0 1 = ball 0 1 ∩ {z | bandHalfWidth < z.im} := by
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1 ∩ {z | bandHalfWidth ≤ z.im}) :=
    (convex_closedBall _ _).inter (convex_halfSpace_im_ge _)
  have hint : interior (closedBall (0 : ℂ) 1 ∩ {z | bandHalfWidth ≤ z.im}) =
      ball 0 1 ∩ {z | bandHalfWidth < z.im} := by
    rw [interior_inter, interior_closedBall _ one_ne_zero, interior_setOfPred_le_im]
  have hne : (interior (closedBall (0 : ℂ) 1 ∩ {z | bandHalfWidth ≤ z.im})).Nonempty := by
    rw [hint]
    refine ⟨⟨0, (bandHalfWidth + 1) / 2⟩, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 := bandHalfWidth_lt_one
      have h2 := bandHalfWidth_pos
      refine lt_of_le_of_ne (norm_le_one_iff.2 (by simp only; nlinarith)) fun h ↦ ?_
      rw [norm_eq_one_iff_sq] at h
      simp only at h
      nlinarith
    · change bandHalfWidth < (bandHalfWidth + 1) / 2
      linarith [bandHalfWidth_lt_one]
  obtain ⟨c, hc, hcc, hci⟩ := exists_discMap_of_convex hconv
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)) hne
  exact ⟨c, hc, hcc, hci.trans hint⟩

end Port

end
