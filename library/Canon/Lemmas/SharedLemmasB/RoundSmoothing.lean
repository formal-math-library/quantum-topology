/-
Round and angular smoothings of a crossing in the closed disc.
-/
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Skein.Bracelet.Basic

/-!
# Round and angular smoothings of a crossing

In the closed unit disc the two diameters on the axes are smoothed by two circular arcs between
their ends, `CurveDiagram.smoothingPicture`, or by two sides of a smaller square together with the
outer parts of the diameters, `MarkedSurface.smoothing`. A homeomorphism of the disc that fixes the
unit circle carries the one picture to the other.

## Main statements

* `SharedLemmasB.RoundSmoothing.exists_homeomorph_smoothing`: this homeomorphism.

The circular arcs are geodesics of the conformal model of the hyperbolic plane. The change to the
projective model makes them chords; a shear along the other direction moves the chords onto the
broken lines.
-/

open Set Metric Topology MarkedSurface CurveDiagram

namespace SharedLemmasB.RoundSmoothing

/-- Half the length of the chord of the disc over the point `a`, in coordinates turned by an eighth
of a full turn. -/
noncomputable def chordHeight (a : ℝ) : ℝ := √(2 - a ^ 2)

/-- The slope of the shear outside the chord. -/
noncomputable def shearSlope (a : ℝ) : ℝ :=
  (chordHeight a + 1) / ((1 + |a|) * max (2 - 2 * |a|) 1)

/-- The distance by which the shear moves the chord. -/
noncomputable def shearDrop (a : ℝ) : ℝ := max 0 (min (1 / 2) (1 - |a|))

/-- The shear of the disc along one coordinate. -/
noncomputable def chordShear (a b : ℝ) : ℝ :=
  max (min ((1 - shearDrop a) * b) (b + shearSlope a * (chordHeight a + b)))
    (b - shearSlope a * (chordHeight a - b))

/-- The slope of the shear is positive. -/
theorem shearSlope_pos (a : ℝ) : 0 < shearSlope a := by
  unfold shearSlope chordHeight
  positivity

/-- The shear moves the chord by at most one half. -/
theorem shearDrop_mem (a : ℝ) : shearDrop a ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The shear is increasing on each chord. -/
theorem strictMono_chordShear (a : ℝ) : StrictMono (chordShear a) := fun b b' h => by
  have h1 := shearSlope_pos a
  have h2 := (shearDrop_mem a).2
  exact max_lt_max (min_lt_min (by nlinarith) (by nlinarith)) (by nlinarith)

/-- The shear fixes the upper end of each chord. -/
theorem chordShear_chordHeight (a : ℝ) : chordShear a (chordHeight a) = chordHeight a := by
  have h0 : 0 ≤ chordHeight a := Real.sqrt_nonneg _
  have h1 := (shearDrop_mem a).1
  unfold chordShear
  rw [sub_self, mul_zero, sub_zero]
  exact max_eq_right ((min_le_left _ _).trans (by nlinarith))

/-- The shear fixes the lower end of each chord. -/
theorem chordShear_neg_chordHeight (a : ℝ) : chordShear a (-chordHeight a) = -chordHeight a := by
  have h0 : 0 ≤ chordHeight a := Real.sqrt_nonneg _
  have h1 := (shearDrop_mem a).1
  have h2 := shearSlope_pos a
  unfold chordShear
  rw [add_neg_cancel, mul_zero, add_zero, min_eq_right (by nlinarith)]
  exact max_eq_left (by nlinarith [mul_nonneg h2.le h0])

/-- The shear is continuous. -/
theorem continuous_chordShear : Continuous fun p : ℝ × ℝ => chordShear p.1 p.2 := by
  unfold chordShear shearDrop shearSlope chordHeight
  have h : ∀ p : ℝ × ℝ, (1 + |p.1|) * max (2 - 2 * |p.1|) 1 ≠ 0 := fun p => by positivity
  fun_prop (disch := assumption)

/-- Outside the chord the shear has room for the distance by which it moves the chord. -/
theorem shearSlope_mul {a : ℝ} (ha : |a| ≤ 1) :
    shearSlope a * (chordHeight a - 1) = shearDrop a ∧ 1 - shearDrop a = max (1 / 2) |a| := by
  have h0 := abs_nonneg a
  have h1 : chordHeight a ^ 2 = 2 - |a| ^ 2 := by
    rw [chordHeight, Real.sq_sqrt (by nlinarith [sq_abs a]), sq_abs]
  have h2 : shearSlope a * (chordHeight a - 1) = (1 - |a|) / max (2 - 2 * |a|) 1 := by
    rw [shearSlope, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination max (2 - 2 * |a|) 1 * h1
  rw [h2, shearDrop]
  rcases le_total |a| (1 / 2) with h | h
  · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by norm_num),
      max_eq_left h]
    refine ⟨?_, by norm_num⟩
    rw [div_eq_div_iff (by linarith) two_ne_zero]
    ring
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right h]
    exact ⟨by ring, by ring⟩

/-- The shear keeps the points of the disc in the disc. -/
theorem abs_chordShear_le {a b : ℝ} (hab : |b| ≤ chordHeight a) :
    |chordShear a b| ≤ chordHeight a := by
  have h := (strictMono_chordShear a).monotone
  exact abs_le.2 ⟨(chordShear_neg_chordHeight a).ge.trans (h (abs_le.1 hab).1),
    (h (abs_le.1 hab).2).trans (chordShear_chordHeight a).le⟩

/-- The shear carries the two chords to the two broken lines. -/
theorem abs_chordShear_eq_iff {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 2) :
    |chordShear a b| = max (1 / 2) |a| ↔ |b| = 1 := by
  rcases le_or_gt |a| 1 with ha | ha
  · obtain ⟨h1, h2⟩ := shearSlope_mul ha
    have h3 : 0 ≤ shearSlope a * (chordHeight a + 1) :=
      mul_nonneg (shearSlope_pos a).le (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
    have h4 := shearDrop_mem a
    have hp : chordShear a 1 = max (1 / 2) |a| := by
      rw [← h2, chordShear, h1, min_eq_left (by linarith [h4.1]), mul_one, max_self]
    have hm : chordShear a (-1) = -max (1 / 2) |a| := by
      rw [← h2, chordShear, ← sub_eq_add_neg, h1, min_eq_left (by linarith), mul_neg_one,
        sub_neg_eq_add]
      exact max_eq_left (by linarith [h4.1])
    have hinj := (strictMono_chordShear a).injective
    rw [abs_eq (by positivity), abs_eq zero_le_one, ← hm, ← hp, hinj.eq_iff, hinj.eq_iff]
  · have h1 : 1 < a ^ 2 := by rw [← sq_abs]; nlinarith
    have h2 : |b| ≤ chordHeight a := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    have h3 : chordHeight a < 1 := by
      rw [chordHeight, Real.sqrt_lt' one_pos]
      linarith
    exact iff_of_false (fun h => by
      linarith [abs_chordShear_le h2, le_max_right (1 / 2) |a|]) (by linarith)

/-- The shear as a map of the plane. -/
noncomputable def shearPoint (z : ℂ) : ℂ :=
  z + (((chordShear (z.re - z.im) (z.re + z.im) - (z.re + z.im)) / 2 : ℝ) : ℂ) * (1 + Complex.I)

/-- The shear keeps the first turned coordinate. -/
theorem re_sub_im_shearPoint (z : ℂ) : (shearPoint z).re - (shearPoint z).im = z.re - z.im := by
  simp [shearPoint]

/-- The second turned coordinate after the shear. -/
theorem re_add_im_shearPoint (z : ℂ) :
    (shearPoint z).re + (shearPoint z).im = chordShear (z.re - z.im) (z.re + z.im) := by
  simp [shearPoint]
  ring

/-- The disc in the turned coordinates. -/
theorem norm_le_one_iff (z : ℂ) : ‖z‖ ≤ 1 ↔
    (z.re - z.im) ^ 2 ≤ 2 ∧ |z.re + z.im| ≤ chordHeight (z.re - z.im) := by
  have h : ‖z‖ ≤ 1 ↔ z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]
  rw [h]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (z.re + z.im)],
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)⟩
  · rintro ⟨h1, h2⟩
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, chordHeight, Real.sq_sqrt (by linarith)] at h3
    nlinarith

/-- A point of the plane is determined by its turned coordinates. -/
theorem eq_of_turned {z w : ℂ} (h1 : z.re - z.im = w.re - w.im) (h2 : z.re + z.im = w.re + w.im) :
    z = w :=
  Complex.ext (by linarith) (by linarith)

/-- **The shear as a homeomorphism of the disc**, which fixes the circle. -/
theorem exists_homeomorph_shear : ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) ∧ ∀ z, (k z : ℂ) = shearPoint z := by
  have hmem : ∀ z : closedBall (0 : ℂ) 1, shearPoint z ∈ closedBall (0 : ℂ) 1 := fun z => by
    have hz := (norm_le_one_iff z).1 (mem_closedBall_zero_iff.1 z.2)
    rw [mem_closedBall_zero_iff, norm_le_one_iff, re_sub_im_shearPoint, re_add_im_shearPoint]
    exact ⟨hz.1, abs_chordShear_le hz.2⟩
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => (⟨shearPoint z, hmem z⟩ :
      closedBall (0 : ℂ) 1) := by
    have h : Continuous fun z : ℂ => chordShear (z.re - z.im) (z.re + z.im) :=
      continuous_chordShear.comp (by fun_prop : Continuous fun z : ℂ => (z.re - z.im, z.re + z.im))
    have h' : Continuous shearPoint := by
      unfold shearPoint
      fun_prop
    exact (h'.comp continuous_subtype_val).subtype_mk _
  have hb : Function.Bijective fun z : closedBall (0 : ℂ) 1 => (⟨shearPoint z, hmem z⟩ :
      closedBall (0 : ℂ) 1) := by
    refine ⟨fun z w hzw => Subtype.ext ?_, fun w => ?_⟩
    · have h : shearPoint z = shearPoint w := congrArg Subtype.val hzw
      have h1 : (z : ℂ).re - (z : ℂ).im = (w : ℂ).re - (w : ℂ).im := by
        rw [← re_sub_im_shearPoint, h, re_sub_im_shearPoint]
      refine eq_of_turned h1 ((strictMono_chordShear ((z : ℂ).re - (z : ℂ).im)).injective ?_)
      rw [← re_add_im_shearPoint, h, re_add_im_shearPoint, h1]
    · have hw := (norm_le_one_iff w).1 (mem_closedBall_zero_iff.1 w.2)
      have h0 : 0 ≤ chordHeight ((w : ℂ).re - (w : ℂ).im) := Real.sqrt_nonneg _
      obtain ⟨b, hb, hbw⟩ := intermediate_value_Icc (neg_le_self h0)
        (continuous_chordShear.comp (by fun_prop : Continuous fun b : ℝ =>
          ((w : ℂ).re - (w : ℂ).im, b))).continuousOn
        (show (w : ℂ).re + (w : ℂ).im ∈ Icc _ _ from by
          simpa [chordShear_chordHeight, chordShear_neg_chordHeight] using abs_le.1 hw.2)
      obtain ⟨z, hz1, hz2⟩ : ∃ z : ℂ, z.re - z.im = (w : ℂ).re - (w : ℂ).im ∧ z.re + z.im = b :=
        ⟨⟨(b + ((w : ℂ).re - (w : ℂ).im)) / 2, (b - ((w : ℂ).re - (w : ℂ).im)) / 2⟩,
          by simp; ring, by simp; ring⟩
      refine ⟨⟨z, mem_closedBall_zero_iff.2 ((norm_le_one_iff z).2 ?_)⟩, Subtype.ext
        (eq_of_turned ?_ ?_)⟩
      · rw [hz1, hz2]
        exact ⟨hw.1, abs_le.2 hb⟩
      · exact (re_sub_im_shearPoint z).trans hz1
      · exact (re_add_im_shearPoint z).trans (by rw [hz1, hz2]; exact hbw)
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb), fun z hz => Subtype.ext ?_,
    fun z => rfl⟩
  refine eq_of_turned (re_sub_im_shearPoint z) ((re_add_im_shearPoint z).trans ?_)
  have h1 := (norm_le_one_iff z).1 hz.le
  have h2 : |(z : ℂ).re + (z : ℂ).im| = chordHeight ((z : ℂ).re - (z : ℂ).im) := by
    have h3 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [chordHeight, eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith) (abs_nonneg _), sq_abs]
    linarith
  rcases eq_or_eq_neg_of_abs_eq h2 with h | h
  · rw [h, chordShear_chordHeight]
  · rw [h, chordShear_neg_chordHeight]

/-- **The conformal and the projective model of the hyperbolic plane**: a homeomorphism of the disc
which fixes the circle and carries geodesic circles to chords. -/
theorem exists_homeomorph_projective : ∃ f : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
    ∀ z, (f z : ℂ) = ((2 / (1 + ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * z := by
  have h1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hnf : ∀ z : ℂ, ‖((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hng : ∀ z : ℂ, ‖((1 / (1 + √(1 - ‖z‖ ^ 2)) : ℝ) : ℂ) * z‖ = ‖z‖ / (1 + √(1 - ‖z‖ ^ 2)) :=
    fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
  refine ⟨⟨⟨fun z => ⟨((2 / (1 + ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * z, ?_⟩,
    fun z => ⟨((1 / (1 + √(1 - ‖(z : ℂ)‖ ^ 2)) : ℝ) : ℂ) * z, ?_⟩, fun z => Subtype.ext ?_,
    fun z => Subtype.ext ?_⟩, ?_, ?_⟩, fun z => rfl⟩
  · rw [mem_closedBall_zero_iff, hnf, div_le_one (by positivity)]
    nlinarith [sq_nonneg (‖(z : ℂ)‖ - 1)]
  · rw [mem_closedBall_zero_iff, hng, div_le_one (by positivity)]
    linarith [h1 z, Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)]
  · have h2 : √(1 - (2 * ‖(z : ℂ)‖ / (1 + ‖(z : ℂ)‖ ^ 2)) ^ 2) =
        (1 - ‖(z : ℂ)‖ ^ 2) / (1 + ‖(z : ℂ)‖ ^ 2) := by
      rw [← Real.sqrt_sq (div_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h1 z)))
        (by positivity : 0 ≤ 1 + ‖(z : ℂ)‖ ^ 2))]
      congr 1
      field_simp
      ring
    change ((1 / (1 + √(1 - ‖((2 / (1 + ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * z‖ ^ 2)) : ℝ) : ℂ) *
      (((2 / (1 + ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ) * z) = z
    rw [hnf, h2, ← mul_assoc, ← Complex.ofReal_mul, show 1 / (1 + (1 - ‖(z : ℂ)‖ ^ 2) /
      (1 + ‖(z : ℂ)‖ ^ 2)) * (2 / (1 + ‖(z : ℂ)‖ ^ 2)) = 1 by field_simp; ring,
      Complex.ofReal_one, one_mul]
  · have h2 : √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 = 1 - ‖(z : ℂ)‖ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h1 z)))
    have h3 := Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)
    change ((2 / (1 + ‖((1 / (1 + √(1 - ‖(z : ℂ)‖ ^ 2)) : ℝ) : ℂ) * z‖ ^ 2) : ℝ) : ℂ) *
      (((1 / (1 + √(1 - ‖(z : ℂ)‖ ^ 2)) : ℝ) : ℂ) * z) = z
    rw [hng, ← mul_assoc, ← Complex.ofReal_mul, show 2 / (1 + (‖(z : ℂ)‖ /
      (1 + √(1 - ‖(z : ℂ)‖ ^ 2))) ^ 2) * (1 / (1 + √(1 - ‖(z : ℂ)‖ ^ 2))) = 1 by
        field_simp
        linarith, Complex.ofReal_one, one_mul]
  · refine Continuous.subtype_mk (.mul (Complex.continuous_ofReal.comp ?_) continuous_subtype_val) _
    exact continuous_const.div (by fun_prop) fun z => by positivity
  · refine Continuous.subtype_mk (.mul (Complex.continuous_ofReal.comp ?_) continuous_subtype_val) _
    exact continuous_const.div (by fun_prop) fun z => by positivity

/-- The circular arcs of the smoothing in the turned coordinates. -/
theorem mem_smoothingPicture_iff (z : ℂ) : z ∈ smoothingPicture (1 + Complex.I) ↔
    2 * |z.re + z.im| = 1 + ‖z‖ ^ 2 := by
  have h : ∀ w : ℂ, ‖w‖ = 1 ↔ w.re * w.re + w.im * w.im = 1 := fun w => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
  rw [smoothingPicture, mem_ofPred_eq, h, h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im]
  constructor
  · rintro (h | h)
    · rw [abs_of_nonneg (by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im])]
      linarith
    · rw [abs_of_nonpos (by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im])]
      linarith
  · intro h
    rcases abs_choice (z.re + z.im) with h' | h' <;> rw [h'] at h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **A homeomorphism of the disc that fixes the circle carries the circular arcs between the ends
of the two diameters to the angular smoothing of the diameters.** -/
theorem exists_homeomorph_smoothing : ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
        (2 * (k z : ℂ) ∈ smoothing 1 ↔ (z : ℂ) ∈ smoothingPicture (1 + Complex.I)) := by
  obtain ⟨f, hf⟩ := exists_homeomorph_projective
  obtain ⟨g, hg1, hg⟩ := exists_homeomorph_shear
  have hf1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z = z := fun z hz =>
    Subtype.ext (by rw [hf, hz]; norm_num)
  refine ⟨f.trans g, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, hf1 z hz, hg1 z hz]
  · have hd : (0 : ℝ) < 1 + ‖(z : ℂ)‖ ^ 2 := by positivity
    have hfz : ‖(f z : ℂ)‖ < 1 := by
      rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_one hd]
      nlinarith [sq_pos_of_pos (sub_pos.2 hz)]
    have hab : ((f z : ℂ).re - (f z : ℂ).im) ^ 2 + ((f z : ℂ).re + (f z : ℂ).im) ^ 2 < 2 := by
      have h1 : (f z : ℂ).re * (f z : ℂ).re + (f z : ℂ).im * (f z : ℂ).im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact pow_lt_one₀ (norm_nonneg _) hfz two_ne_zero
      linarith
    have hb : (f z : ℂ).re + (f z : ℂ).im =
        2 / (1 + ‖(z : ℂ)‖ ^ 2) * ((z : ℂ).re + (z : ℂ).im) := by
      rw [hf, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_add]
    have h2 : ∀ w : ℂ, (2 * w).re = 2 * w.re ∧ (2 * w).im = 2 * w.im := fun w => by simp
    have h3 : ∀ x : ℝ, max 1 (2 * x) = 2 * max (1 / 2) x := fun x => by
      rw [mul_max_of_nonneg _ _ zero_le_two]
      norm_num
    refine (abs_add_eq_max_iff one_pos (2 * (g (f z) : ℂ)).re (2 * (g (f z) : ℂ)).im).trans ?_
    rw [(h2 _).1, (h2 _).2, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_two, hg,
      re_sub_im_shearPoint, re_add_im_shearPoint, mem_smoothingPicture_iff,
      h3, mul_right_inj' two_ne_zero, abs_chordShear_eq_iff hab, hb, abs_mul,
      abs_of_pos (by positivity), div_mul_eq_mul_div, div_eq_one_iff_eq hd.ne']

/-- The same for the other smoothing. -/
theorem exists_homeomorph_smoothing_neg : ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
        (2 * (k z : ℂ) ∈ smoothing (-1) ↔ (z : ℂ) ∈ smoothingPicture (1 - Complex.I)) := by
  obtain ⟨k, hk1, hk⟩ := exists_homeomorph_smoothing
  let c : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    Complex.conjLIE.toHomeomorph.subtype fun z => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact (Complex.norm_conj z).symm ▸ Iff.rfl
  have hc : ∀ z, (c z : ℂ) = (starRingEnd ℂ) z := fun z => rfl
  have hcn : ∀ z, ‖(c z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => Complex.norm_conj z
  have hcc : ∀ z, c (c z) = z := fun z => Subtype.ext (Complex.conj_conj (z : ℂ))
  refine ⟨c.trans (k.trans c), fun z hz => ?_, fun z hz => ?_⟩
  · change c (k (c z)) = z
    rw [hk1 _ ((hcn z).trans hz), hcc]
  · have h1 := hk (c z) ((hcn z).trans_lt hz)
    change 2 * (c (k (c z)) : ℂ) ∈ smoothing (-1) ↔ _
    have h2 : 2 * (c (k (c z)) : ℂ) ∈ smoothing (-1) ↔ 2 * (k (c z) : ℂ) ∈ smoothing 1 := by
      simp [hc, smoothing, MarkedSurface.cross]
    rw [h2, h1, smoothingPicture, smoothingPicture, mem_ofPred_eq, mem_ofPred_eq, hc]
    have h3 : ∀ w : ℂ, ‖w‖ = ‖(starRingEnd ℂ) w‖ := fun w => (Complex.norm_conj w).symm
    rw [h3 ((starRingEnd ℂ) (z : ℂ) - _), h3 ((starRingEnd ℂ) (z : ℂ) + _)]
    simp [sub_eq_add_neg]

end SharedLemmasB.RoundSmoothing
