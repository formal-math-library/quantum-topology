import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Profile

/-!
# The band of a slide at a crossing and its first deformations

The arc of a band slide and its framing, vertical in the band, are deformed in turned coordinates
until the arc lies at the constant height `-1`, its time falling strictly on a long interval.
Every field met on the way is, up to the velocity, in the plane of the upward direction and a
direction `(1, k)` which the velocity never has.

## Main definitions

* `LayerCrossing.bandPoint`, `bandField`: the arc of the slide and its framing;
* `LayerCrossing.levelCurve m`: its deformation to the constant height;
* `LayerCrossing.levelField m`: the fields carried along.
-/

noncomputable section

open Set Function Filter Complex
open scoped ContDiff Topology

namespace Canon.LayerCrossing

open Real (smoothTransition)

/-- A point or vector given by its time, side and height. -/
def point (t s z : ℝ) : ℝ × ℂ := (t, (s : ℂ) + z * I)

theorem point_snd_re (t s z : ℝ) : (point t s z).2.re = s := by simp [point]

theorem point_snd_im (t s z : ℝ) : (point t s z).2.im = z := by simp [point]

theorem point_inj {t s z t' s' z' : ℝ} :
    point t s z = point t' s' z' ↔ t = t' ∧ s = s' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, by simpa [point_snd_re] using congrArg (fun x => x.2.re) h,
      by simpa [point_snd_im] using congrArg (fun x => x.2.im) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem smul_point (r t s z : ℝ) : r • point t s z = point (r * t) (r * s) (r * z) := by
  refine Prod.ext rfl ?_
  simp only [point, Prod.smul_snd, Complex.real_smul]
  push_cast
  ring

theorem norm_point_snd_le (t s z : ℝ) : ‖(point t s z).2‖ ≤ |s| + |z| := by
  refine (norm_add_le _ _).trans ?_
  simp

theorem contDiff_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t s z : E → ℝ}
    (ht : ContDiff ℝ ∞ t) (hs : ContDiff ℝ ∞ s) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun x => point (t x) (s x) (z x) :=
  ht.prodMk ((ofRealCLM.contDiff.comp hs).add ((ofRealCLM.contDiff.comp hz).mul contDiff_const))

theorem hasDerivAt_point {t s z : ℝ → ℝ} {t' s' z' u : ℝ} (ht : HasDerivAt t t' u)
    (hs : HasDerivAt s s' u) (hz : HasDerivAt z z' u) :
    HasDerivAt (fun v => point (t v) (s v) (z v)) (point t' s' z') u :=
  HasDerivAt.prodMk ht (hs.ofReal_comp.add (hz.ofReal_comp.mul_const I))

/-- How much the fields lean towards the side: `1` well inside `(-100, 131)`, `0` outside. -/
def lean (u : ℝ) : ℝ := smoothTransition (u + 100) * smoothTransition (131 - u)

theorem contDiff_lean : ContDiff ℝ ∞ lean :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem lean_mem (u : ℝ) : lean u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem lean_of_mid {u : ℝ} (h₁ : -99 ≤ u) (h₂ : u ≤ 130) : lean u = 1 := by
  rw [lean, Real.smoothTransition.one_of_one_le (show 1 ≤ u + 100 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 131 - u by linarith), mul_one]

theorem lean_of_notMem {u : ℝ} (h : u ∉ Ioo (-100 : ℝ) 131) : lean u = 0 := by
  rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
  · rw [lean, Real.smoothTransition.zero_of_nonpos (show u + 100 ≤ 0 by linarith), zero_mul]
  · rw [lean, Real.smoothTransition.zero_of_nonpos (show 131 - u ≤ 0 by linarith), mul_zero]

theorem sideSlope_eq_zero {u : ℝ} (h : sideSlope u = 0) : u ∈ Icc (1 / 2 : ℝ) (61 / 2) := by
  have h1 := rampSlope_nonneg (u - 61 / 2)
  have h2 := rampSlope_nonneg (1 / 2 - u)
  rw [sideSlope] at h
  constructor
  · by_contra hc
    linarith [rampSlope_pos (x := 1 / 2 - u) (by linarith [not_le.1 hc])]
  · by_contra hc
    linarith [rampSlope_pos (x := u - 61 / 2) (by linarith [not_le.1 hc])]

/-- Where the height does not change, the arc is outside the two corners. -/
theorem mem_of_deriv_bandHeight_eq_zero {u : ℝ} (h : deriv bandHeight u = 0) :
    u ≤ -(1 / 2) ∨ u ∈ Icc (1 / 2 : ℝ) (61 / 2) ∨ 63 / 2 ≤ u := by
  by_contra hc
  simp only [not_or, mem_Icc, not_and_or, not_le] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rcases h2 with h2 | h2
  · exact (deriv_bandHeight_pos ⟨h1, h2⟩).ne' h
  · exact (deriv_bandHeight_neg ⟨h2, h3⟩).ne h

/-- The time of the deformation to the constant height. -/
def levelTime (m u : ℝ) : ℝ := (1 - m) * bandTime u + m * wideTime u

/-- The slope of that time. -/
def levelSlope (m u : ℝ) : ℝ := (1 - m) * timeSlope u + m * wideSlope u

theorem hasDerivAt_levelTime (m u : ℝ) : HasDerivAt (levelTime m) (levelSlope m u) u :=
  ((hasDerivAt_bandTime u).const_mul (1 - m)).add ((hasDerivAt_wideTime u).const_mul m)

variable {m : ℝ}

theorem levelSlope_nonpos (hm : m ∈ Icc (0 : ℝ) 1) (u : ℝ) : levelSlope m u ≤ 0 :=
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hm.2) (timeSlope_nonpos u))
    (mul_nonpos_of_nonneg_of_nonpos hm.1 (wideSlope_nonpos u))

theorem levelSlope_neg (hm : m ∈ Icc (0 : ℝ) 1) {u : ℝ} (h : sideSlope u = 0) :
    levelSlope m u < 0 := by
  obtain ⟨h1, h2⟩ := sideSlope_eq_zero h
  have hw := wideSlope_neg (u := u) ⟨by linarith, by linarith⟩
  rw [levelSlope, timeSlope_of_mid h1 h2]
  exact convex_Iio (0 : ℝ) (show -(1 / 32 : ℝ) < 0 by norm_num) hw (sub_nonneg.2 hm.2) hm.1
    (by ring)

theorem sideSlope_sub_levelSlope_pos (hm : m ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 < sideSlope u - levelSlope m u := by
  rcases (sideSlope_nonneg u).eq_or_lt with h | h
  · linarith [levelSlope_neg hm h.symm]
  · linarith [levelSlope_nonpos hm u]

/-- The skew direction is never that of the velocity. -/
theorem sideSlope_sub_lean_mul_pos (hm : m ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 < sideSlope u - lean u * levelSlope m u := by
  rcases (sideSlope_nonneg u).eq_or_lt with h | h
  · obtain ⟨h1, h2⟩ := sideSlope_eq_zero h.symm
    rw [lean_of_mid (by linarith) (by linarith), one_mul]
    exact sideSlope_sub_levelSlope_pos hm u
  · linarith [mul_nonpos_of_nonneg_of_nonpos (lean_mem u).1 (levelSlope_nonpos hm u)]

/-- The curve of the deformation to the constant height. -/
def levelCurve (m u : ℝ) : ℝ × ℂ :=
  point (levelTime m u) (bandSide u) ((1 - m) * bandHeight u - m)

theorem hasDerivAt_levelCurve (m u : ℝ) : HasDerivAt (levelCurve m)
    (point (levelSlope m u) (sideSlope u) ((1 - m) * deriv bandHeight u)) u :=
  hasDerivAt_point (hasDerivAt_levelTime m u) (hasDerivAt_bandSide u)
    (((contDiff_bandHeight.differentiable (by simp) u).hasDerivAt.const_mul (1 - m)).sub_const m)

theorem contDiff_levelCurve : ContDiff ℝ ∞ (uncurry levelCurve) :=
  contDiff_point (((contDiff_const.sub contDiff_fst).mul (contDiff_bandTime.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_wideTime.comp contDiff_snd)))
    (contDiff_bandSide.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).mul (contDiff_bandHeight.comp contDiff_snd)).sub contDiff_fst)

theorem notMem_cases {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) : u ≤ -100 ∨ 131 ≤ u :=
  (not_and_or.1 hu).imp le_of_not_gt le_of_not_gt

theorem levelTime_of_notMem (m : ℝ) {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) :
    ∃ n : ℤ, levelTime m u = n := by
  rcases notMem_cases hu with h | h
  · exact ⟨0, by rw [levelTime, bandTime_of_le (by linarith), wideTime_of_le h]; simp⟩
  · exact ⟨-1, by rw [levelTime, bandTime_of_ge (by linarith), wideTime_of_ge h]; push_cast; ring⟩

theorem abs_bandSide_le {u : ℝ} (hu : u ∈ Icc (-100 : ℝ) 131) : |bandSide u| ≤ 5 := by
  have h1 := monotone_bandSide hu.1
  have h2 := monotone_bandSide hu.2
  rw [bandSide_of_le (u := -100) (by norm_num)] at h1
  rw [bandSide_of_ge (u := 131) (by norm_num)] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem levelTime_mem (hm : m ∈ Icc (0 : ℝ) 1) (u : ℝ) : levelTime m u ∈ Icc (-1 : ℝ) 0 :=
  convex_Icc (-1 : ℝ) 0 (bandTime_mem u) (wideTime_mem u) (sub_nonneg.2 hm.2) hm.1 (by ring)

theorem levelTime_ends (hm : m ∈ Icc (0 : ℝ) 1) {u v : ℝ} (hu : levelTime m u = 0)
    (hv : levelTime m v = -1) : bandSide u < 1 ∧ 1 < bandSide v := by
  have hanti : Antitone (levelTime m) :=
    antitone_of_hasDerivAt_nonpos (hasDerivAt_levelTime m) (levelSlope_nonpos hm)
  have hlt := strictAntiOn_wideTime
  have hneg : ∀ x ∈ Icc (1 / 2 : ℝ) (61 / 2), levelTime m x ∈ Ioo (-1 : ℝ) 0 := fun x hx => by
    refine convex_Ioo (-1 : ℝ) 0 ?_ ?_ (sub_nonneg.2 hm.2) hm.1 (by ring)
    · rw [bandTime_of_mid hx.1 hx.2]
      constructor <;> linarith [hx.1, hx.2]
    · have h1 := hlt (a := -100) ⟨le_rfl, by norm_num⟩
        (b := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by linarith [hx.1])
      have h2 := hlt (a := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (b := 131) ⟨by norm_num, le_rfl⟩
        (by linarith [hx.2])
      rw [wideTime_of_le le_rfl] at h1
      rw [wideTime_of_ge le_rfl] at h2
      exact ⟨h2, h1⟩
  have hu' : u < 1 / 2 := by
    by_contra hc
    linarith [hanti (not_lt.1 hc), (hneg (1 / 2) ⟨le_rfl, by norm_num⟩).2]
  have hv' : 61 / 2 < v := by
    by_contra hc
    linarith [hanti (not_lt.1 hc), (hneg (61 / 2) ⟨by norm_num, le_rfl⟩).1]
  constructor
  · rw [bandSide, ramp_of_nonpos (x := u - 61 / 2) (by linarith)]
    linarith [ramp_pos (x := 1 / 2 - u) (by linarith)]
  · rw [bandSide, ramp_of_nonpos (x := 1 / 2 - v) (by linarith)]
    linarith [ramp_pos (x := v - 61 / 2) (by linarith)]

/-- A field may be carried by the deformed arc when it is never tangent and is right outside. -/
theorem isProfile_levelCurve (hm : m ∈ Icc (0 : ℝ) 1) {G : ℝ → ℝ × ℂ} (hG : ContDiff ℝ ∞ G)
    (hout : ∀ u, u ∉ Ioo (-100 : ℝ) 131 → G u = (-1, 0))
    (hne : ∀ u r : ℝ,
      G u ≠ r • point (levelSlope m u) (sideSlope u) ((1 - m) * deriv bandHeight u)) :
    IsProfile (levelCurve m) G where
  contDiff_curve := contDiff_levelCurve.comp ((contDiff_const (c := m)).prodMk contDiff_id)
  contDiff_field := hG
  straight u hu := by
    refine ⟨?_, hout u hu⟩
    obtain ⟨n, hn⟩ := levelTime_of_notMem m hu
    have hz : bandHeight u = -1 := by
      rcases notMem_cases hu with h | h
      · exact bandHeight_of_le (by linarith)
      · exact bandHeight_of_ge (by linarith)
    refine ⟨n, Prod.ext hn ?_⟩
    simp only [levelCurve, point, hz]
    push_cast
    ring
  norm_le u hu := (norm_point_snd_le _ _ _).trans (by
    have hz := bandHeight_mem u
    have : |(1 - m) * bandHeight u - m| ≤ 1 :=
      abs_le.2 ⟨by nlinarith [hm.1, hm.2, hz.1], by nlinarith [hm.1, hm.2, hz.2]⟩
    linarith [abs_bandSide_le (Ioo_subset_Icc_self hu)])
  ne_zero u h := by
    have hs : bandSide u = 0 := by simpa [levelCurve, point_snd_re] using congrArg re h
    have hz : (1 - m) * bandHeight u - m = 0 := by
      simpa [levelCurve, point_snd_im] using congrArg im h
    rw [bandSide_eq_zero_iff.1 hs, bandHeight_of_le (by norm_num)] at hz
    linarith
  injective u v n h1 h2 := by
    have hs : bandSide v = bandSide u := by
      simpa [levelCurve, point_snd_re] using congrArg re h2
    have h1' : levelTime m v = levelTime m u + n := h1
    have hu := levelTime_mem hm u
    have hv := levelTime_mem hm v
    have hn1 : (-1 : ℝ) ≤ n := by linarith [hv.1, hu.2]
    have hn2 : (n : ℝ) ≤ 1 := by linarith [hv.2, hu.1]
    rcases show n = -1 ∨ n = 0 ∨ n = 1 by
      have a : (-1 : ℤ) ≤ n := by exact_mod_cast hn1
      have b : n ≤ (1 : ℤ) := by exact_mod_cast hn2
      omega with rfl | rfl | rfl <;> push_cast at h1'
    · obtain ⟨a, b⟩ := levelTime_ends hm (u := u) (v := v) (by linarith [hv.1, hu.2])
        (by linarith [hv.1, hu.2])
      linarith
    · exact (strictMono_of_hasDerivAt_pos
        (fun x => (hasDerivAt_bandSide x).sub (hasDerivAt_levelTime m x))
        (sideSlope_sub_levelSlope_pos hm)).injective
        (show bandSide u - levelTime m u = bandSide v - levelTime m v by linarith)
    · obtain ⟨a, b⟩ := levelTime_ends hm (u := v) (v := u) (by linarith [hv.2, hu.1])
        (by linarith [hv.2, hu.1])
      linarith
  deriv_ne_zero u h := by
    rw [(hasDerivAt_levelCurve m u).deriv,
      show (0 : ℝ × ℂ) = point 0 0 0 from Prod.ext rfl (by simp [point]), point_inj] at h
    linarith [sideSlope_sub_levelSlope_pos hm u]
  ne_smul u r := by
    rw [(hasDerivAt_levelCurve m u).deriv]
    exact hne u r

/-- A field leaning as far as the height allows is never tangent to the deformed arc. -/
theorem skew_ne_smul (hm : m ∈ Icc (0 : ℝ) 1) {u a γ : ℝ} (h : a ≠ 0 ∨ γ ≠ 0) (r : ℝ) :
    point a (lean u * a) γ ≠
      r • point (levelSlope m u) (sideSlope u) ((1 - m) * deriv bandHeight u) := by
  rw [smul_point, Ne, point_inj]
  rintro ⟨h1, h2, h3⟩
  have : r * (sideSlope u - lean u * levelSlope m u) = 0 := by rw [h1] at h2; linarith
  obtain rfl : r = 0 := (mul_eq_zero.1 this).resolve_right (sideSlope_sub_lean_mul_pos hm u).ne'
  rcases h with h | h <;> simp_all

/-- The arc of the band slide. -/
def bandPoint : ℝ → ℝ × ℂ := levelCurve 0

/-- The framing of the arc, vertical in the band. -/
def bandField (u : ℝ) : ℝ × ℂ := point (bandHeight u) (1 + bandHeight u) 0

theorem bandPoint_apply (u : ℝ) :
    bandPoint u = point (bandTime u) (bandSide u) (bandHeight u) := by
  simp [bandPoint, levelCurve, levelTime]

theorem bandPoint_velocity (u : ℝ) :
    point (levelSlope 0 u) (sideSlope u) ((1 - 0) * deriv bandHeight u) =
      point (timeSlope u) (sideSlope u) (deriv bandHeight u) := by
  simp [levelSlope]

theorem bandField_of_notMem {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) : bandField u = (-1, 0) := by
  rcases notMem_cases hu with h | h
  · simp [bandField, point, bandHeight_of_le (show u ≤ -(1 / 2) by linarith)]
  · simp [bandField, point, bandHeight_of_ge (show 63 / 2 ≤ u by linarith)]

theorem bandField_ne_smul (u r : ℝ) :
    bandField u ≠ r • point (timeSlope u) (sideSlope u) (deriv bandHeight u) := by
  rw [bandField, smul_point, Ne, point_inj]
  rintro ⟨h1, h2, h3⟩
  rcases mul_eq_zero.1 h3.symm with rfl | hz
  · linarith
  rcases mem_of_deriv_bandHeight_eq_zero hz with h | ⟨h, h'⟩ | h
  · rw [bandHeight_of_le h, timeSlope_of_out (.inl h)] at h1; linarith
  · rw [bandHeight_of_mid h h', sideSlope_of_mid h h'] at h2; linarith
  · rw [bandHeight_of_ge h, timeSlope_of_out (.inr h)] at h1; linarith

/-- The multiple of the velocity by which the field of the band differs from a leaning one. -/
def drift (u : ℝ) : ℝ :=
  (1 + bandHeight u - lean u * bandHeight u) / (sideSlope u - lean u * timeSlope u)

theorem drift_denom_pos (u : ℝ) : 0 < sideSlope u - lean u * timeSlope u := by
  simpa [levelSlope] using sideSlope_sub_lean_mul_pos (m := 0) ⟨le_rfl, zero_le_one⟩ u

theorem contDiff_rampSlope : ContDiff ℝ ∞ rampSlope :=
  Real.smoothTransition.contDiff.add (contDiff_id.mul
    (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2)

theorem contDiff_timeSlope : ContDiff ℝ ∞ timeSlope :=
  (((contDiff_rampSlope.comp (contDiff_id.add contDiff_const)).sub contDiff_const).add
    (contDiff_rampSlope.comp (contDiff_const.sub contDiff_id))).neg.div_const 32

theorem contDiff_sideSlope : ContDiff ℝ ∞ sideSlope :=
  ((contDiff_rampSlope.comp (contDiff_id.sub contDiff_const)).add
    (contDiff_rampSlope.comp (contDiff_const.sub contDiff_id))).div_const 32

theorem contDiff_drift : ContDiff ℝ ∞ drift :=
  ((contDiff_const.add contDiff_bandHeight).sub (contDiff_lean.mul contDiff_bandHeight)).div
    (contDiff_sideSlope.sub (contDiff_lean.mul contDiff_timeSlope)) fun u => (drift_denom_pos u).ne'

theorem drift_of_notMem {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) : drift u = 0 := by
  rw [drift, lean_of_notMem hu]
  rcases notMem_cases hu with h | h
  · simp [bandHeight_of_le (show u ≤ -(1 / 2) by linarith)]
  · simp [bandHeight_of_ge (show 63 / 2 ≤ u by linarith)]

/-- The component of the field of the band in the time, after the drift is taken off. -/
def leanPart (u : ℝ) : ℝ := bandHeight u - drift u * timeSlope u

/-- The component upwards. -/
def upPart (u : ℝ) : ℝ := -(drift u * deriv bandHeight u)

theorem bandField_sub_drift (u : ℝ) :
    bandField u - drift u • point (timeSlope u) (sideSlope u) (deriv bandHeight u) =
      point (leanPart u) (lean u * leanPart u) (upPart u) := by
  have h : drift u * (sideSlope u - lean u * timeSlope u) =
      1 + bandHeight u - lean u * bandHeight u := div_mul_cancel₀ _ (drift_denom_pos u).ne'
  have hs : 1 + bandHeight u - drift u * sideSlope u = lean u * leanPart u := by
    rw [leanPart]; linarith
  rw [smul_point, ← hs]
  refine Prod.ext rfl ?_
  simp only [bandField, point, leanPart, upPart, Prod.snd_sub]
  push_cast
  ring

/-- The angle of the field after the band: half a turn at each corner. -/
def cornerAngle (u : ℝ) : ℝ := Real.pi * (smoothTransition (u + 1 / 2) + smoothTransition
    (u - 61 / 2))

theorem contDiff_cornerAngle : ContDiff ℝ ∞ cornerAngle :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The leaning field at an angle. -/
def angleField (Λ u : ℝ) : ℝ × ℂ :=
  point (-Real.cos Λ) (lean u * -Real.cos Λ) (-Real.sin Λ)

theorem angleField_ne (hm : m ∈ Icc (0 : ℝ) 1) (Λ u r : ℝ) :
    angleField Λ u ≠
      r • point (levelSlope m u) (sideSlope u) ((1 - m) * deriv bandHeight u) := by
  refine skew_ne_smul hm ?_ r
  by_contra hc
  rw [not_or, not_not, not_not, neg_eq_zero, neg_eq_zero] at hc
  have := Real.sin_sq_add_cos_sq Λ
  rw [hc.1, hc.2] at this
  norm_num at this

theorem angleField_of_notMem {u Λ : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) (hc : Real.cos Λ = 1)
    (hs : Real.sin Λ = 0) : angleField Λ u = (-1, 0) := by
  simp [angleField, point, lean_of_notMem hu, hc, hs]

theorem cornerAngle_of_notMem {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) :
    cornerAngle u = 0 ∧ u ≤ -100 ∨ cornerAngle u = 2 * Real.pi ∧ 131 ≤ u := by
  rcases notMem_cases hu with h | h
  · left
    refine ⟨?_, h⟩
    rw [cornerAngle, Real.smoothTransition.zero_of_nonpos (show u + 1 / 2 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show u - 61 / 2 ≤ 0 by linarith)]
    ring
  · right
    refine ⟨?_, h⟩
    rw [cornerAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ u - 61 / 2 by linarith)]
    ring

/-- The fields joining the field of the band, less its drift, to the angle field. -/
def cornerField (w u : ℝ) : ℝ × ℂ :=
  point ((1 - w) * leanPart u + w * -Real.cos (cornerAngle u))
    (lean u * ((1 - w) * leanPart u + w * -Real.cos (cornerAngle u)))
    ((1 - w) * upPart u + w * -Real.sin (cornerAngle u))

theorem cornerField_zero (u : ℝ) :
    cornerField 0 u = bandField u - drift u • point (timeSlope u) (sideSlope u)
      (deriv bandHeight u) := by
  simp [bandField_sub_drift, cornerField]

theorem cornerField_one (u : ℝ) : cornerField 1 u = angleField (cornerAngle u) u := by
  simp [cornerField, angleField]

theorem cornerField_ne (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (u r : ℝ) :
    cornerField w u ≠ r • point (timeSlope u) (sideSlope u) (deriv bandHeight u) := by
  rw [← bandPoint_velocity]
  refine skew_ne_smul ⟨le_rfl, zero_le_one⟩ ?_ r
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨hA, hB⟩ := hc
  rcases hw.2.eq_or_lt with rfl | hw1
  · simp only [sub_self, zero_mul, zero_add, one_mul, neg_eq_zero] at hA hB
    have := Real.sin_sq_add_cos_sq (cornerAngle u)
    rw [hA, hB] at this
    norm_num at this
  by_cases hout : u ≤ -(1 / 2) ∨ u ∈ Icc (1 / 2 : ℝ) (61 / 2) ∨ 63 / 2 ≤ u
  · simp only [leanPart] at hA
    rcases hout with h | ⟨h, h'⟩ | h
    · have : cornerAngle u = 0 := by
        rw [cornerAngle, Real.smoothTransition.zero_of_nonpos (show u + 1 / 2 ≤ 0 by linarith),
          Real.smoothTransition.zero_of_nonpos (show u - 61 / 2 ≤ 0 by linarith)]
        ring
      rw [bandHeight_of_le h, timeSlope_of_out (.inl h), this, Real.cos_zero] at hA
      linarith
    · have : cornerAngle u = Real.pi := by
        rw [cornerAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith),
          Real.smoothTransition.zero_of_nonpos (show u - 61 / 2 ≤ 0 by linarith)]
        ring
      have hd : drift u * timeSlope u = -1 := by
        rw [drift, bandHeight_of_mid h h', sideSlope_of_mid h h', timeSlope_of_mid h h',
          lean_of_mid (by linarith) (by linarith)]
        norm_num
      rw [bandHeight_of_mid h h', hd, this, Real.cos_pi] at hA
      linarith
    · have : cornerAngle u = 2 * Real.pi := by
        rw [cornerAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith),
          Real.smoothTransition.one_of_one_le (show 1 ≤ u - 61 / 2 by linarith)]
        ring
      rw [bandHeight_of_ge h, timeSlope_of_out (.inr h), this, Real.cos_two_pi] at hA
      linarith
  · have hmem : u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∨ u ∈ Ioo (61 / 2 : ℝ) (63 / 2) := by
      simp only [not_or, mem_Icc, not_and_or, not_le] at hout
      obtain ⟨h1, h2, h3⟩ := hout
      exact h2.imp (fun h => ⟨h1, h⟩) fun h => ⟨h, h3⟩
    have hd : 0 < drift u := by
      refine div_pos ?_ (drift_denom_pos u)
      rw [lean_of_mid (by rcases hmem with h | h <;> linarith [h.1])
        (by rcases hmem with h | h <;> linarith [h.2])]
      linarith
    simp only [upPart] at hB
    rcases hmem with h | h
    · have hs : 0 ≤ Real.sin (cornerAngle u) := by
        rw [cornerAngle, Real.smoothTransition.zero_of_nonpos
          (show u - 61 / 2 ≤ 0 by linarith [h.2]), add_zero]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _))
          (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _))
      nlinarith [mul_pos (sub_pos.2 hw1) (mul_pos hd (deriv_bandHeight_pos h)),
        mul_nonneg hw.1 hs]
    · have hs : Real.sin (cornerAngle u) ≤ 0 := by
        rw [cornerAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith [h.1]),
          show Real.pi * (1 + smoothTransition (u - 61 / 2)) = Real.pi * smoothTransition
            (u - 61 / 2) + Real.pi by ring,
          Real.sin_add_pi, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _))
          (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _))
      nlinarith [mul_pos (sub_pos.2 hw1) (mul_pos hd (neg_pos.2 (deriv_bandHeight_neg h))),
        mul_nonpos_of_nonneg_of_nonpos hw.1 hs]

theorem cornerField_of_notMem (w : ℝ) {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) :
    cornerField w u = (-1, 0) := by
  have hu' : u ≤ -(1 / 2) ∨ 63 / 2 ≤ u :=
    (notMem_cases hu).imp (fun h => by linarith) fun h => by linarith
  have hz : bandHeight u = -1 := by
    rcases hu' with h | h
    exacts [bandHeight_of_le h, bandHeight_of_ge h]
  have hA : leanPart u = -1 := by rw [leanPart, hz, timeSlope_of_out hu']; ring
  have hB : upPart u = 0 := by simp [upPart, drift_of_notMem hu]
  have hΛ : Real.cos (cornerAngle u) = 1 ∧ Real.sin (cornerAngle u) = 0 := by
    rcases cornerAngle_of_notMem hu with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  simp [cornerField, point, hA, hB, hΛ.1, hΛ.2, lean_of_notMem hu]
  ring

/-- The angle which undoes the turn of the coordinates along the wide time. -/
def wideAngle (u : ℝ) : ℝ := -(2 * Real.pi * phase (wideTime u))

theorem contDiff_wideAngle : ContDiff ℝ ∞ wideAngle :=
  (contDiff_const.mul (contDiff_phase.comp contDiff_wideTime)).neg

theorem wideAngle_of_le {u : ℝ} (h : u ≤ -50) : wideAngle u = 0 := by
  rw [wideAngle, phase_of_near_zero (by linarith [wideTime_ge_of_le h])
    (by linarith [(wideTime_mem u).2])]
  simp

theorem wideAngle_of_ge {u : ℝ} (h : 81 ≤ u) : wideAngle u = 2 * Real.pi := by
  rw [wideAngle, phase_of_near_neg_one (by linarith [(wideTime_mem u).1])
    (by linarith [wideTime_le_of_ge h])]
  ring

/-- The fields along the deformation to the constant height. -/
def levelField (m u : ℝ) : ℝ × ℂ :=
  angleField ((1 - m) * cornerAngle u + m * wideAngle u) u

theorem contDiff_levelField : ContDiff ℝ ∞ (uncurry levelField) := by
  have hΛ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * cornerAngle p.2 + p.1 * wideAngle p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (contDiff_cornerAngle.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_wideAngle.comp contDiff_snd))
  exact contDiff_point hΛ.cos.neg ((contDiff_lean.comp contDiff_snd).mul hΛ.cos.neg) hΛ.sin.neg

theorem levelField_of_notMem (m : ℝ) {u : ℝ} (hu : u ∉ Ioo (-100 : ℝ) 131) :
    levelField m u = (-1, 0) := by
  rcases cornerAngle_of_notMem hu with ⟨h, hu'⟩ | ⟨h, hu'⟩
  · refine angleField_of_notMem hu ?_ ?_ <;>
      simp [h, wideAngle_of_le (show u ≤ -50 by linarith)]
  · have : (1 - m) * cornerAngle u + m * wideAngle u = 2 * Real.pi := by
      rw [h, wideAngle_of_ge (show 81 ≤ u by linarith)]; ring
    exact angleField_of_notMem hu (by rw [this, Real.cos_two_pi]) (by rw [this, Real.sin_two_pi])

theorem isProfile_level (hm : m ∈ Icc (0 : ℝ) 1) : IsProfile (levelCurve m) (levelField m) := by
  refine isProfile_levelCurve hm ?_ (fun _ hu => levelField_of_notMem m hu)
    fun u r => angleField_ne hm _ u r
  have h := contDiff_levelField.comp ((contDiff_const (c := m)).prodMk contDiff_id)
  simpa [Function.comp_def, Function.uncurry] using h

theorem isProfile_cornerField {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    IsProfile bandPoint (cornerField w) := by
  refine isProfile_levelCurve ⟨le_rfl, zero_le_one⟩ ?_ (fun _ hu => cornerField_of_notMem w hu)
    fun u r => by rw [bandPoint_velocity]; exact cornerField_ne w hw u r
  have hA : ContDiff ℝ ∞ fun u => (1 - w) * leanPart u + w * -Real.cos (cornerAngle u) :=
    (contDiff_const.mul (contDiff_bandHeight.sub (contDiff_drift.mul contDiff_timeSlope))).add
      (contDiff_const.mul contDiff_cornerAngle.cos.neg)
  exact contDiff_point hA (contDiff_lean.mul hA)
    ((contDiff_const.mul ((contDiff_drift.mul
      (contDiff_infty_iff_deriv.1 contDiff_bandHeight).2)).neg).add
        (contDiff_const.mul contDiff_cornerAngle.sin.neg))

/-- The field of the band less a multiple of its drift. -/
def driftField (w u : ℝ) : ℝ × ℂ :=
  bandField u - (w * drift u) • point (timeSlope u) (sideSlope u) (deriv bandHeight u)

theorem contDiff_driftField : ContDiff ℝ ∞ (uncurry driftField) :=
  (contDiff_point (contDiff_bandHeight.comp contDiff_snd)
      (contDiff_const.add (contDiff_bandHeight.comp contDiff_snd)) contDiff_const).sub
    ((contDiff_fst.mul (contDiff_drift.comp contDiff_snd)).smul
      (contDiff_point (contDiff_timeSlope.comp contDiff_snd) (contDiff_sideSlope.comp contDiff_snd)
        ((contDiff_infty_iff_deriv.1 contDiff_bandHeight).2.comp contDiff_snd)))

theorem isProfile_driftField (w : ℝ) : IsProfile bandPoint (driftField w) := by
  refine isProfile_levelCurve ⟨le_rfl, zero_le_one⟩
    (contDiff_driftField.comp ((contDiff_const (c := w)).prodMk contDiff_id))
    (fun u hu => ?_) fun u r h => ?_
  · simp [driftField, drift_of_notMem hu, bandField_of_notMem hu]
  · rw [bandPoint_velocity, driftField, sub_eq_iff_eq_add, ← add_smul] at h
    exact bandField_ne_smul u _ h

theorem driftField_zero : driftField 0 = bandField := by
  funext u
  show bandField u - (0 * drift u) • _ = bandField u
  rw [zero_mul, zero_smul ℝ, sub_zero]

theorem isProfile_band : IsProfile bandPoint bandField :=
  driftField_zero ▸ isProfile_driftField 0

end Canon.LayerCrossing
