/-
A flat annulus and the Möbius band obtained from it by a half twist.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.TwistedBandFamily
import Canon.Skein.TwistedBand

/-!
# A half twist of a flat annulus

The bands `Skein.KauffmanSphere.Unlink.twistBand` about the unit circle of the plane `z = 0` of
`ℝ³`, given by a field of directions `(C, S)` in the plane of the inward normal and the vertical,
are annuli when the field has period `1` and Möbius bands when it changes sign after one turn.
In the chart `Skein.KauffmanSphere.Unlink.unlinkChart` about the circle they are strips over the
first coordinate axis.  The flat band, with the constant field `(1, 0)`, and the band whose field
turns by the angle `π twistStair`, half the angle of the twisted band of the framing relation,
coincide outside the image of the standard ball; inside it the first is the flat strip and the
second the strip which makes half a right-handed turn.

## Main results

* `Skein.MoebiusTwist.isTwistedBandFamily_ringBand`: the band about the unit circle with a
  smooth unit field of directions which is periodic up to sign.
* `Skein.MoebiusTwist.exists_halfTwist`: the flat annulus and its half twist.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace MoebiusTwist

open KauffmanSphere KauffmanSphere.Unlink

/-- The band about the unit circle of the plane `z = 0` of `ℝ³` with the field of directions
`(C, S)`, its first variable being the angle: the point of parameter `(s, t)` lies at the angle
`s`, at the distance `exp (-t C / 36)` from the vertical axis and at the height `t S / 36`, the
functions `C` and `S` being taken at `s / 2π`. -/
def ringBand (C S : ℝ → ℝ) (x : ℝ × ℝ) : E3 :=
  twistBand 0 C S (x.1 / (2 * Real.pi), x.2)

/-- In the chart about the circle, the band is the strip over the first coordinate axis, run
through at the speed `2`, whose cross-sections are the segments from `-(C, S) / 4` to
`(C, S) / 4`. -/
theorem ringBand_eq (C S : ℝ → ℝ) (x : ℝ × ℝ) :
    ringBand C S x = unlinkChart 0 !₂[2 * x.1, x.2 / 4 * C (x.1 / (2 * Real.pi)),
      x.2 / 4 * S (x.1 / (2 * Real.pi))] := by
  have e : 2 * x.1 / (4 * Real.pi) = x.1 / (2 * Real.pi) := by
    have hpi := Real.pi_pos
    field_simp
    ring
  have h := unlinkChart_strip 0 C S (2 * x.1) x.2
  rw [e] at h
  exact h.symm

/-- The chart about a circle of the standard unlink is an oriented coordinate ball. -/
theorem isOrientedBall_unlinkChart (i : ℕ) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (unlinkChart i) :=
  ⟨(contDiff_unlinkChart i).contMDiff, preserves_unlinkChart i,
    fun _ hp _ hq h => unlinkChart_injOn i (hp 0) (hq 0) h⟩

/-- A field of directions which is periodic up to the sign `e` is, after `k` periods, the same
up to a sign. -/
theorem exists_sign_add_int {C S : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s) (k : ℤ) :
    ∃ e' : ℝ, (e' = 1 ∨ e' = -1) ∧ ∀ s, C (s + k) = e' * C s ∧ S (s + k) = e' * S s := by
  have h := exists_sign_forall_apply_add_int_mul
    (f := fun p : ℝ × ℝ => (p.2 * C p.1, p.2 * S p.1)) (T := 1) (by
      rcases he with rfl | rfl
      · exact Or.inl fun s a => by simp [hper s]
      · exact Or.inr fun s a => by simp [hper s]) k
  obtain ⟨e', he', h⟩ := h
  refine ⟨e', he', fun s => ?_⟩
  have h1 := h s 1
  simp only [mul_one, one_mul, Prod.mk.injEq] at h1
  exact h1

/-- A point of the band depends on the field of directions only through its multiple by the
second variable. -/
theorem ringBand_congr {C S C' S' : ℝ → ℝ} {s t t' : ℝ}
    (hC : t * C (s / (2 * Real.pi)) = t' * C' (s / (2 * Real.pi)))
    (hS : t * S (s / (2 * Real.pi)) = t' * S' (s / (2 * Real.pi))) :
    ringBand C S (s, t) = ringBand C' S' (s, t') := by
  simp only [ringBand, twistBand_apply, hC, hS]

/-- Going once around, a band whose field of directions is periodic up to the sign `e` comes back
to itself with the second variable multiplied by `e`. -/
theorem ringBand_add_two_pi {C S : ℝ → ℝ} {e : ℝ}
    (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s) (s t : ℝ) :
    ringBand C S (s + 2 * Real.pi, t) = ringBand C S (s, e * t) := by
  have e1 : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by
    have hpi := Real.pi_pos
    field_simp
  have e2 : 2 * Real.pi * (s / (2 * Real.pi) + 1) =
      2 * Real.pi * (s / (2 * Real.pi)) + (1 : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  have e3 : -(t * (e * C (s / (2 * Real.pi)))) / 36 = -(e * t * C (s / (2 * Real.pi))) / 36 := by
    ring
  have e4 : t * (e * S (s / (2 * Real.pi))) / 36 = e * t * S (s / (2 * Real.pi)) / 36 := by ring
  simp only [ringBand, twistBand_apply, e1, (hper _).1, (hper _).2, e2,
    polar_add_int_mul_two_pi, e3, e4]

/-- The band is smooth when its field of directions is. -/
theorem contDiff_ringBand {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (ringBand C S) := by
  have h : ContDiff ℝ ∞ (twistBand 0 C S) :=
    contDiff_polarBand _
      (Real.contDiff_exp.comp (((contDiff_snd.mul (hC.comp contDiff_fst)).neg).div_const 36))
      ((contDiff_snd.mul (hS.comp contDiff_fst)).div_const 36)
  exact h.comp (by fun_prop)

/-- The strip over the first coordinate axis with a smooth unit field of directions is immersed:
its differential is injective at every point. -/
theorem injective_fderiv_strip {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hsq : ∀ s, C s ^ 2 + S s ^ 2 = 1) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x : ℝ × ℝ => (!₂[2 * x.1, x.2 / 4 * C (x.1 / (2 * Real.pi)),
      x.2 / 4 * S (x.1 / (2 * Real.pi))] : E3)) p ∧
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ => (!₂[2 * x.1,
      x.2 / 4 * C (x.1 / (2 * Real.pi)), x.2 / 4 * S (x.1 / (2 * Real.pi))] : E3)) p) := by
  have hsm : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (!₂[2 * x.1, x.2 / 4 * C (x.1 / (2 * Real.pi)),
      x.2 / 4 * S (x.1 / (2 * Real.pi))] : E3)) := by
    refine contDiff_euclidean.2 fun k => ?_
    have hCx : ContDiff ℝ ∞ fun x : ℝ × ℝ => C (x.1 / (2 * Real.pi)) :=
      hC.comp (contDiff_fst.div_const _)
    have hSx : ContDiff ℝ ∞ fun x : ℝ × ℝ => S (x.1 / (2 * Real.pi)) :=
      hS.comp (contDiff_fst.div_const _)
    fin_cases k
    · exact contDiff_const.mul contDiff_fst
    · exact (contDiff_snd.div_const 4).mul hCx
    · exact (contDiff_snd.div_const 4).mul hSx
  have hd := hsm.differentiable (by simp) p
  refine ⟨hd, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have h0 := TorusChart.hasDerivAt_line_apply hd v 0
  simp only [hv, PiLp.zero_apply] at h0
  have h0' : HasDerivAt (fun t : ℝ => 2 * (p.1 + t * v.1)) (2 * v.1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p.1 + t * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    exact h1.const_mul 2
  have hv1 : v.1 = 0 := by
    have e := h0.unique (by simpa using h0')
    linarith
  have hline : ∀ t : ℝ, p + t • v = (p.1, p.2 + t * v.2) := fun t => by
    ext <;> simp [hv1]
  have h1 := TorusChart.hasDerivAt_line_apply hd v 1
  have h2 := TorusChart.hasDerivAt_line_apply hd v 2
  simp only [hv, PiLp.zero_apply, hline] at h1 h2
  have hl : HasDerivAt (fun t : ℝ => (p.2 + t * v.2) / 4) (v.2 / 4) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => p.2 + t * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
    exact h3.div_const 4
  have e1 := h1.unique (by simpa using hl.mul_const (C (p.1 / (2 * Real.pi))))
  have e2 := h2.unique (by simpa using hl.mul_const (S (p.1 / (2 * Real.pi))))
  have hv2 : v.2 = 0 := by
    have h3 : v.2 * (C (p.1 / (2 * Real.pi)) ^ 2 + S (p.1 / (2 * Real.pi)) ^ 2) = 0 := by
      linear_combination (-4 * C (p.1 / (2 * Real.pi))) * e1 +
        (-4 * S (p.1 / (2 * Real.pi))) * e2
    rw [hsq, mul_one] at h3
    exact h3
  ext <;> simp [hv1, hv2]

/-- **The band about the unit circle with a unit field of directions.**  For a smooth unit
field of directions `(C, S)` which is periodic up to a sign, the band `ringBand C S` is a family
of one band: an annulus if the sign is `1` and a Möbius band if it is `-1`. -/
theorem isTwistedBandFamily_ringBand {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s)
    (hsq : ∀ s, C s ^ 2 + S s ^ 2 = 1) :
    IsTwistedBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => ringBand C S := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨fun _ => (contDiff_ringBand hC hS).contMDiff, fun _ => ?_, fun _ s u _ => ?_, ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · rcases he with rfl | rfl
    · refine Or.inl fun s u => ?_
      show ringBand C S (s + 2 * Real.pi, u) = ringBand C S (s, u)
      rw [ringBand_add_two_pi hper, one_mul]
    · refine Or.inr fun s u => ?_
      show ringBand C S (s + 2 * Real.pi, u) = ringBand C S (s, -u)
      rw [ringBand_add_two_pi hper, neg_one_mul]
  · have h := injective_fderiv_strip hC hS hsq (s, u)
    have e : ringBand C S = fun x : ℝ × ℝ => unlinkChart 0 (!₂[2 * x.1,
        x.2 / 4 * C (x.1 / (2 * Real.pi)), x.2 / 4 * S (x.1 / (2 * Real.pi))] : E3) :=
      funext fun x => ringBand_eq C S x
    rw [e]
    exact StripSurgery.injective_mfderiv_comp_of_isOrientedBall (isOrientedBall_unlinkChart 0)
      h.1 h.2
  · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ h
    replace h : ringBand C S (s, u) = ringBand C S (s', u') := h
    simp only [ringBand, twistBand_apply] at h
    obtain ⟨hr, hz, k, hk⟩ := polar_eq_polar (Real.exp_pos _) (Real.exp_pos _) h
    have e1 : 2 * Real.pi * (s / (2 * Real.pi)) = s := mul_div_cancel₀ _ hpi.ne'
    have e2 : 2 * Real.pi * (s' / (2 * Real.pi)) = s' := mul_div_cancel₀ _ hpi.ne'
    rw [e1, e2] at hk
    have hk0 : k = 0 := by
      have h6 : (k : ℝ) < 1 := by nlinarith [hs.1, hs'.2]
      have h7 : (-1 : ℝ) < k := by nlinarith [hs.2, hs'.1]
      have h8 : k < 1 := by exact_mod_cast h6
      have h9 : -1 < k := by exact_mod_cast h7
      omega
    rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk
    rw [hk] at hr hz
    have a1 : (u - u') * C (s / (2 * Real.pi)) = 0 := by
      have := Real.exp_injective hr
      linarith
    have a2 : (u - u') * S (s / (2 * Real.pi)) = 0 := by linarith
    have a3 : (u - u') ^ 2 = 0 := by
      linear_combination (u - u') * C (s / (2 * Real.pi)) * a1 +
        (u - u') * S (s / (2 * Real.pi)) * a2 - (u - u') ^ 2 * hsq (s / (2 * Real.pi))
    have a4 : u = u' := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 a3
      linarith
    rw [a4, Subsingleton.elim i j, hk]

/-- The part of the band seen in the chart about the circle: the strip over the first coordinate
axis whose cross-sections are the segments from `-(C, S) / 4` to `(C, S) / 4`. -/
theorem unlinkChart_mem_bandSet_iff {C S : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s) (q : E3) :
    unlinkChart 0 q ∈ bandSet (fun _ : Fin 1 => ringBand C S) ↔
      ∃ s : ℝ, |s| ≤ 1 ∧ q 1 = s / 4 * C (q 0 / (4 * Real.pi)) ∧
        q 2 = s / 4 * S (q 0 / (4 * Real.pi)) := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨_, σ, s, hs, h⟩
    replace h : ringBand C S (σ, s) = unlinkChart 0 q := h
    simp only [ringBand, twistBand_apply, unlinkChart] at h
    obtain ⟨hr, hz, k, hk⟩ := polar_eq_polar (Real.exp_pos _) (Real.exp_pos _) h
    have hσ : q 0 / (4 * Real.pi) = σ / (2 * Real.pi) + k := by
      field_simp
      field_simp at hk
      linarith
    obtain ⟨e', he', hk'⟩ := exists_sign_add_int he hper k
    have hr' := Real.exp_injective hr
    have hee : e' * e' = 1 := by rcases he' with rfl | rfl <;> norm_num
    refine ⟨e' * s, ?_, ?_, ?_⟩
    · rcases he' with rfl | rfl
      · rwa [one_mul]
      · rwa [neg_one_mul, abs_neg]
    · rw [hσ, (hk' _).1]
      linear_combination (9 : ℝ) * hr' - (s / 4 * C (σ / (2 * Real.pi))) * hee
    · rw [hσ, (hk' _).2]
      linear_combination (-9 : ℝ) * hz - (s / 4 * S (σ / (2 * Real.pi))) * hee
  · rintro ⟨s, hs, e1, e2⟩
    refine ⟨0, q 0 / 2, s, hs, ?_⟩
    change ringBand C S (q 0 / 2, s) = _
    have e3 : q 0 / 2 / (2 * Real.pi) = q 0 / (4 * Real.pi) := by
      field_simp
      ring
    rw [ringBand_eq]
    simp only [e3]
    congr 1
    ext k
    fin_cases k
    · simp
      ring
    · simp [e1]
    · simp [e2]

/-- The points of the band over the part of the circle covered by the chart lie in the image of
the standard ball. -/
theorem ringBand_mem_image_unlinkChart {C S : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s) (hsq : ∀ s, C s ^ 2 + S s ^ 2 = 1)
    {σ s : ℝ}
    (hσ : |4 * Real.pi * (σ / (2 * Real.pi) - round (σ / (2 * Real.pi)))| ≤ 3) (hs : |s| ≤ 1) :
    ringBand C S (σ, s) ∈ unlinkChart 0 '' standardBall := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, round (σ / (2 * Real.pi)) = k := ⟨_, rfl⟩
  rw [hk] at hσ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, σ / (2 * Real.pi) - k = τ := ⟨_, rfl⟩
  rw [hτ] at hσ
  obtain ⟨e', he', hk'⟩ := exists_sign_add_int he hper k
  have hσ' : σ / (2 * Real.pi) = τ + k := by
    rw [← hτ]
    ring
  have hes : |e' * s| ≤ 1 := by
    rcases he' with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have hq := hsq τ
  have hCb : |C τ| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (S τ)])
  have hSb : |S τ| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (C τ)])
  have hs4 : |e' * s / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨!₂[4 * Real.pi * τ, e' * s / 4 * C τ, e' * s / 4 * S τ], fun j => ?_, ?_⟩
  · fin_cases j
    · exact hσ
    · change |e' * s / 4 * C τ| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg (e' * s / 4), abs_nonneg (C τ)]
    · change |e' * s / 4 * S τ| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg (e' * s / 4), abs_nonneg (S τ)]
  · have h := unlinkChart_strip 0 C S (4 * Real.pi * τ) (e' * s)
    have e1 : 4 * Real.pi * τ / (4 * Real.pi) = τ := by
      field_simp
    rw [e1] at h
    rw [h]
    simp only [ringBand, twistBand_apply, hσ', (hk' τ).1, (hk' τ).2]
    have e2 : 2 * Real.pi * (τ + k) = 2 * Real.pi * τ + k * (2 * Real.pi) := by ring
    have e3 : -(s * (e' * C τ)) / 36 = -(e' * s * C τ) / 36 := by ring
    have e4 : s * (e' * S τ) / 36 = e' * s * S τ / 36 := by ring
    rw [e2, polar_add_int_mul_two_pi, e3, e4]

/-- Outside the image of the standard ball under the chart about the circle, a band lies in
every band whose field of directions agrees with its own, up to a sign, over the part of the
circle outside the chart. -/
theorem bandSet_ringBand_diff_subset {C S C' S' : ℝ → ℝ} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hper : ∀ s, C (s + 1) = e * C s ∧ S (s + 1) = e * S s) (hsq : ∀ s, C s ^ 2 + S s ^ 2 = 1)
    (heq : ∀ τ : ℝ, 3 < |4 * Real.pi * (τ - round τ)| →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ C τ = a * C' τ ∧ S τ = a * S' τ) :
    bandSet (fun _ : Fin 1 => ringBand C S) \ unlinkChart 0 '' standardBall ⊆
      bandSet (fun _ : Fin 1 => ringBand C' S') \ unlinkChart 0 '' standardBall := by
  rintro x ⟨⟨j, σ, s, hs, rfl⟩, hxn⟩
  refine ⟨?_, hxn⟩
  by_cases hσ : |4 * Real.pi * (σ / (2 * Real.pi) - round (σ / (2 * Real.pi)))| ≤ 3
  · exact absurd (ringBand_mem_image_unlinkChart he hper hsq hσ hs) hxn
  · obtain ⟨a, ha, e1, e2⟩ := heq _ (not_le.1 hσ)
    refine ⟨j, σ, a * s, ?_, ?_⟩
    · rcases ha with rfl | rfl
      · rwa [one_mul]
      · rwa [neg_one_mul, abs_neg]
    · change ringBand C' S' (σ, a * s) = ringBand C S (σ, s)
      refine (ringBand_congr ?_ ?_).symm
      · rw [e1]
        ring
      · rw [e2]
        ring

/-- The field of directions of the half-twisted band: it turns by the angle `π twistStair`, half
the angle of the band of the framing relation. -/
theorem halfStair_add_one (s : ℝ) :
    Real.cos (Real.pi * twistStair (s + 1)) = -1 * Real.cos (Real.pi * twistStair s) ∧
      Real.sin (Real.pi * twistStair (s + 1)) = -1 * Real.sin (Real.pi * twistStair s) := by
  rw [twistStair_add_one, mul_add, mul_one, Real.cos_add_pi, Real.sin_add_pi]
  exact ⟨by ring, by ring⟩

/-- Over the part of the circle covered by the chart, the staircase is half the angle of the
twisted strip. -/
theorem pi_mul_twistStair {x : ℝ} (hx : |x| ≤ 3) :
    Real.pi * twistStair (x / (4 * Real.pi)) = twistAngle x / 2 := by
  have hpi := Real.pi_gt_three
  have h1 : |x / (4 * Real.pi)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), div_le_iff₀ (by positivity)]
    linarith
  have h2 := two_pi_mul_twistStep (x / (4 * Real.pi))
  have h3 : 4 * Real.pi * (x / (4 * Real.pi)) = x := by
    field_simp
  rw [h3] at h2
  rw [twistStair_eq_twistStep h1, ← h2]
  ring

/-- **A flat annulus and its half twist.**  In `ℝ³` there are an annulus `b` and a Möbius band
`b'` about the unit circle, and an oriented coordinate ball `φ`, such that the two bands coincide
outside the image of the standard ball, inside it the annulus is the image of the flat strip,
run through lengthwise, and the Möbius band is the image of the strip along the first coordinate
axis which makes half a right-handed turn, by half the angle of the twisted strip. -/
theorem exists_halfTwist :
    ∃ (b b' : Fin 1 → ℝ × ℝ → E3) (φ : E3 → E3),
      IsTwistedBandFamily 𝓘(ℝ, E3) b ∧ IsTwistedBandFamily 𝓘(ℝ, E3) b' ∧
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧ IsCrossStrip b φ flatStrip ∧
      bandSet b ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
      bandSet b' ∩ φ '' standardBall =
        φ '' ((fun p : ℝ × ℝ => (!₂[p.1, p.2 / 4 * Real.cos (twistAngle p.1 / 2),
          p.2 / 4 * Real.sin (twistAngle p.1 / 2)] : E3)) '' stripDomain ∩ standardBall) ∧
      bandSet b \ φ '' standardBall = bandSet b' \ φ '' standardBall := by
  have hpi := Real.pi_gt_three
  have hper : ∀ s : ℝ, (fun _ : ℝ => (1 : ℝ)) (s + 1) = 1 * (fun _ : ℝ => (1 : ℝ)) s ∧
      (fun _ : ℝ => (0 : ℝ)) (s + 1) = 1 * (fun _ : ℝ => (0 : ℝ)) s := fun s => by simp
  have hsq : ∀ s : ℝ, (fun _ : ℝ => (1 : ℝ)) s ^ 2 + (fun _ : ℝ => (0 : ℝ)) s ^ 2 = 1 :=
    fun s => by norm_num
  have hC' : ContDiff ℝ ∞ fun s : ℝ => Real.cos (Real.pi * twistStair s) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_twistStair)
  have hS' : ContDiff ℝ ∞ fun s : ℝ => Real.sin (Real.pi * twistStair s) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_twistStair)
  have hsq' : ∀ s : ℝ, (fun s : ℝ => Real.cos (Real.pi * twistStair s)) s ^ 2 +
      (fun s : ℝ => Real.sin (Real.pi * twistStair s)) s ^ 2 = 1 :=
    fun s => Real.cos_sq_add_sin_sq _
  have heq : ∀ τ : ℝ, 3 < |4 * Real.pi * (τ - round τ)| →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ (1 : ℝ) = a * Real.cos (Real.pi * twistStair τ) ∧
        (0 : ℝ) = a * Real.sin (Real.pi * twistStair τ) := by
    intro τ hτ
    have h1 : 1 / (4 * Real.pi) ≤ |τ - round τ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)] at hτ
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨m, hm⟩ := exists_twistStair_eq_int h1
    rw [hm, mul_comm Real.pi, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    rcases Int.even_or_odd m with h | h
    · exact ⟨1, Or.inl rfl, by rw [h.neg_one_zpow, mul_one], by rw [mul_zero]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h.neg_one_zpow]; norm_num, by rw [mul_zero]⟩
  refine ⟨fun _ => ringBand (fun _ => 1) fun _ => 0,
    fun _ => ringBand (fun s => Real.cos (Real.pi * twistStair s))
      fun s => Real.sin (Real.pi * twistStair s), unlinkChart 0,
    isTwistedBandFamily_ringBand contDiff_const contDiff_const (Or.inl rfl) hper hsq,
    isTwistedBandFamily_ringBand hC' hS' (Or.inr rfl) halfStair_add_one hsq',
    isOrientedBall_unlinkChart 0,
    ⟨0, 0, 1 / 2, 1, by norm_num, abs_one, fun t _ s _ => ?_⟩, ?_, ?_, ?_⟩
  · show ringBand (fun _ => 1) (fun _ => 0) (0 + 1 / 2 * t, 1 * s) =
      unlinkChart 0 (flatStrip (t, s))
    rw [ringBand_eq]
    congr 1
    ext k
    fin_cases k <;> simp [flatStrip]
  · ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨s, hs, e1, e2⟩ := (unlinkChart_mem_bandSet_iff (Or.inl rfl) hper q).1 hx
      refine ⟨q, ⟨⟨(q 0, s), hs, ?_⟩, hq⟩, rfl⟩
      ext k
      fin_cases k <;> simp [flatStrip, e1, e2]
    · rintro ⟨q, ⟨⟨⟨t, s⟩, hs, rfl⟩, hq⟩, rfl⟩
      refine ⟨(unlinkChart_mem_bandSet_iff (Or.inl rfl) hper _).2 ⟨s, hs, ?_, ?_⟩, _, hq, rfl⟩
      · simp [flatStrip]
      · simp [flatStrip]
  · ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨s, hs, e1, e2⟩ :=
        (unlinkChart_mem_bandSet_iff (Or.inr rfl) halfStair_add_one q).1 hx
      rw [pi_mul_twistStair (hq 0)] at e1 e2
      refine ⟨q, ⟨⟨(q 0, s), hs, ?_⟩, hq⟩, rfl⟩
      ext k
      fin_cases k <;> simp [e1, e2]
    · rintro ⟨q, ⟨⟨⟨t, s⟩, hs, rfl⟩, hq⟩, rfl⟩
      have ht : |t| ≤ 3 := by simpa using hq 0
      refine ⟨(unlinkChart_mem_bandSet_iff (Or.inr rfl) halfStair_add_one _).2
        ⟨s, hs, ?_, ?_⟩, _, hq, rfl⟩
      · simp [pi_mul_twistStair ht]
      · simp [pi_mul_twistStair ht]
  · refine Subset.antisymm (bandSet_ringBand_diff_subset (Or.inl rfl) hper hsq heq)
      (bandSet_ringBand_diff_subset (Or.inr rfl) halfStair_add_one hsq' fun τ hτ => ?_)
    obtain ⟨a, ha, e1, e2⟩ := heq τ hτ
    refine ⟨a, ha, ?_, ?_⟩
    · have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
      linear_combination (-a) * e1 - Real.cos (Real.pi * twistStair τ) * haa
    · have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
      linear_combination (-a) * e2 - Real.sin (Real.pi * twistStair τ) * haa

end MoebiusTwist

end Skein
