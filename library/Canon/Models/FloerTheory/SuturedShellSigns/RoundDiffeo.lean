/-
Lemmas only: a diffeomorphism of the annulus that rounds the circles of the crossed diagram.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Sutured.Models.ShellCircles
import Canon.Sutured.Models.ShellEquator
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Rounding the crossed circles

In the coordinates `u = log |w|`, `c = cos θ` of the annulus the circles of the crossed diagram are
`u = ± c`, and `sinh u = ± c` are the round circles `|w ∓ 1| = √2`.  Along each ray we move `u` to
`u + shift u c`, which is `arsinh u` on the crossed circles and `u` near `± 1` and near the ends.
This is a diffeomorphism of the annulus that preserves the orientation.

## Main results

* `FloerTheory.SuturedShellSigns.exists_roundDiffeo`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Complex Sutured.Shell
open Real (smoothTransition arsinh)

noncomputable section

namespace FloerTheory.SuturedShellSigns

namespace Round

/-- One near the middle, where the circles are; zero near the ends. -/
def middle (u : ℝ) : ℝ := smoothTransition (5 - u ^ 2)

/-- One in a band of width `ε` around the unit circle, zero outside a wider one. -/
def band (ε u : ℝ) : ℝ := smoothTransition (2 - u ^ 2 / ε ^ 2)

/-- One where the cosine is far from zero, zero near `± i`. -/
def farSide (c : ℝ) : ℝ := smoothTransition (4 * c ^ 2 - 1)

/-- The change of the logarithm of the radius. -/
def shift (ε u c : ℝ) : ℝ := (arsinh u - u) * (middle u * (1 - band ε u * farSide c))

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x < 0) : deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
  rw [h.deriv_eq, deriv_const]

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt

/-- `u - arsinh u` has the sign of `u`. -/
theorem sub_arsinh_mul_nonneg (u : ℝ) : 0 ≤ (u - arsinh u) * u := by
  have hm : Monotone fun t : ℝ => t - arsinh t := monotone_of_hasDerivAt_nonneg
    (f' := fun t => 1 - (√(1 + t ^ 2))⁻¹)
    (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arsinh t)) fun t => by
      have : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg t))
      simpa using inv_le_one_of_one_le₀ this
  rcases le_total 0 u with h | h <;> have := hm h <;> simp at this
  · exact mul_nonneg (sub_nonneg.2 this) h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 this) h

/-- **The width of the band**, so small that the derivative of `u + shift` stays positive. -/
theorem exists_width : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ u x : ℝ, u ^ 2 ≤ 2 * ε ^ 2 → x ∈ Icc 0 2 →
    (u - arsinh u) * u * (2 * deriv smoothTransition x / ε ^ 2) ≤ 1 / 4 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  set η : ℝ := 1 / (16 * (|C| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h0 : HasDerivAt (fun t : ℝ => t - arsinh t) 0 0 := by
    simpa [Pi.sub_def] using (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_arsinh 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h0.isLittleO.bound hη0)
  refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun u x hu hx => ?_⟩
  set ε := min (δ / 2) (1 / 4)
  have hε : 0 < ε := by positivity
  have hud : dist u 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hδ.le
    nlinarith [min_le_left (δ / 2) (1 / 4 : ℝ)]
  have h1 := hball hud
  simp only [sub_zero, Real.norm_eq_abs, Real.arsinh_zero, smul_zero] at h1
  have h2 : (u - arsinh u) * u ≤ η * (2 * ε ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg u), sq_abs u,
      mul_le_mul_of_nonneg_left hu hη0.le]
  have h3 : deriv smoothTransition x ≤ |C| + 1 :=
    (le_abs_self _).trans (((hC x hx).trans (le_abs_self C)).trans (le_add_of_nonneg_right
      zero_le_one))
  calc (u - arsinh u) * u * (2 * deriv smoothTransition x / ε ^ 2)
      ≤ η * (2 * ε ^ 2) * (2 * (|C| + 1) / ε ^ 2) :=
        mul_le_mul h2 (by gcongr) (by have := deriv_smoothTransition_nonneg x; positivity)
          (by positivity)
    _ = 1 / 4 := by
      rw [hη]
      field_simp
      ring

variable {ε : ℝ}

/-- The derivative of the new logarithm of the radius is positive. -/
theorem exists_hasDerivAt_shift (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hw : ∀ u x : ℝ, u ^ 2 ≤ 2 * ε ^ 2 → x ∈ Icc 0 2 →
      (u - arsinh u) * u * (2 * deriv smoothTransition x / ε ^ 2) ≤ 1 / 4) (u c : ℝ) :
    ∃ d, HasDerivAt (fun t => shift ε t c) d u ∧ 0 < 1 + d := by
  have hm : HasDerivAt middle (deriv smoothTransition (5 - u ^ 2) * -(2 * u)) u := by
    have h := ((hasDerivAt_pow 2 u).const_sub 5)
    unfold middle
    simpa [Function.comp_def] using (hasDerivAt_smoothTransition (5 - u ^ 2)).comp u h
  have hb : HasDerivAt (band ε)
      (deriv smoothTransition (2 - u ^ 2 / ε ^ 2) * -(2 * u / ε ^ 2)) u := by
    have h := ((hasDerivAt_pow 2 u).div_const (ε ^ 2)).const_sub 2
    unfold band
    simpa [Function.comp_def] using (hasDerivAt_smoothTransition (2 - u ^ 2 / ε ^ 2)).comp u h
  refine ⟨_, ((Real.hasDerivAt_arsinh u).sub (hasDerivAt_id u)).mul
    (hm.mul ((hb.mul_const (farSide c)).const_sub 1)), ?_⟩
  have hσ : middle u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρ : band ε u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ : farSide c ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set k := 1 - band ε u * farSide c
  have hk : k ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hρ.1, hρ.2, hτ.1, hτ.2], by nlinarith [mul_nonneg hρ.1 hτ.1]⟩
  set a := (√(1 + u ^ 2))⁻¹
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg u)))
  have hP := sub_arsinh_mul_nonneg u
  set S := deriv smoothTransition (5 - u ^ 2)
  set R := deriv smoothTransition (2 - u ^ 2 / ε ^ 2)
  have hS : 0 ≤ S := deriv_smoothTransition_nonneg _
  have e : 1 + ((a - 1) * (middle u * k) + (arsinh u - u) *
      (S * -(2 * u) * k + middle u * -(R * -(2 * u / ε ^ 2) * farSide c))) =
      (1 - (1 - a) * (middle u * k)) + 2 * S * k * ((u - arsinh u) * u) -
        middle u * farSide c * ((u - arsinh u) * u * (2 * R / ε ^ 2)) := by ring
  simp only [Pi.sub_apply, id_eq]
  rw [e]
  have h1 : a ≤ 1 - (1 - a) * (middle u * k) := by
    nlinarith [mul_le_one₀ hσ.2 hk.1 hk.2]
  have h2 : 0 ≤ 2 * S * k * ((u - arsinh u) * u) := by have := hk.1; positivity
  rcases lt_or_ge (2 * ε ^ 2) (u ^ 2) with hu | hu
  · have hR : R = 0 := deriv_smoothTransition_eq_zero (by
      rw [sub_neg, lt_div_iff₀ (by positivity)]
      linarith)
    rw [hR]
    simp only [mul_zero, zero_div, sub_zero]
    linarith
  · have h3 := hw u (2 - u ^ 2 / ε ^ 2) hu ⟨by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith, sub_le_self _ (by positivity)⟩
    have ha2 : 1 / 2 ≤ a := by
      rw [one_div, inv_le_inv₀ two_pos (Real.sqrt_pos.2 (by positivity)), Real.sqrt_le_left
        zero_le_two]
      nlinarith
    have hR : 0 ≤ (u - arsinh u) * u * (2 * R / ε ^ 2) :=
      mul_nonneg hP (by have := deriv_smoothTransition_nonneg (2 - u ^ 2 / ε ^ 2); positivity)
    nlinarith [mul_le_one₀ hσ.2 hτ.1 hτ.2, mul_nonneg hσ.1 hτ.1]

/-- Far from the middle nothing moves. -/
theorem shift_eq_zero_of_le {u : ℝ} (c : ℝ) (hu : 5 ≤ u ^ 2) : shift ε u c = 0 := by
  simp [shift, middle, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hu)]

/-- Near `± 1` nothing moves. -/
theorem shift_eq_zero_of_band (hε : 0 < ε) {u c : ℝ} (hu : u ^ 2 ≤ ε ^ 2)
    (hc : 1 / 2 ≤ c ^ 2) : shift ε u c = 0 := by
  have h1 : band ε u = 1 := Real.smoothTransition.one_of_one_le (by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith)
  have h2 : farSide c = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [shift, h1, h2]

/-- On the crossed circles the new logarithm is `arsinh`. -/
theorem shift_self (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {u c : ℝ} (h : |u| = |c|) (hc : |c| ≤ 1) :
    shift ε u c = arsinh u - u := by
  have hu : u ^ 2 = c ^ 2 := by rw [← sq_abs, h, sq_abs]
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg c) hc
  have h1 : middle u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : band ε u * farSide c = 0 := by
    rcases le_or_gt (4 * c ^ 2) 1 with h | h
    · rw [farSide, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [band, Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith
  simp [shift, h1, h2]

/-- The circles about `± 1` of radius `√2` in the coordinates `u`, `c`. -/
theorem normSq_sub_eq_two_iff {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    Complex.normSq (w - a) = 2 ↔ logRadius w = arsinh (a * cosArg w) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have e : Complex.normSq (w - a) - 2 =
      2 * ‖w‖ * (Real.sinh (logRadius w) - a * cosArg w) := by
    rw [Complex.normSq_apply, Real.sinh_eq, logRadius, Real.exp_neg, Real.exp_log hr, cosArg]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    field_simp
    rcases ha with rfl | rfl <;> linear_combination (-1 : ℝ) * hn
  conv_rhs => rw [← Real.sinh_inj, Real.sinh_arsinh]
  rw [← sub_eq_zero, e]
  simp [hr.ne', sub_eq_zero]

end Round

open Round

/-- **The rounding diffeomorphism.**  There is an orientation-preserving diffeomorphism of the
annulus that keeps the rays, takes `u = ± cos θ` to `sinh u = ± cos θ` and is the identity near
`± 1` and near the ends. -/
theorem exists_roundDiffeo : ∃ (ε : ℝ) (Φ : Equator ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Equator),
    0 < ε ∧ ε ≤ 1 / 4 ∧
    (∀ w : Equator, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w : ℂ →L[ℝ] ℂ).det) ∧
    (∀ w : Equator, cosArg (Φ w : ℂ) = cosArg (w : ℂ)) ∧
    (∀ (w : Equator) (a : ℝ), a = 1 ∨ a = -1 → (logRadius (w : ℂ) = a * cosArg (w : ℂ) ↔
      Complex.normSq ((Φ w : ℂ) - a) = 2)) ∧
    ∀ w : Equator, (5 ≤ logRadius (w : ℂ) ^ 2 ∨
      logRadius (w : ℂ) ^ 2 ≤ ε ^ 2 ∧ 1 / 2 ≤ cosArg (w : ℂ) ^ 2) → Φ w = w := by
  obtain ⟨ε, hε, hε4, hw⟩ := exists_width
  set D : ℂ → ℝ := fun w => shift ε (logRadius w) (cosArg w) with hD
  set f : ℂ → ℂ := fun w => (Real.exp (D w) : ℂ) * w with hf
  set F : Equator → Equator := fun w => ⟨f w,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') w.ne_zero⟩
  have hsh : ∀ n : ℕ∞, ContDiff ℝ n fun p : ℝ × ℝ => shift ε p.1 p.2 := fun n => by
    unfold shift middle band farSide
    have := @Real.contDiff_arsinh n
    fun_prop
  have hDs : ContDiffOn ℝ ∞ D {0}ᶜ := fun w hw0 => by
    have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) w := contDiffAt_norm ℝ hw0
    have hn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    exact ((hsh ⊤).contDiffAt.comp w ((hn.log hn0).prodMk
      (Complex.reCLM.contDiff.contDiffAt.div hn hn0))).contDiffWithinAt
  have hfs : ContDiffOn ℝ ∞ f {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hDs)).mul
      contDiffOn_id
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := fun w => by
    refine (ContMDiffAt.subtypeVal_comp_iff equatorOpens F w).1 ?_
    exact ((hfs.contDiffAt (isOpen_compl_singleton.mem_nhds w.ne_zero)).contMDiffAt).comp w
      contMDiff_subtype_val.contMDiffAt
  have hu : ∀ w : Equator, logRadius (F w : ℂ) = D w + logRadius (w : ℂ) := fun w => by
    show logRadius ((Real.exp (D w) : ℂ) * w) = _
    rw [logRadius_smul (Real.exp_pos _) w.ne_zero, Real.log_exp]
  have hc : ∀ w : Equator, cosArg (F w : ℂ) = cosArg (w : ℂ) := fun w =>
    cosArg_smul (Real.exp_pos _) _
  have hmono : ∀ c : ℝ, StrictMono fun t => t + shift ε t c := fun c => by
    choose d hd hd0 using fun t => exists_hasDerivAt_shift hε hε4 hw t c
    exact strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id t).add (hd t)) hd0
  have hinj : Function.Injective F := fun v w h => by
    have e1 : cosArg (v : ℂ) = cosArg (w : ℂ) := by rw [← hc v, h, hc w]
    have e2 : logRadius (v : ℂ) = logRadius (w : ℂ) := (hmono (cosArg (v : ℂ))).injective (by
      have := congrArg (fun q : Equator => logRadius (q : ℂ)) h
      simp only [hu, hD, e1] at this ⊢
      linarith)
    have e3 : D v = D w := by simp only [hD, e1, e2]
    have := congrArg (fun q : Equator => (q : ℂ)) h
    simp only [F, hf, e3] at this
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') this)
  have hsurj : Function.Surjective F := fun z => by
    set c := cosArg (z : ℂ)
    set L := logRadius (z : ℂ)
    have hcont : Continuous fun t => t + shift ε t c :=
      continuous_id.add ((hsh 0).continuous.comp (continuous_id.prodMk continuous_const))
    have hlim : ∀ t : ℝ, 5 ≤ t ^ 2 → t + shift ε t c = t := fun t ht => by
      rw [shift_eq_zero_of_le c ht, add_zero]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -(|L| + 3)) (b := |L| + 3)
      (by linarith [abs_nonneg L]) hcont.continuousOn (show L ∈ Icc _ _ by
        rw [hlim _ (by nlinarith [abs_nonneg L]), hlim _ (by nlinarith [abs_nonneg L])]
        exact ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩)
    refine ⟨⟨(Real.exp (t - L) : ℂ) * z,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') z.ne_zero⟩, Subtype.ext ?_⟩
    have hD' : D ((Real.exp (t - L) : ℂ) * z) = shift ε t c := by
      simp only [hD]
      rw [cosArg_smul (Real.exp_pos _), logRadius_smul (Real.exp_pos _) z.ne_zero, Real.log_exp,
        sub_add_cancel]
    show (Real.exp (D ((Real.exp (t - L) : ℂ) * z)) : ℂ) * ((Real.exp (t - L) : ℂ) * z) = z
    rw [hD', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show shift ε t c + (t - L) = 0 by linarith]
    simp
  -- the differential: radially it stretches by `1 + d`
  have hmf : ∀ w : Equator, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F w = fderiv ℝ f w := fun w => by
    have h1 := mfderiv_comp w ((contMDiff_subtype_val (n := ∞) (F w)).mdifferentiableAt (by simp))
      ((hsm w).mdifferentiableAt (by simp))
    rw [FarFloer.Sutured.mfderiv_opens_val] at h1
    rw [← mfderiv_eq_fderiv, ← FarFloer.Sutured.mfderiv_comp_opens_val equatorOpens f w]
    exact h1.symm.trans rfl
  have hdet : ∀ w : Equator, 0 < (fderiv ℝ f (w : ℂ)).det := fun w => by
    have hDd := ((hDs.contDiffAt (isOpen_compl_singleton.mem_nhds w.ne_zero)).differentiableAt
      (by simp)).hasFDerivAt
    set Ld := fderiv ℝ D (w : ℂ)
    obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_shift hε hε4 hw (logRadius (w : ℂ)) (cosArg (w : ℂ))
    have hrad : Ld w = d := by
      have hcur : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ) * w) (w : ℂ) 0 := by
        simpa using ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const (w : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => D ((Real.exp t : ℂ) * w)) (Ld w) 0 :=
        hDd.comp_hasDerivAt_of_eq (0 : ℝ) hcur (by simp)
      have h2 : HasDerivAt (fun t : ℝ => D ((Real.exp t : ℂ) * w)) d 0 := by
        have h3 : HasDerivAt
            (fun t : ℝ => shift ε (logRadius (w : ℂ) + t) (cosArg (w : ℂ))) d 0 := by
          have hd' : HasDerivAt (fun t => shift ε t (cosArg (w : ℂ))) d
              (logRadius (w : ℂ) + 0) := by simpa using hd
          exact hd'.comp_const_add (logRadius (w : ℂ)) 0
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [hD]
        rw [cosArg_smul (Real.exp_pos t), logRadius_smul (Real.exp_pos t) w.ne_zero, Real.log_exp,
          add_comm]
      exact h1.unique h2
    have hfd : HasFDerivAt f (Real.exp (D w) •
        (ContinuousLinearMap.id ℝ ℂ + Ld.smulRight (w : ℂ))) (w : ℂ) := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp (w : ℂ) hDd.exp).mul
        (hasFDerivAt_id _)).congr_fderiv ?_
      ext1 v
      simp [Complex.real_smul]
      ring
    have hw' : (w : ℂ).re • (1 : ℂ) + (w : ℂ).im • Complex.I = w := by
      simp [Complex.real_smul]
    have hdec : d = (w : ℂ).re * Ld 1 + (w : ℂ).im * Ld Complex.I := by
      have h := congrArg Ld hw'
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hrad] at h
      exact h.symm
    rw [hfd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI, Complex.real_smul, Complex.exp_ofReal_re]
    rw [hdec] at hd0
    nlinarith [mul_pos (pow_pos (Real.exp_pos (D w)) 2) hd0]
  have hbd : ∀ w : Equator, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F w) := fun w => by
    rw [hmf]
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ f (w : ℂ) : ℂ →ₗ[ℝ] ℂ) (hdet w).ne').bijective
  obtain ⟨Φ, hΦ⟩ :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hsm ⟨hinj, hsurj⟩ hbd
  refine ⟨ε, Φ, hε, hε4, fun w => ?_, fun w => ?_, fun w a ha => ?_, fun w h => ?_⟩ <;> rw [hΦ]
  · rw [hmf]
    exact hdet w
  · exact hc w
  · rw [normSq_sub_eq_two_iff (F w).ne_zero ha, hc, hu]
    set c := cosArg (w : ℂ)
    have habs : |a * c| = |c| := by rcases ha with rfl | rfl <;> simp
    have hac : a * c + shift ε (a * c) c = arsinh (a * c) := by
      rw [shift_self hε hε4 habs (abs_cosArg_le _)]
      ring
    rw [← hac, ← (hmono c).injective.eq_iff (a := logRadius (w : ℂ))]
    simp only [hD]
    constructor <;> intro h <;> linarith
  · have h0 : D w = 0 := h.elim (shift_eq_zero_of_le _) fun h => shift_eq_zero_of_band hε h.1 h.2
    exact Subtype.ext (by simp [F, hf, h0])

end FloerTheory.SuturedShellSigns
