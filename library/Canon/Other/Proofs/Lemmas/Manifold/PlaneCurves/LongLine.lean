import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.PoleLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Long lines in the plane are unknotted

A smooth embedded line in the plane that is the real axis far out is the image of the axis,
parameter by parameter, under a motion of the plane with compact support. For the proof the line
is closed through a pole to a loop, an isotopy of which is made still near the pole and opened
again.
-/

noncomputable section

open Complex Set Filter Function
open scoped Real Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- Periodic curves near a loop with their velocities are loops. -/
lemma IsLoop.exists_pos_isLoop {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ ε > 0, ∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → Periodic V 1 →
      (∀ t, ‖V t - c t‖ ≤ ε ∧ ‖deriv V t - deriv c t‖ ≤ ε) → IsLoop V := by
  obtain ⟨m, hm, L, hmv, -, -⟩ := h.exists_velocity_bounds
  obtain ⟨ε, hε, hstab⟩ := exists_pos_forall_injective (W := ℂ) (C := fun _ : Fin 1 => c)
    (w := fun _ => 0) (Γ := ⊥) (by simp) (r := 1) one_pos
    (fun g hg _ => AddSubgroup.mem_bot.1 hg) (fun _ => h.contDiff.of_le (by simp))
    (fun _ => AddSubgroup.zero_mem _) (fun _ t => by simpa using h.periodic t)
    (fun _ => h.deriv_ne) (fun i j s t e => ⟨Subsingleton.elim _ _, by
      obtain ⟨k, hk⟩ := h.inj s t (sub_eq_zero.1 (AddSubgroup.mem_bot.1 e)).symm
      exact ⟨k, hk⟩⟩)
  refine ⟨min ε (m / 2), lt_min hε (half_pos hm), fun V hV hp hclose => ⟨hV, hp, fun s t e => ?_,
    fun t e => ?_⟩⟩
  · exact (hstab (fun _ => V) (fun _ => hV.differentiable (by simp))
      (fun _ x => by simpa using hp x) (fun _ x => ⟨(hclose x).1.trans (min_le_left _ _),
        (hclose x).2.trans (min_le_left _ _)⟩) 0 0 s t (by simp [e])).2
  · have h1 := (hclose t).2.trans (min_le_right _ _)
    rw [e, zero_sub, norm_neg] at h1
    linarith [hmv t]

/-- A cut-off that is one where `|sin (π θ)| ≤ ε` and zero where `2 ε ≤ |sin (π θ)|`. -/
def germCutoff (ε θ : ℝ) : ℝ := Real.smoothTransition (2 - (Real.sin (π * θ) / ε) ^ 2)

lemma germCutoff_periodic (ε : ℝ) : Periodic (germCutoff ε) 1 := fun θ => by
  simp only [germCutoff, mul_add, mul_one, Real.sin_add_pi, neg_div, neg_sq]

lemma germCutoff_of_le {ε θ : ℝ} (hε : 0 < ε) (h : |Real.sin (π * θ)| ≤ ε) :
    germCutoff ε θ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : |Real.sin (π * θ) / ε| ≤ 1 := by
    rwa [abs_div, abs_of_pos hε, div_le_one hε]
  nlinarith [sq_abs (Real.sin (π * θ) / ε), abs_nonneg (Real.sin (π * θ) / ε)]

lemma germCutoff_of_ge {ε θ : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ |Real.sin (π * θ)|) :
    germCutoff ε θ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ |Real.sin (π * θ) / ε| := by
    rwa [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  nlinarith [sq_abs (Real.sin (π * θ) / ε)]

lemma contDiff_germCutoff (ε : ℝ) : ContDiff ℝ ∞ (germCutoff ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const ε).pow 2))

/-- The slope of the cut-off is of order `1 / ε`. -/
lemma exists_bound_deriv_germCutoff :
    ∃ B, 0 ≤ B ∧ ∀ ε θ, 0 < ε → |deriv (germCutoff ε) θ| ≤ B / ε := by
  have hbeta : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hbeta.continuous_deriv (by simp)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  refine ⟨B * (4 * π), by positivity, fun ε θ hε => ?_⟩
  rcases lt_or_ge |Real.sin (π * θ)| (2 * ε) with h | h
  · have hz : |Real.sin (π * θ) / ε| ≤ 2 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]; exact h.le
    have hd : HasDerivAt (germCutoff ε)
        (deriv Real.smoothTransition (2 - (Real.sin (π * θ) / ε) ^ 2) *
          -((2 : ℕ) * (Real.sin (π * θ) / ε) ^ (2 - 1) * (Real.cos (π * θ) * π / ε))) θ := by
      have hs : HasDerivAt (fun x => Real.sin (π * x)) (Real.cos (π * θ) * π) θ := by
        simpa [comp_def] using
          (Real.hasDerivAt_sin (π * θ)).comp θ ((hasDerivAt_id θ).const_mul π)
      exact ((hbeta.differentiable (by simp) _).hasDerivAt.comp θ
        (((hs.div_const ε).pow 2).const_sub 2))
    rw [hd.deriv, abs_mul, mul_div_assoc B]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hB0
    · refine hB _ ⟨?_, ?_⟩ <;>
        nlinarith [sq_abs (Real.sin (π * θ) / ε), abs_nonneg (Real.sin (π * θ) / ε),
          sq_nonneg (Real.sin (π * θ) / ε)]
    · rw [abs_neg, abs_mul, abs_mul]
      norm_num
      rw [abs_div (Real.cos (π * θ) * π), abs_mul, abs_of_pos Real.pi_pos]
      rw [abs_div, abs_of_pos hε]
      calc 2 * (|Real.sin (π * θ)| / ε) * (|Real.cos (π * θ)| * π / ε)
          ≤ 2 * 2 * (1 * π / ε) := by
            gcongr
            · rw [div_le_iff₀ hε]; exact h.le
            · exact Real.abs_cos_le_one _
        _ = 4 * π / ε := by ring
  · have hev : germCutoff ε =ᶠ[𝓝 θ] fun _ => 0 := by
      have hs : √2 * ε < |Real.sin (π * θ)| := lt_of_lt_of_le
        (mul_lt_mul_of_pos_right (by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
          exact Real.sqrt_lt_sqrt (by positivity) (by
            rw [show (√4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
            norm_num)) hε) h
      have hc : Continuous fun x : ℝ => |Real.sin (π * x)| := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hs)] with x hx
      refine Real.smoothTransition.zero_of_nonpos ?_
      have h1 : √2 ≤ |Real.sin (π * x) / ε| := by
        rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]; exact hx.le
      nlinarith [sq_abs (Real.sin (π * x) / ε), Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg 2]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    positivity

lemma hasDerivAt_poleCircle_zero : HasDerivAt poleCircle π 0 := by
  have h : HasDerivAt (fun θ : ℝ => (Real.sin (π * θ) : ℂ) * Complex.exp (-(π * θ : ℝ) * I))
      ((Real.cos (π * 0) * (π * 1) : ℝ) * Complex.exp (-(π * (0 : ℝ) : ℝ) * I) +
        (Real.sin (π * 0) : ℂ) * (Complex.exp (-(π * (0 : ℝ) : ℝ) * I) *
          (-((π * 1 : ℝ) : ℂ) * I))) 0 :=
    (((Real.hasDerivAt_sin (π * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul π)).ofReal_comp).mul
      ((((hasDerivAt_id (0 : ℝ)).const_mul π).ofReal_comp.neg.mul_const I).cexp)
  exact h.congr_deriv (by simp)

/-- A smooth family has smooth velocities along its members. -/
lemma hasDerivAt_slice {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) (s θ : ℝ) :
    HasDerivAt (f s) (fderiv ℝ (uncurry f) (s, θ) ((0 : ℝ), (1 : ℝ))) θ :=
  (hf.differentiable (by simp) (s, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))

lemma contDiff_slice {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (uncurry f) q ((0 : ℝ), (1 : ℝ)) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The curves near some member of a smooth family of loops over a compact time interval are loops,
with one bound for all members. -/
lemma exists_pos_isLoop_near_family {P : ℝ → ℝ → ℂ} (hP : ContDiff ℝ ∞ (uncurry P))
    (hl : ∀ s, IsLoop (P s)) :
    ∃ e > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → Periodic V 1 →
      (∀ θ, ‖V θ - P s θ‖ ≤ e ∧ ‖deriv V θ - deriv (P s) θ‖ ≤ e) → IsLoop V := by
  have hd : ∀ s θ, deriv (P s) θ = fderiv ℝ (uncurry P) (s, θ) ((0 : ℝ), (1 : ℝ)) :=
    fun s θ => (hasDerivAt_slice hP s θ).deriv
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ V : ℝ → ℂ, ContDiff ℝ ∞ V →
      Periodic V 1 → (∀ θ, ‖V θ - P s θ‖ ≤ e ∧ ‖deriv V θ - deriv (P s) θ‖ ≤ e) → IsLoop V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ _ => ?_
    obtain ⟨r, hr, hnear⟩ := (hl s₀).exists_pos_isLoop
    have hev₀ : ∀ᶠ s in 𝓝 s₀, ∀ θ ∈ Icc (0 : ℝ) 1,
        ‖P s θ - P s₀ θ‖ < r / 2 ∧ ‖deriv (P s) θ - deriv (P s₀) θ‖ < r / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
      have h0 : Continuous fun q : ℝ × ℝ => P q.1 q.2 := hP.continuous
      have h1 : Continuous fun q : ℝ × ℝ => deriv (P q.1) q.2 := by
        simp only [hd]; exact (contDiff_slice hP).continuous
      refine (ContinuousAt.eventually_lt ?_ continuousAt_const ?_).and
        (ContinuousAt.eventually_lt ?_ continuousAt_const ?_)
      · exact (h0.sub (h0.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
      · show ‖_ - _‖ < r / 2
        rw [sub_self, norm_zero]; exact half_pos hr
      · exact (h1.sub (h1.comp (continuous_const.prodMk continuous_snd))).norm.continuousAt
      · show ‖_ - _‖ < r / 2
        rw [sub_self, norm_zero]; exact half_pos hr
    filter_upwards [(eventually_lt_nhds (half_pos hr)).prod_nhds hev₀]
      with ⟨e, s⟩ ⟨he, hs⟩ V hV hVp hclose
    refine hnear V hV hVp fun θ => ?_
    have hfr := hs (Int.fract θ) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hp' : ∀ r', Periodic (deriv (P r')) 1 := fun r' y => by
      rw [← deriv_comp_add_const, show (fun x => P r' (x + 1)) = P r' from
        funext (hl r').periodic]
    have e1 : ∀ r', P r' (Int.fract θ) = P r' θ := fun r' => by
      have h := (hl r').periodic.sub_int_mul_eq ⌊θ⌋ (x := θ)
      rwa [mul_one] at h
    have e2 : ∀ r', deriv (P r') (Int.fract θ) = deriv (P r') θ := fun r' => by
      have h := (hp' r').sub_int_mul_eq ⌊θ⌋ (x := θ)
      rwa [mul_one] at h
    rw [e1, e1, e2, e2] at hfr
    obtain ⟨c1, c2⟩ := hclose θ
    exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ (P s θ) _).trans (by linarith [hfr.1]),
      (norm_sub_le_norm_sub_add_norm_sub _ (deriv (P s) θ) _).trans (by linarith [hfr.2])⟩
  obtain ⟨d, hd0, hd'⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨d / 2, half_pos hd0, hd' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd0)]; linarith)⟩

/-- Cut off near the integers, a curve that vanishes there to second order is small with its
velocity. -/
lemma exists_norm_germCutoff_smul_le :
    ∃ B, 0 ≤ B ∧ ∀ (Q QD QDD : ℝ → ℂ) (M : ℝ), 0 ≤ M → Periodic Q 1 →
      (∀ θ, HasDerivAt Q (QD θ) θ) → Q 0 = 0 → QD 0 = 0 →
      (∀ θ ∈ Icc (-1 : ℝ) 1, HasDerivAt QD (QDD θ) θ ∧ ‖QDD θ‖ ≤ M) →
      ∀ ε, 0 < ε → ε < 1 → ∀ θ, ‖germCutoff ε θ • Q θ‖ ≤ B * M * ε ∧
        ‖deriv (fun x => germCutoff ε x • Q x) θ‖ ≤ B * M * ε := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_germCutoff
  refine ⟨B + 1, by positivity, fun Q QD QDD M hM hQp hQD hQ0 hQD0 hQDD ε hε hε1 θ => ?_⟩
  have hd : HasDerivAt (fun x => germCutoff ε x • Q x)
      (germCutoff ε θ • QD θ + deriv (germCutoff ε) θ • Q θ) θ :=
    (((contDiff_germCutoff ε).differentiable (by simp) θ).hasDerivAt).smul (hQD θ)
  rw [hd.deriv]
  rcases le_or_gt (2 * ε) |Real.sin (π * θ)| with hge | hlt
  · have h1' : deriv (germCutoff ε) θ = 0 := by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
      rw [germCutoff_of_ge hε hge]; exact Real.smoothTransition.nonneg _
    simp only [germCutoff_of_ge hε hge, h1', zero_smul, add_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
  set x := θ - round θ
  have hx : |x| ≤ ε := by
    have hx2 : |π * x| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [abs_sub_round θ, Real.pi_pos]
    have h2 := Real.mul_abs_le_abs_sin hx2
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero,
      mul_sub, show π * (round θ : ℝ) = round θ * π by ring, Real.sin_sub_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h2
    linarith
  have hQx : Q θ = Q x := by simpa using (hQp.sub_int_mul_eq (round θ) (x := θ)).symm
  have hQDp : Periodic QD 1 := fun y =>
    (((hQD (y + 1)).comp_add_const y 1).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (hQp z).symm)).unique (hQD y)
  have hQDx : QD θ = QD x := by simpa using (hQDp.sub_int_mul_eq (round θ) (x := θ)).symm
  have hseg : ∀ y ∈ uIcc 0 x, |y| ≤ ε := fun y hy => by
    obtain ⟨a, b⟩ := abs_le.1 hx
    rcases mem_uIcc.1 hy with ⟨c, d⟩ | ⟨c, d⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hIcc : ∀ y ∈ uIcc 0 x, y ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    obtain ⟨a, b⟩ := abs_le.1 ((hseg y hy).trans hε1.le)
    exact ⟨a, b⟩
  have hQD1 : ∀ y ∈ uIcc 0 x, ‖QD y‖ ≤ M * ε := fun y hy => by
    have := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := QD) (f' := QDD)
      (fun z hz => (hQDD z (hIcc z hz)).1.hasDerivWithinAt)
      (fun z hz => (hQDD z (hIcc z hz)).2) left_mem_uIcc hy
    rw [hQD0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hseg y hy) hM)
  have hQ1 : ‖Q x‖ ≤ M * ε * ε := by
    have := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hQD z).hasDerivWithinAt) hQD1 left_mem_uIcc right_mem_uIcc
    rw [hQ0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have hc01 : |germCutoff ε θ| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ germCutoff ε θ from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, hQx]
    calc _ ≤ 1 * (M * ε * ε) := mul_le_mul hc01 hQ1 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (M * ε * 1) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hB0 (mul_nonneg hM hε.le)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hQx, hQDx]
    calc _ ≤ 1 * (M * ε) + B / ε * (M * ε * ε) := add_le_add
          (mul_le_mul hc01 (hQD1 x right_mem_uIcc) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hB ε θ hε) hQ1 (norm_nonneg _) (by positivity))
      _ = _ := by field_simp; ring

/-- An isotopy from the pole circle can be corrected so as to keep the velocity at the pole. -/
lemma exists_isotopy_fixed_velocity {C : ℝ → ℂ} (h : LoopIsotopic poleCircle C) {η : ℝ}
    (hη : 0 < η) (hC : ∀ θ, |Real.sin (π * θ)| < η → C θ = poleCircle θ) :
    ∃ P : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (uncurry P) ∧ (∀ s, IsLoop (P s)) ∧ P 0 = poleCircle ∧
      P 1 = C ∧ ∀ s, P s 0 = 0 ∧ HasDerivAt (P s) π 0 := by
  obtain ⟨Φ, hΦ, hl, h0, h1⟩ := h
  set D : ℝ → ℂ := fun s => fderiv ℝ (uncurry Φ) (s, 0) ((0 : ℝ), (1 : ℝ))
  have hD : ∀ s, HasDerivAt (Φ s) (D s) 0 := fun s => hasDerivAt_slice hΦ s 0
  have hD0 : ∀ s, D s ≠ 0 := fun s e => (hl s).deriv_ne 0 ((hD s).deriv.trans e)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set k : ℝ → ℂ := fun s => (π : ℂ) * (D s)⁻¹
  have hk : ContDiff ℝ ∞ k :=
    contDiff_const.mul (((contDiff_slice hΦ).comp (contDiff_id.prodMk contDiff_const)).inv hD0)
  refine ⟨fun s θ => -(k s * Φ s 0) + k s * Φ s θ,
    ((hk.comp contDiff_fst).mul (hΦ.comp (contDiff_fst.prodMk contDiff_const))).neg.add
      ((hk.comp contDiff_fst).mul hΦ),
    fun s => (hl s).add_mul _ (mul_ne_zero hπ (inv_ne_zero (hD0 s))), ?_, ?_,
    fun s => ⟨neg_add_cancel _, (((hD s).const_mul (k s)).const_add _).congr_deriv (by
      rw [mul_assoc, inv_mul_cancel₀ (hD0 s), mul_one])⟩⟩
  · funext θ
    have hk1 : k 0 = 1 := by
      simp only [k, ((hD 0).congr_of_eventuallyEq (by rw [h0])).unique hasDerivAt_poleCircle_zero,
        mul_inv_cancel₀ hπ]
    simp [hk1, h0, poleCircle]
  · funext θ
    have hev : Φ 1 =ᶠ[𝓝 0] poleCircle := by
      filter_upwards [((show Continuous fun y : ℝ => |Real.sin (π * y)| by fun_prop).tendsto'
        0 0 (by simp)).eventually (eventually_lt_nhds hη)] with y hy
      rw [h1, hC y hy]
    have hk1 : k 1 = 1 := by
      simp only [k, ((hD 1).congr_of_eventuallyEq hev.symm).unique hasDerivAt_poleCircle_zero,
        mul_inv_cancel₀ hπ]
    have hz : Φ 1 0 = 0 := by rw [hev.self_of_nhds]; simp [poleCircle]
    simp only [hk1, hz, mul_zero, neg_zero, zero_add, one_mul, h1]

/-- An isotopy to the pole circle can be made still near the pole. -/
lemma exists_isotopy_fixed_germ {C : ℝ → ℂ} (h : LoopIsotopic poleCircle C) {η : ℝ} (hη : 0 < η)
    (hC : ∀ θ, |Real.sin (π * θ)| < η → C θ = poleCircle θ) :
    ∃ Ψ : ℝ → ℝ → ℂ, ∃ η' > 0, ContDiff ℝ ∞ (uncurry Ψ) ∧ (∀ s, IsLoop (Ψ s)) ∧
      Ψ 0 = poleCircle ∧ Ψ 1 = C ∧
      ∀ s θ, |Real.sin (π * θ)| < η' → Ψ s θ = poleCircle θ := by
  obtain ⟨P, hP, hPl, hP0, hP1, hPz⟩ := exists_isotopy_fixed_velocity h hη hC
  obtain ⟨e, he, hnear⟩ := exists_pos_isLoop_near_family hP hPl
  obtain ⟨B, hB, hbound⟩ := exists_norm_germCutoff_smul_le
  set Q : ℝ → ℝ → ℂ := fun s θ => poleCircle θ - P s θ
  have hQ : ContDiff ℝ ∞ (uncurry Q) :=
    (isLoop_poleCircle.contDiff.comp contDiff_snd).sub hP
  set Q' : ℝ → ℝ → ℂ := fun s θ => fderiv ℝ (uncurry Q) (s, θ) ((0 : ℝ), (1 : ℝ))
  have hQ' : ContDiff ℝ ∞ (uncurry Q') := contDiff_slice hQ
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (contDiff_slice hQ').continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) (by norm_num))
  obtain ⟨ε, hε, hε1, hεe, hεη⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ B * M * ε ≤ e ∧ 2 * ε < η := by
    refine ⟨min (min (1 / 2) (e / (B * M + 1))) (η / 3), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min (1 / 2) (e / (B * M + 1))) (η / 3),
        min_le_left (1 / 2) (e / (B * M + 1))]
    · have h1 := (min_le_left (min (1 / 2) (e / (B * M + 1))) (η / 3)).trans
        (min_le_right (1 / 2) (e / (B * M + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [lt_min (lt_min one_half_pos (show 0 < e / (B * M + 1) by positivity))
        (show 0 < η / 3 by positivity)]
    · linarith [min_le_right (min (1 / 2) (e / (B * M + 1))) (η / 3)]
  set F : ℝ → ℝ → ℂ := fun s θ => P s θ + germCutoff ε θ • Q s θ
  have hF : ContDiff ℝ ∞ (uncurry F) :=
    hP.add (((contDiff_germCutoff ε).comp contDiff_snd).smul hQ)
  have hQp : ∀ s, Periodic (Q s) 1 := fun s θ => by
    simp only [Q, isLoop_poleCircle.periodic θ, (hPl s).periodic θ]
  have hFl : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (F s) := fun s hs => by
    refine hnear s hs _ (hF.comp (contDiff_const.prodMk contDiff_id)) (fun θ => ?_) fun θ => ?_
    · simp only [F, (hPl s).periodic θ, germCutoff_periodic ε θ, hQp s θ]
    have hb := hbound (Q s) (Q' s)
      (fun x => fderiv ℝ (uncurry Q') (s, x) ((0 : ℝ), (1 : ℝ))) M hM0 (hQp s)
      (hasDerivAt_slice hQ s) (by simp [Q, poleCircle, (hPz s).1])
      ((hasDerivAt_slice hQ s 0).unique
        ((hasDerivAt_poleCircle_zero.sub (hPz s).2).congr_deriv (sub_self _)))
      (fun x hx => ⟨hasDerivAt_slice hQ' s x, hM (s, x) ⟨hs, hx⟩⟩) ε hε hε1 θ
    have hd := ((hPl s).contDiff.differentiable (by simp) θ).hasDerivAt.add
      ((((contDiff_germCutoff ε).differentiable (by simp) θ).smul
        (hasDerivAt_slice hQ s θ).differentiableAt).hasDerivAt)
    refine ⟨?_, ?_⟩
    · simp only [F, add_sub_cancel_left]
      exact hb.1.trans hεe
    · rw [show deriv (F s) θ = _ from hd.deriv, add_sub_cancel_left]
      exact hb.2.trans hεe
  have hend : ∀ s, (∀ θ, |Real.sin (π * θ)| < η → P s θ = poleCircle θ) → F s = P s := by
    intro s hs
    funext θ
    show P s θ + _ • (poleCircle θ - P s θ) = _
    rcases lt_or_ge |Real.sin (π * θ)| (2 * ε) with hlt | hge
    · rw [hs θ (hlt.trans hεη), sub_self, smul_zero, add_zero]
    · rw [germCutoff_of_ge hε hge, zero_smul, add_zero]
  refine ⟨fun s θ => F (Real.smoothTransition s) θ, ε, hε,
    hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun s => hFl _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, ?_, ?_,
    fun s θ hθ => ?_⟩
  · simp only [Real.smoothTransition.zero]
    exact (hend 0 fun θ _ => by rw [hP0]).trans hP0
  · simp only [Real.smoothTransition.one]
    exact (hend 1 fun θ hθ => by rw [hP1, hC θ hθ]).trans hP1
  · show P _ θ + _ • (poleCircle θ - P _ θ) = _
    rw [germCutoff_of_le hε hθ.le, one_smul, add_sub_cancel]

/-- The line that a loop through the pole becomes under `w ↦ i - 1 / w`. -/
def opening (c : ℝ → ℂ) (t : ℝ) : ℂ := I - (c (1 / 2 + Real.arctan t / π))⁻¹

lemma sin_opening_param (t : ℝ) :
    Real.sin (π * (1 / 2 + Real.arctan t / π)) = Real.cos (Real.arctan t) ∧
      Real.cos (π * (1 / 2 + Real.arctan t / π)) = -Real.sin (Real.arctan t) := by
  rw [show π * (1 / 2 + Real.arctan t / π) = Real.arctan t + π / 2 by field_simp; ring,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  exact ⟨rfl, rfl⟩

lemma opening_closing (g : ℝ → ℂ) (t : ℝ) : opening (closing g) t = g t := by
  obtain ⟨hs, hc⟩ := sin_opening_param t
  have h0 := (Real.cos_arctan_pos t).ne'
  rw [opening, closing, if_neg (by rwa [hs]), inv_inv, hs, hc, neg_div, neg_neg,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan, sub_sub_cancel]

lemma opening_poleCircle (t : ℝ) : opening poleCircle t = t := by
  obtain ⟨hs, hc⟩ := sin_opening_param t
  have h0 := (Real.cos_arctan_pos t).ne'
  rw [opening, poleCircle_eq_inv (by rwa [hs]), inv_inv, hs, hc, neg_div, neg_neg,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan, sub_sub_cancel]

/-- A line below height one that is the axis far out is carried from the axis by a motion of the
plane with compact support. -/
lemma exists_motion_line_of_im_lt {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (hd : ∀ t, deriv g t ≠ 0) {R : ℝ} (hfar : ∀ t, R ≤ |t| → g t = t)
    (him : ∀ t, (g t).im < 1) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      ∀ t : ℝ, T.toFun 1 t = g t := by
  obtain ⟨Ψ, η, hη, hΨ, hl, h0, h1, hgerm⟩ := exists_isotopy_fixed_germ
    (isotopic_poleCircle_closing hg hinj hd hfar him) (show 0 < 1 / (|R| + 1) by positivity)
    fun θ => closing_eq_poleCircle hfar
  set p : ℝ → ℝ := fun t => 1 / 2 + Real.arctan t / π
  have hp : ContDiff ℝ ∞ p := contDiff_const.add (Real.contDiff_arctan.div_const π)
  have hp01 : ∀ t, p t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have h1' := Real.arctan_lt_pi_div_two t
    have h2' := Real.neg_pi_div_two_lt_arctan t
    have h3 : Real.arctan t / π < 1 / 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    have h4 : -(1 / 2) < Real.arctan t / π := by rw [lt_div_iff₀ Real.pi_pos]; linarith
    constructor <;> (simp only [p]; linarith)
  have hz : ∀ s, Ψ s 0 = 0 := fun s => by
    rw [hgerm s 0 (by simpa using hη)]; simp [poleCircle]
  have hne : ∀ s t, Ψ s (p t) ≠ 0 := fun s t e => by
    obtain ⟨m, hm⟩ := (hl s).inj 0 (p t) ((hz s).trans e.symm)
    obtain ⟨a, b⟩ := hp01 t
    rw [hm, zero_add] at a b
    have a' : (0 : ℤ) < m := by exact_mod_cast a
    have b' : m < (1 : ℤ) := by exact_mod_cast b
    omega
  set G : ℝ → ℝ → ℂ := fun s t => opening (Ψ (Real.smoothTransition s)) t
  have hG : ContDiff ℝ ∞ (uncurry G) := contDiff_const.sub
    ((hΨ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (hp.comp contDiff_snd))).inv fun q => hne _ _)
  have hGfar : ∀ s t, 1 / η < |t| → G s t = t := fun s t ht => by
    have hsin : |Real.sin (π * p t)| < η := by
      rw [(sin_opening_param t).1, Real.cos_arctan, abs_of_pos (by positivity)]
      have h3 : |t| < √(1 + t ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rw [div_lt_iff₀ hη] at ht
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    show I - (Ψ _ (p t))⁻¹ = t
    rw [hgerm _ _ hsin]
    exact opening_poleCircle t
  have hGd : ∀ s t, deriv (G s) t ≠ 0 := fun s t => by
    have hpd : HasDerivAt p (1 / (1 + t ^ 2) / π) t :=
      ((Real.hasDerivAt_arctan t).div_const π).const_add _
    have := ((((hl (Real.smoothTransition s)).contDiff.differentiable (by simp) _).hasDerivAt.scomp
      t hpd).inv (hne _ t)).const_sub I
    rw [show G s = fun x => I - ((Ψ (Real.smoothTransition s)) ∘ p)⁻¹ x from rfl, this.deriv,
      neg_div, neg_neg]
    exact div_ne_zero (smul_ne_zero (by positivity) ((hl _).deriv_ne _)) (pow_ne_zero 2 (hne _ t))
  have hGinj : ∀ s, Injective (G s) := fun s a b e => by
    have e' := inv_injective (sub_right_injective e)
    obtain ⟨m, hm⟩ := (hl _).inj _ _ e'
    obtain ⟨a1, a2⟩ := hp01 a
    obtain ⟨b1, b2⟩ := hp01 b
    have : m = 0 := by
      change p b = p a + m at hm
      have h3 : (m : ℝ) < 1 := by linarith
      have h4 : (-1 : ℝ) < m := by linarith
      have h3' : m < (1 : ℤ) := by exact_mod_cast h3
      have h4' : (-1 : ℤ) < m := by exact_mod_cast h4
      omega
    change p b = p a + m at hm
    rw [this, Int.cast_zero, add_zero] at hm
    have : Real.arctan a / π = Real.arctan b / π := by simp only [p] at hm; linarith
    exact Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 this)
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(1 / η)) (b := 1 / η))).exists_bound_of_continuousOn
      (f := fun q => I - (Ψ q.1 (p q.2))⁻¹)
      ((continuous_const.sub ((hΨ.continuous.comp
        (continuous_fst.prodMk (hp.continuous.comp continuous_snd))).inv₀
          fun q => hne _ _)).continuousOn)
  have hmove : ∀ s t, ‖G s t‖ ≤ A ∨ G s t = t ∧ ∀ s', G s' t = t := fun s t => by
    rcases le_or_gt |t| (1 / η) with h | h
    · exact .inl (hA (_, t) ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        abs_le.1 h⟩)
    · exact .inr ⟨hGfar s t h, fun s' => hGfar s' t h⟩
  have hsys : ∀ s, IsCurveSystem (fun _ : Fin 1 => (0 : ℝ)) fun _ => G s := fun s =>
    { contDiff := fun _ => (hG.comp (f := fun t : ℝ => (s, t))
        (contDiff_const.prodMk contDiff_id) :)
      periodic := fun _ t => by rw [add_zero]
      deriv_ne := fun _ => hGd s
      inj := fun i j a b e => ⟨Subsingleton.elim i j, 0, by simp [hGinj s e]⟩
      proper := fun _ C hC => by
        obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall 0
        refine ⟨Icc (-max (1 / η) r) (max (1 / η) r), isCompact_Icc, fun t ht => ⟨0, ?_⟩⟩
        rw [Int.cast_zero, zero_mul, add_zero, mem_Icc, ← abs_le]
        rcases le_or_gt |t| (1 / η) with h | h
        · exact h.trans (le_max_left _ _)
        · have := mem_closedBall_zero_iff.1 (hr ht)
          rw [hGfar s t h, Complex.norm_real, Real.norm_eq_abs] at this
          exact this.trans (le_max_right _ _) }
  obtain ⟨T, hT, hT1⟩ := IsCurveSystem.exists_motion (fun _ : Fin 1 => hG) hsys
    (K₀ := Metric.closedBall 0 A) (K := Metric.closedBall 0 (A + 1)) Metric.isClosed_closedBall
    (isCompact_closedBall _ _)
    ((Metric.closedBall_subset_ball (lt_add_one A)).trans Metric.ball_subset_interior_closedBall)
    (fun _ u v t hne' => by
      rcases hmove u t with h | ⟨h, h'⟩
      · exact absurd (mem_closedBall_zero_iff.2 h) hne'
      · rw [h, h' v]) 0 1
  refine ⟨T, ⟨Metric.closedBall 0 (A + 1), isCompact_closedBall (0 : ℂ) (A + 1), hT⟩, fun t => ?_⟩
  have := hT1 0 t
  simp only [G, Real.smoothTransition.zero, Real.smoothTransition.one, h0, h1, opening_closing,
    opening_poleCircle] at this
  exact this

/-- A line that is the axis far out is carried from the axis, parameter by parameter, by a motion
of the plane with compact support. -/
theorem exists_motion_line {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (hd : ∀ t, deriv g t ≠ 0) {R : ℝ} (hfar : ∀ t, R ≤ |t| → g t = t) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ, (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧
      ∀ t : ℝ, T.toFun 1 t = g t := by
  -- scale until the line is below height one
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -|R|) (b := |R|)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨P, hP, hP1⟩ : ∃ P : ℝ, 0 < P ∧ |A| < P :=
    ⟨|A| + 1, by positivity, lt_add_one _⟩
  have him : ∀ t, (g t).im < P := fun t => by
    rcases le_or_gt |t| |R| with h | h
    · exact ((le_abs_self _).trans (abs_im_le_norm _)).trans_lt
        (((hA t (abs_le.1 h)).trans (le_abs_self A)).trans_lt hP1)
    · rw [hfar t ((le_abs_self R).trans h.le), ofReal_im]; exact hP
  have hP' : (P : ℂ) ≠ 0 := ofReal_ne_zero.2 hP.ne'
  obtain ⟨T, ⟨K, hK, hKfix⟩, hT⟩ := exists_motion_line_of_im_lt
    (g := fun t => ((P⁻¹ : ℝ) : ℂ) * g (P * t))
    (contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id)))
    (fun a b e => mul_left_cancel₀ hP.ne' (hinj (mul_left_cancel₀ (by simp [hP']) e)))
    (fun t => by
      have h := ((hg.differentiable (by simp) (P * t)).hasDerivAt.scomp t
        ((hasDerivAt_id t).const_mul P)).const_mul ((P⁻¹ : ℝ) : ℂ)
      simp only [comp_def] at h
      rw [h.deriv]
      simp [hP', hd]) (R := |R| / P) (fun t ht => by
      rw [hfar (P * t) ((le_abs_self R).trans (by
        rwa [abs_mul, abs_of_pos hP, mul_comm, ← div_le_iff₀ hP])), ← ofReal_mul,
        inv_mul_cancel_left₀ hP.ne'])
    (fun t => by
      rw [im_ofReal_mul, inv_mul_lt_iff₀ hP, mul_one]; exact him _)
  have hsc : ∀ r : ℝ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun q : ℝ × ℂ => (q.1, (r : ℂ) * q.2) := fun r =>
    contMDiff_fst.prodMk ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
  have hout : ∀ {f : ℝ × ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℂ => (P : ℂ) * f (q.1, ((P⁻¹ : ℝ) : ℂ) * q.2) := fun hf =>
    (contDiff_const.mul contDiff_id).contMDiff.comp (hf.comp (hsc P⁻¹))
  refine ⟨⟨fun τ x => (P : ℂ) * T.toFun τ (((P⁻¹ : ℝ) : ℂ) * x),
    fun τ x => (P : ℂ) * T.invFun τ (((P⁻¹ : ℝ) : ℂ) * x), hout T.contMDiff_toFun,
    hout T.contMDiff_invFun, fun τ x => ?_, fun τ x => ?_, fun x => ?_, fun τ x hx =>
      absurd hx (𝓘(ℝ, ℂ).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
        BoundarylessManifold.isInteriorPoint)⟩,
    ⟨(fun x => (P : ℂ) * x) '' K, hK.image (by fun_prop), fun τ x hx => ?_⟩, fun t => ?_⟩
  · push_cast; rw [inv_mul_cancel_left₀ hP', T.left_inv, mul_inv_cancel_left₀ hP']
  · push_cast; rw [inv_mul_cancel_left₀ hP', T.right_inv, mul_inv_cancel_left₀ hP']
  · push_cast; rw [T.zero, mul_inv_cancel_left₀ hP']
  · show (P : ℂ) * T.toFun τ _ = x
    rw [hKfix τ _ fun hmem => hx ⟨_, hmem, by push_cast; rw [mul_inv_cancel_left₀ hP']⟩]
    push_cast; rw [mul_inv_cancel_left₀ hP']
  · show (P : ℂ) * T.toFun 1 _ = g t
    rw [← ofReal_mul, hT, mul_inv_cancel_left₀ hP.ne']
    push_cast; rw [mul_inv_cancel_left₀ hP']

end Canon.PlaneCurves

end
