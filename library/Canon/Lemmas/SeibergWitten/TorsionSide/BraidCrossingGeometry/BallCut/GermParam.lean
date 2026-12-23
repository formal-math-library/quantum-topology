/-
A reparametrisation of a link with unit speed along given curves at finitely many points.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Braid.ShortCircuitArc.Chord
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermTube
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Parameters with prescribed germs

Let `γ k` be increasing changes of parameter near finitely many separated parameters `base k` of
the components of a link.  Adding to the parameter of each component small periodic bumps gives
a reparametrised link on which every curve `x ↦ L (γ k x)` is run at unit speed near its point.
A first bump, `m w arctan (sin t / w)` cut off near the point, sets the speed and lowers the
derivative by little more than the negative part of `m`; a second corrects the parameter to
second order, so is small with its derivative.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_periodicSpeed`,
  `SeibergWitten.TorsionSide.BallCut.eventually_exists_periodicBump`: the periodic bumps.
* `SeibergWitten.TorsionSide.BallCut.exists_germParam`: the reparametrisation.
* `SeibergWitten.TorsionSide.BallCut.exists_germParam_apart`: two points of a component are in
  addition moved to opposite parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- A function which vanishes to first order at `0` agrees near `0` with a smooth function of
period `2π` whose derivative is small and which vanishes off a given small neighbourhood of the
multiples of the period. -/
theorem eventually_exists_periodicBump {d : ℝ → ℝ} {ε η : ℝ} (hε : 0 < ε)
    (hd : ContDiffOn ℝ ∞ d (Ioo (-ε) ε)) (h0 : d 0 = 0) (h1 : deriv d 0 = 0) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t, P (t + 2 * Real.pi) = P t) ∧
      (∀ t, |deriv P t| ≤ η) ∧ (∀ᶠ u in 𝓝 0, P u = d u) ∧
      ∀ t, (∀ z : ℤ, ρ < |t + z * (2 * Real.pi)|) → P t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC1 : 0 < C + 1 := by linarith
  have hnhds : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Ioo (-ε) ε ∧ ‖deriv d u‖ ≤ η / (C + 1) := by
    refine Filter.Eventually.and hnhds ?_
    have hc : ContinuousAt (fun u => ‖deriv d u‖) 0 :=
      ((hd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt hnhds).norm
    exact hc.eventually (eventually_le_nhds (by simp only [h1, norm_zero]; exact div_pos hη hC1))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ₀ Real.pi_pos)] with ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  obtain ⟨hρρ₀, hρπ⟩ := lt_min_iff.1 hρ1
  have hdom : ∀ u : ℝ, |u| ≤ ρ → u ∈ Ioo (-ε) ε ∧ |deriv d u| ≤ η / (C + 1) := fun u hu =>
    hball u (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
  have hdd : ∀ u : ℝ, |u| ≤ ρ → DifferentiableAt ℝ d u := fun u hu =>
    (hd.contDiffAt (isOpen_Ioo.mem_nhds (hdom u hu).1)).differentiableAt (by simp)
  have hdle : ∀ u : ℝ, |u| ≤ ρ → |d u| ≤ η / (C + 1) * |u| := fun u hu => by
    have h := (convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_deriv_le (f := d)
      (C := η / (C + 1)) (fun v hv => hdd v ?_) (fun v hv => (hdom v ?_).2) left_mem_uIcc
      right_mem_uIcc
    · simpa [h0] using h
    all_goals
      have := abs_sub_left_of_mem_uIcc hv
      simp only [sub_zero] at this
      linarith
  set F : ℝ → ℝ := fun u => b (2 / ρ * u) * d u with hFdef
  have hbz : ∀ u : ℝ, ρ / 2 ≤ |u| → b (2 / ρ * u) = 0 := fun u hu => b.zero_of_le_dist (by
    show (1 : ℝ) ≤ dist (2 / ρ * u) 0
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos two_pos hρ0)]
    have h := mul_le_mul_of_nonneg_left hu (div_pos two_pos hρ0).le
    rwa [show (2 : ℝ) / ρ * (ρ / 2) = 1 by field_simp] at h)
  have hbs : ContDiff ℝ ∞ fun u : ℝ => b (2 / ρ * u) :=
    hb.comp (contDiff_const.mul contDiff_id)
  have hFz : ∀ u : ℝ, ρ / 2 < |u| → F =ᶠ[𝓝 u] fun _ => 0 := fun u hu => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
    simp [F, hbz v hv.le]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    rcases le_or_gt |u| (ρ / 2) with hu | hu
    · exact hbs.contDiffAt.mul
        (hd.contDiffAt (isOpen_Ioo.mem_nhds (hdom u (by linarith)).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hFz u hu)
  have hFd : ∀ u, |deriv F u| ≤ η := fun u => by
    rcases le_or_gt |u| (ρ / 2) with hu | hu
    · have hh : HasDerivAt F
          (deriv b (2 / ρ * u) * (2 / ρ) * d u + b (2 / ρ * u) * deriv d u) u := by
        have h2 : HasDerivAt (fun v => b (2 / ρ * v)) (deriv b (2 / ρ * u) * (2 / ρ)) u := by
          have := (hb.differentiable (by simp) (2 / ρ * u)).hasDerivAt.comp u
            ((hasDerivAt_id u).const_mul (2 / ρ))
          simpa [Function.comp_def] using this
        exact h2.mul (hdd u (by linarith)).hasDerivAt
      rw [hh.deriv]
      have e1 : |deriv b (2 / ρ * u)| ≤ C := hC _
      have e2 : |b (2 / ρ * u)| ≤ 1 := by
        rw [abs_of_nonneg b.nonneg]
        exact b.le_one
      have e3 : |2 / ρ * d u| ≤ η / (C + 1) := by
        rw [abs_mul, abs_of_pos (div_pos two_pos hρ0)]
        calc 2 / ρ * |d u| ≤ 2 / ρ * (η / (C + 1) * (ρ / 2)) :=
              mul_le_mul_of_nonneg_left ((hdle u (by linarith)).trans
                (mul_le_mul_of_nonneg_left hu (div_pos hη hC1).le)) (div_pos two_pos hρ0).le
          _ = η / (C + 1) := by field_simp
      calc |deriv b (2 / ρ * u) * (2 / ρ) * d u + b (2 / ρ * u) * deriv d u|
          ≤ |deriv b (2 / ρ * u) * (2 / ρ) * d u| + |b (2 / ρ * u) * deriv d u| := abs_add_le _ _
        _ ≤ C * (η / (C + 1)) + 1 * (η / (C + 1)) := by
          rw [mul_assoc, abs_mul, abs_mul (b (2 / ρ * u))]
          exact add_le_add (mul_le_mul e1 e3 (abs_nonneg _) hC0)
            (mul_le_mul e2 (hdom u (by linarith)).2 (abs_nonneg _) zero_le_one)
        _ = η := by field_simp
    · rw [(hFz u hu).deriv_eq, deriv_const, abs_zero]
      exact hη.le
  have hend : ∀ (m t : ℝ), |m| = ρ → |t - m| < ρ / 2 → F t = 0 := fun m t hm ht =>
    (hFz t (by
      have := abs_sub_abs_le_abs_sub m t
      rw [abs_sub_comm m t] at this
      linarith)).self_of_nhds
  obtain ⟨P₂, hP₂, hper, hag, hout, hout'⟩ := Knot.exists_periodization_of_stalls
    (m₀ := -ρ) (m₁ := ρ) (by linarith) (E := fun p : ℝ × ℝ => F p.2) (hF.comp contDiff_snd)
    (half_pos hρ0) (fun _ t ht => hend (-ρ) t (by rw [abs_neg, abs_of_pos hρ0]) ht)
    (fun _ t ht => hend ρ t (abs_of_pos hρ0) ht)
  let P : ℝ → ℝ := fun t => P₂ (0, t)
  have hPper : Function.Periodic P (2 * Real.pi) := fun t => hper 0 t
  refine ⟨P, hP₂.comp (contDiff_const.prodMk contDiff_id), hPper, fun t => ?_, ?_, fun t ht => ?_⟩
  · by_cases h : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo (-ρ) ρ
    · obtain ⟨k, hk⟩ := h
      have e : P =ᶠ[𝓝 t] fun v => F (v + k * (2 * Real.pi)) := by
        filter_upwards [((continuous_id.add continuous_const).isOpen_preimage _
          isOpen_Ioo).mem_nhds hk] with v hv
        rw [← hPper.int_mul k v]
        exact hag 0 _ (Ioo_subset_Icc_self hv)
      rw [e.deriv_eq, deriv_comp_add_const]
      exact hFd _
    · push Not at h
      have e : P =ᶠ[𝓝 t] fun _ => 0 :=
        ((continuous_const.prodMk continuous_id).tendsto' t ((0 : ℝ), t) rfl).eventually
          (hout' 0 t h)
      rw [e.deriv_eq, deriv_const, abs_zero]
      exact hη.le
  · filter_upwards [Ioo_mem_nhds (show -(ρ / 4) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < ρ / 4 by linarith)] with u hu
    have hb1 : b (2 / ρ * u) = 1 := b.one_of_mem_closedBall (by
      show dist (2 / ρ * u) 0 ≤ 1 / 2
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos two_pos hρ0)]
      have h := mul_le_mul_of_nonneg_left (abs_lt.2 hu).le (div_pos two_pos hρ0).le
      rwa [show (2 : ℝ) / ρ * (ρ / 4) = 1 / 2 by field_simp; ring] at h)
    calc P u = F u := hag 0 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      _ = d u := by simp [F, hb1]
  · exact hout 0 t fun z hz => not_le.2 (ht z) (abs_le.2 hz)

/-- A smooth function of period `2π` with derivative `m` at `0`, which vanishes off a given
neighbourhood of the multiples of the period and whose derivative is below `0` by no more than
the negative part of `m` weighted by a cut-off, up to a given error. -/
theorem exists_periodicSpeed (m : ℝ) {ρ η : ℝ} (hρ : 0 < ρ) (hρπ : ρ ≤ Real.pi / 2)
    (hη : 0 < η) :
    ∃ P B : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ t, P (t + 2 * Real.pi) = P t) ∧ P 0 = 0 ∧
      deriv P 0 = m ∧ (∀ t, B t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, min m 0 * B t - η ≤ deriv P t) ∧
      ∀ t, (∀ z : ℤ, ρ < |t + z * (2 * Real.pi)|) → P t = 0 ∧ B t = 0 := by
  have hpi := Real.pi_pos
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hcosρ : 0 ≤ Real.cos ρ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hρπ⟩
  set ε := 1 - Real.cos ρ with hεdef
  have hε : 0 < ε := sub_pos.2
    ((Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hρ).trans_eq Real.cos_zero)
  set B : ℝ → ℝ := fun t => b ((1 - Real.cos t) / ε) with hBdef
  have hBz : ∀ t, Real.cos t ≤ Real.cos ρ → B t = 0 := fun t ht => b.zero_of_le_dist (by
    show (1 : ℝ) ≤ dist ((1 - Real.cos t) / ε) 0
    rw [dist_zero_right, Real.norm_eq_abs]
    exact le_abs.2 (Or.inl ((le_div_iff₀ hε).2 (by rw [hεdef]; linarith))))
  obtain ⟨C, hC⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB : ∀ t, HasDerivAt B (deriv b ((1 - Real.cos t) / ε) * (Real.sin t / ε)) t := fun t => by
    simpa [B, Function.comp_def] using (hb.differentiable (by simp) _).hasDerivAt.comp t
      (((Real.hasDerivAt_cos t).const_sub 1).div_const ε)
  set K := |m| * (Real.pi / 2) * (C / ε) with hKdef
  have hK : 0 ≤ K := by positivity
  set w := η / (K + 1) with hwdef
  have hw : 0 < w := div_pos hη (by linarith)
  set P : ℝ → ℝ := fun t => m * (w * Real.arctan (Real.sin t / w)) * B t with hPdef
  have hP : ∀ t, HasDerivAt P (m * (Real.cos t / (1 + (Real.sin t / w) ^ 2)) * B t +
      m * (w * Real.arctan (Real.sin t / w)) *
        (deriv b ((1 - Real.cos t) / ε) * (Real.sin t / ε))) t := fun t => by
    refine (((((Real.hasDerivAt_sin t).div_const w).arctan).const_mul w).const_mul m).fun_mul
      (hB t) |>.congr_deriv ?_
    field_simp
  refine ⟨P, B, ?_, fun t => ?_, by simp [P], ?_, fun t => ⟨b.nonneg, b.le_one⟩, fun t => ?_,
    fun t ht => ?_⟩
  · exact (contDiff_const.mul (contDiff_const.mul
      ((Real.contDiff_sin.div_const w).arctan))).mul
        (hb.comp ((contDiff_const.sub Real.contDiff_cos).div_const ε))
  · simp [P, B, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [(hP 0).deriv]
    simp [B, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  · rw [(hP t).deriv]
    have h1 : min m 0 * B t ≤ m * (Real.cos t / (1 + (Real.sin t / w) ^ 2)) * B t := by
      rcases le_or_gt (Real.cos t) (Real.cos ρ) with hc | hc
      · rw [hBz t hc, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ b.nonneg
      have hq0 : 0 ≤ Real.cos t / (1 + (Real.sin t / w) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      have hq1 : Real.cos t / (1 + (Real.sin t / w) ^ 2) ≤ 1 :=
        div_le_one_of_le₀ ((Real.cos_le_one t).trans (le_add_of_nonneg_right (sq_nonneg _)))
          (by positivity)
      rcases le_total m 0 with hm | hm
      · rw [min_eq_left hm]
        exact le_mul_of_le_one_right hm hq1
      · rw [min_eq_right hm]
        exact mul_nonneg hm hq0
    have h2 : |m * (w * Real.arctan (Real.sin t / w)) *
        (deriv b ((1 - Real.cos t) / ε) * (Real.sin t / ε))| ≤ η := by
      have ha : |Real.arctan (Real.sin t / w)| ≤ Real.pi / 2 :=
        abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hd : |deriv b ((1 - Real.cos t) / ε) * (Real.sin t / ε)| ≤ C / ε := by
        rw [abs_mul, abs_div, abs_of_pos hε, div_eq_mul_one_div C]
        exact mul_le_mul (hC _) (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) hε.le)
          (by positivity) hC0
      rw [abs_mul, abs_mul m, abs_mul w, abs_of_pos hw]
      calc |m| * (w * |Real.arctan (Real.sin t / w)|) *
            |deriv b ((1 - Real.cos t) / ε) * (Real.sin t / ε)|
          ≤ |m| * (w * (Real.pi / 2)) * (C / ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hw.le)
              (abs_nonneg m)) hd (abs_nonneg _) (by positivity)
        _ = w * K := by rw [hKdef]; ring
        _ ≤ η := by
          rw [hwdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith [(abs_le.1 h2).1]
  · suffices h : B t = 0 from ⟨by simp [P, h], h⟩
    refine hBz t ?_
    obtain ⟨hv, hv'⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) t
    set v := toIocMod Real.two_pi_pos (-Real.pi) t
    have hz := ht (-toIocDiv Real.two_pi_pos (-Real.pi) t)
    have e : t + ((-toIocDiv Real.two_pi_pos (-Real.pi) t : ℤ) : ℝ) * (2 * Real.pi) = v := by
      simp only [v, toIocMod, zsmul_eq_mul]
      push_cast
      ring
    rw [e] at hz
    have hcos : Real.cos t = Real.cos |v| := by
      rw [Real.cos_abs, ← e, Real.cos_add_int_mul_two_pi]
    rw [hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hρ.le (abs_le.2 ⟨hv.le, by linarith⟩) hz.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **A reparametrisation with prescribed germs.**  A link is reparametrised, by changes of
parameter which fix the given separated parameters and are the identity on the components
without them, so that near each of them a given increasing parameter of the component is the new
one. -/
theorem exists_germParam (L : Link I M n) {r : ℕ} (comp : Fin r → Fin n) (base : Fin r → ℝ)
    (γ : Fin r → ℝ → ℝ) (hγ : ∀ k, ∃ ε > 0, ContDiffOn ℝ ∞ (γ k) (Ioo (-ε) ε))
    (hγ0 : ∀ k, γ k 0 = base k) (hγ1 : ∀ k, 0 < deriv (γ k) 0)
    (hsep : ∀ j k, j ≠ k → comp j ≠ comp k ∨ ∀ z : ℤ, base j - base k ≠ z * (2 * Real.pi)) :
    ∃ (L' : Link I M n) (φ : Fin n → ℝ → ℝ),
      (∀ i t, L' i t = L i (φ i t)) ∧ L'.carrier = L.carrier ∧ (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i t, 0 < deriv (φ i) t) ∧ (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      (∀ i, (∀ k, comp k ≠ i) → ∀ t, φ i t = t) ∧ (∀ k, φ (comp k) (base k) = base k) ∧
      ∀ k, ∀ᶠ x in 𝓝 (0 : ℝ), L (comp k) (γ k x) = L' (comp k) (base k + x) := by
  classical
  choose ε hε hγs using hγ
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ Real.pi / 2 ∧ ∀ j k, j ≠ k → comp j = comp k →
      ∀ z : ℤ, 3 * ρ ≤ |base j - base k - z * (2 * Real.pi)| := by
    refine (eventually_of_mem (Ioo_mem_nhdsGT Real.pi_div_two_pos) fun ρ hρ => hρ.2.le).and
      (eventually_all.2 fun j => eventually_all.2 fun k => ?_)
    by_cases h : j ≠ k ∧ comp j = comp k
    · have ht : Tendsto (fun ρ : ℝ => 3 / 2 * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
          (mul_zero _)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => mul_pos (by norm_num) hx⟩
      filter_upwards [ht.eventually (eventually_le_abs_sub Real.two_pi_pos
        ((hsep j k h.1).resolve_left (not_not.2 h.2)))] with ρ hρ _ _ z
      linarith [hρ z]
    · exact Eventually.of_forall fun ρ h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨ρ, ⟨hρπ, hρsep⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hevc : ∀ᶠ c in 𝓝[>] (0 : ℝ), (∀ k, c ≤ deriv (γ k) 0) ∧ c ≤ 1 :=
    (eventually_all.2 fun k => eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (hγ1 k))).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (one_pos (α := ℝ))))
  obtain ⟨c, ⟨hc, hc1⟩, hc0⟩ := (hevc.and self_mem_nhdsWithin).exists
  replace hc0 : 0 < c := hc0
  set η := c / (2 * r + 1) with hηdef
  have hη : 0 < η := div_pos hc0 (by positivity)
  -- the speeds
  choose P B hP hPper hP0 hP1 hB01 hPd hPout using fun k =>
    exists_periodicSpeed (deriv (γ k) 0 - 1) (show (0 : ℝ) < ρ from hρ) hρπ hη
  -- the corrections
  let d : Fin r → ℝ → ℝ := fun k u => γ k u - base k - u - P k u
  have hd : ∀ k, ContDiffOn ℝ ∞ (d k) (Ioo (-ε k) (ε k)) := fun k =>
    (((hγs k).sub contDiffOn_const).sub contDiffOn_id).sub (hP k).contDiffOn
  have hd0 : ∀ k, d k 0 = 0 := fun k => by simp [d, hγ0, hP0]
  have hd1 : ∀ k, deriv (d k) 0 = 0 := fun k => by
    have h : HasDerivAt (d k) (deriv (γ k) 0 - 1 - deriv (P k) 0) 0 :=
      ((((((hγs k).contDiffAt (Ioo_mem_nhds (neg_lt_zero.2 (hε k)) (hε k))).differentiableAt
        (by simp)).hasDerivAt).sub_const (base k)).fun_sub (hasDerivAt_id' 0)).fun_sub
          (((hP k).differentiable (by simp) 0).hasDerivAt)
    rw [h.deriv, hP1, sub_self]
  obtain ⟨ρ', hρ'ρ, hQ'⟩ : ∃ ρ', ρ' ≤ ρ ∧ ∀ k, ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ t, Q (t + 2 * Real.pi) = Q t) ∧ (∀ t, |deriv Q t| ≤ η) ∧
      (∀ᶠ u in 𝓝 0, Q u = d k u) ∧ ∀ t, (∀ z : ℤ, ρ' < |t + z * (2 * Real.pi)|) → Q t = 0 :=
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show (0 : ℝ) < ρ from hρ))).and
      (eventually_all.2 fun k => eventually_exists_periodicBump (hε k) (hd k) (hd0 k) (hd1 k)
        hη)).exists
  choose Q hQ hQper hQd hQeq hQout using hQ'
  let φ : Fin n → ℝ → ℝ := fun i t =>
    t + ∑ k ∈ Finset.univ.filter (fun k => comp k = i), (P k (t - base k) + Q k (t - base k))
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i =>
    contDiff_id.add (ContDiff.sum fun k _ => ((hP k).comp (contDiff_id.sub contDiff_const)).add
      ((hQ k).comp (contDiff_id.sub contDiff_const)))
  -- the cut-offs of one component are separated
  have hone : ∀ j k t, j ≠ k → comp j = comp k → B k (t - base k) ≠ 0 → B j (t - base j) = 0 := by
    intro j k t hjk hjk' hk
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |t - base k + z * (2 * Real.pi)| ≤ ρ := by
      by_contra! h
      exact hk (hPout k _ h).2
    by_contra hj
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, |t - base j + z' * (2 * Real.pi)| ≤ ρ := by
      by_contra! h
      exact hj (hPout j _ h).2
    have h2 := hρsep j k hjk hjk' (z' - z)
    rw [show base j - base k - ((z' - z : ℤ) : ℝ) * (2 * Real.pi) =
      (t - base k + z * (2 * Real.pi)) - (t - base j + z' * (2 * Real.pi)) by push_cast; ring] at h2
    have h3 := abs_sub (t - base k + z * (2 * Real.pi)) (t - base j + z' * (2 * Real.pi))
    linarith [show (0 : ℝ) < ρ from hρ]
  have hpos : ∀ i t, 0 < deriv (φ i) t := fun i t => by
    have h : HasDerivAt (φ i) (1 + ∑ k ∈ Finset.univ.filter (fun k => comp k = i),
        (deriv (P k) (t - base k) + deriv (Q k) (t - base k))) t :=
      (hasDerivAt_id' t).fun_add (HasDerivAt.fun_sum fun k _ =>
        (((hP k).differentiable (by simp) _).hasDerivAt.comp_sub_const t (base k)).fun_add
          (((hQ k).differentiable (by simp) _).hasDerivAt.comp_sub_const t (base k)))
    rw [h.deriv]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k => comp k = i),
        (min (deriv (γ k) 0 - 1) 0 * B k (t - base k) - 2 * η) ≤
        ∑ k ∈ Finset.univ.filter (fun k => comp k = i),
          (deriv (P k) (t - base k) + deriv (Q k) (t - base k)) :=
      Finset.sum_le_sum fun k _ => by
        linarith [hPd k (t - base k), (abs_le.1 (hQd k (t - base k))).1]
    have h2 : c - 1 ≤ ∑ k ∈ Finset.univ.filter (fun k => comp k = i),
        min (deriv (γ k) 0 - 1) 0 * B k (t - base k) := by
      by_cases hk : ∃ k, comp k = i ∧ B k (t - base k) ≠ 0
      · obtain ⟨k, hki, hk⟩ := hk
        rw [Finset.sum_eq_single k (fun j hj hjk => by
          rw [hone j k t hjk ((Finset.mem_filter.1 hj).2.trans hki.symm) hk, mul_zero])
          fun h => absurd (by simp [hki]) h]
        have hm : c - 1 ≤ min (deriv (γ k) 0 - 1) 0 :=
          le_min (by linarith [hc k]) (by linarith)
        nlinarith [min_le_right (deriv (γ k) 0 - 1) 0, (hB01 k (t - base k)).2]
      · push Not at hk
        rw [Finset.sum_eq_zero fun k hk' => by
          rw [hk k (Finset.mem_filter.1 hk').2, mul_zero]]
        linarith
    have h3 : ((Finset.univ.filter fun k => comp k = i).card : ℝ) * (2 * η) < c := by
      have hle : ((Finset.univ.filter fun k => comp k = i).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)
      have he : (2 * r + 1 : ℝ) * η = c := by
        rw [hηdef]
        field_simp
      nlinarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := fun i t => by
    have e : ∀ k, P k (t + 2 * Real.pi - base k) + Q k (t + 2 * Real.pi - base k) =
        P k (t - base k) + Q k (t - base k) := fun k => by
      rw [← hPper k (t - base k), ← hQper k (t - base k),
        show t + 2 * Real.pi - base k = t - base k + 2 * Real.pi by ring]
    simp only [φ, e]
    ring
  -- near its point only the bumps of that point are there
  have hkey : ∀ k u, |u| < ρ → φ (comp k) (base k + u) = base k + u + (P k u + Q k u) := by
    intro k u hu
    show base k + u + ∑ j ∈ Finset.univ.filter (fun j => comp j = comp k),
      (P j (base k + u - base j) + Q j (base k + u - base j)) = base k + u + (P k u + Q k u)
    rw [Finset.sum_eq_single k ?_ (fun h => absurd (by simp) h), add_sub_cancel_left]
    intro j hj hjk
    have hfar : ∀ z : ℤ, ρ < |base k + u - base j + z * (2 * Real.pi)| := fun z => by
      have h2 := hρsep j k hjk (Finset.mem_filter.1 hj).2 z
      have h3 := abs_sub_abs_le_abs_sub (base j - base k - z * (2 * Real.pi)) u
      rw [show base k + u - base j + z * (2 * Real.pi) =
        -(base j - base k - z * (2 * Real.pi) - u) by ring, abs_neg]
      linarith
    rw [(hPout j _ hfar).1, hQout j _ fun z => hρ'ρ.trans_lt (hfar z), add_zero]
  refine ⟨L.reparam φ hφ hpos hper, φ, fun i t => rfl, L.carrier_reparam φ hφ hpos hper, hφ,
    hpos, hper, fun i hi t => ?_, fun k => ?_, fun k => ?_⟩
  · simp [φ, Finset.filter_false_of_mem fun k _ => hi k]
  · have h := hkey k 0 (by simpa using hρ)
    rw [add_zero, (hQeq k).self_of_nhds, hd0 k, hP0, add_zero, add_zero] at h
    exact h
  · filter_upwards [hQeq k, Metric.ball_mem_nhds 0 (show (0 : ℝ) < ρ from hρ)] with x hx hxρ
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hxρ
    rw [Link.reparam_apply, hkey k _ hxρ, hx]
    congr 1
    simp [d]

/-- An increasing change of parameter which commutes with the periods, fixes `0` and carries
`π` to a given parameter between `0` and `2π`. -/
theorem exists_circleShift {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      (∀ t, h (t + 2 * Real.pi) = h t + 2 * Real.pi) ∧ h 0 = 0 ∧ h Real.pi = δ := by
  set p := Real.tan ((δ - Real.pi) / 4) with hp
  have hpi := Real.pi_pos
  have harc : Real.arctan p = (δ - Real.pi) / 4 :=
    Real.arctan_tan (by linarith) (by linarith)
  have hp1 : |p| < 1 := abs_lt.2
    ⟨Real.arctan_strictMono.lt_iff_lt.1 (by rw [harc, Real.arctan_neg, Real.arctan_one]; linarith),
      Real.arctan_strictMono.lt_iff_lt.1 (by rw [harc, Real.arctan_one]; linarith)⟩
  have hden : ∀ t, 0 < 1 - p * Real.sin t := fun t => by
    have h : |p * Real.sin t| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg p) hp1 (Real.abs_sin_le_one t)
    linarith [(abs_lt.1 h).2]
  refine ⟨fun t => t + 2 * Real.arctan p - 2 * Real.arctan (p * Real.cos t / (1 - p * Real.sin t)),
    ?_, fun t => ?_, fun t => ?_, by simp, ?_⟩
  · exact (contDiff_id.add contDiff_const).sub (contDiff_const.mul (((contDiff_const.mul
      Real.contDiff_cos).div (contDiff_const.sub (contDiff_const.mul Real.contDiff_sin))
        fun t => (hden t).ne').arctan))
  · have h := ((hasDerivAt_id' t).add_const (2 * Real.arctan p)).fun_sub
      ((((Real.hasDerivAt_cos t).const_mul p).fun_div
        (((Real.hasDerivAt_sin t).const_mul p).const_sub 1) (hden t).ne').arctan.const_mul 2)
    rw [h.deriv]
    have hsc := Real.sin_sq_add_cos_sq t
    have hp2 : p ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one p).2 hp1
    rw [sub_pos]
    field_simp
    rw [show 1 + p ^ 2 * Real.cos t ^ 2 / (1 - p * Real.sin t) ^ 2 =
        ((1 - p * Real.sin t) ^ 2 + p ^ 2 * Real.cos t ^ 2) / (1 - p * Real.sin t) ^ 2 by
      rw [add_div, div_self (pow_ne_zero 2 (hden t).ne')],
      div_lt_div_iff_of_pos_right (pow_pos (hden t) 2)]
    have e : (1 - p * Real.sin t) ^ 2 + p ^ 2 * Real.cos t ^ 2 -
        2 * p * (-(Real.sin t * (1 - p * Real.sin t)) - -(p * Real.cos t ^ 2)) = 1 - p ^ 2 := by
      linear_combination -(p ^ 2) * hsc
    linarith
  · simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  · simp only [Real.cos_pi, Real.sin_pi, mul_zero, sub_zero, div_one, mul_neg, mul_one,
      Real.arctan_neg, harc]
    ring

/-- **Germs at two parameters which are apart.**  As `exists_germParam`, for two points, the new
parameters of which are half a period apart when they are on one component. -/
theorem exists_germParam_apart (L : Link I M n) (comp : Fin 2 → Fin n) (base : Fin 2 → ℝ)
    (γ : Fin 2 → ℝ → ℝ) (hγ : ∀ k, ∃ ε > 0, ContDiffOn ℝ ∞ (γ k) (Ioo (-ε) ε))
    (hγ0 : ∀ k, γ k 0 = base k) (hγ1 : ∀ k, 0 < deriv (γ k) 0)
    (hsep : ∀ j k, j ≠ k → comp j ≠ comp k ∨ ∀ z : ℤ, base j - base k ≠ z * (2 * Real.pi)) :
    ∃ (L' : Link I M n) (φ : Fin n → ℝ → ℝ) (base' : Fin 2 → ℝ),
      (∀ i t, L' i t = L i (φ i t)) ∧ L'.carrier = L.carrier ∧ (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i t, 0 < deriv (φ i) t) ∧ (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
      (∀ i, (∀ k, comp k ≠ i) → ∀ t, φ i t = t) ∧ (∀ k, φ (comp k) (base' k) = base k) ∧
      (comp 0 = comp 1 → ∀ z : ℤ, 1 < |base' 1 - base' 0 + z * (2 * Real.pi)|) ∧
      ∀ k, ∀ᶠ x in 𝓝 (0 : ℝ), L (comp k) (γ k x) = L' (comp k) (base' k + x) := by
  -- a change of parameter which makes two points of a component opposite
  obtain ⟨ψ, base', hψ, hψ1, hψper, hψid, hψb, hapart, hsep'⟩ :
      ∃ (ψ : Fin n → ℝ → ℝ) (base' : Fin 2 → ℝ), (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
        (∀ i t, 0 < deriv (ψ i) t) ∧ (∀ i t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi) ∧
        (∀ i, (∀ k, comp k ≠ i) → ∀ t, ψ i t = t) ∧ (∀ k, ψ (comp k) (base' k) = base k) ∧
        (comp 0 = comp 1 → ∀ z : ℤ, 1 < |base' 1 - base' 0 + z * (2 * Real.pi)|) ∧
        ∀ j k, j ≠ k → comp j ≠ comp k ∨ ∀ z : ℤ, base' j - base' k ≠ z * (2 * Real.pi) := by
    by_cases hc : comp 0 = comp 1
    swap
    · exact ⟨fun _ t => t, base, fun _ => contDiff_id, fun _ _ => by simp, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ => rfl, fun h => absurd h hc, hsep⟩
    have hne := (hsep 1 0 (by decide)).resolve_left (not_not.2 hc.symm)
    obtain ⟨z₀, δ, h0, h1, hδ⟩ : ∃ (z₀ : ℤ) (δ : ℝ), 0 < δ ∧ δ < 2 * Real.pi ∧
        base 1 = base 0 + δ + z₀ * (2 * Real.pi) := by
      obtain ⟨hv, hv'⟩ := toIocMod_mem_Ioc Real.two_pi_pos 0 (base 1 - base 0)
      rw [zero_add] at hv'
      have e := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (base 1 - base 0)
      rw [zsmul_eq_mul] at e
      refine ⟨_, _, hv, hv'.lt_of_ne fun h => hne (toIocDiv Real.two_pi_pos 0 (base 1 - base 0) + 1)
        ?_, eq_add_of_sub_eq' e.symm |>.trans (add_assoc _ _ _).symm⟩
      rw [h] at e
      push_cast
      linarith
    obtain ⟨h, hh, hh1, hper, hh0, hhπ⟩ := exists_circleShift h0 h1
    refine ⟨fun i => if i = comp 0 then fun t => base 0 + h (t - base 0) else fun t => t,
      ![base 0, base 0 + Real.pi + z₀ * (2 * Real.pi)], fun i => ?_, fun i t => ?_, fun i t => ?_,
      fun i hi t => by simp [Ne.symm (hi 0)], fun k => ?_, fun _ z => ?_, fun j k hjk => Or.inr
        fun z hz => ?_⟩
    · dsimp only
      split_ifs
      · exact contDiff_const.add (hh.comp (contDiff_id.sub contDiff_const))
      · exact contDiff_id
    · dsimp only
      split_ifs
      · rw [deriv_const_add', deriv_comp_sub_const]
        exact hh1 _
      · simp
    · dsimp only
      split_ifs
      · simp only [show t + 2 * Real.pi - base 0 = t - base 0 + 2 * Real.pi by ring, hper]
        ring
      · rfl
    · fin_cases k
      · simp [hh0]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, if_pos hc.symm]
        rw [show base 0 + Real.pi + z₀ * (2 * Real.pi) - base 0 = Real.pi + z₀ * (2 * Real.pi)
          by ring, Link.add_int_mul_two_pi_of_add_two_pi hper, hhπ, hδ]
        ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      rw [show base 0 + Real.pi + z₀ * (2 * Real.pi) - base 0 + z * (2 * Real.pi) =
        ((2 * (z₀ + z) + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, abs_mul,
        abs_of_pos Real.pi_pos]
      have hodd : (1 : ℝ) ≤ |((2 * (z₀ + z) + 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (by omega)
      nlinarith [Real.pi_gt_three]
    · have e : ∀ y : ℤ, Real.pi ≠ y * (2 * Real.pi) := fun y hy => by
        have h2 : ((2 * y : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := mul_right_cancel₀ Real.pi_pos.ne'
          (by push_cast; linarith)
        have := Int.cast_inj.1 h2
        omega
      fin_cases j <;> fin_cases k <;> simp at hjk hz
      · exact e (-z - z₀) (by push_cast; linarith)
      · exact e (z - z₀) (by push_cast; linarith)
  set γ' : Fin 2 → ℝ → ℝ := fun k x => Function.invFun (ψ (comp k)) (γ k x) with hγ'
  have hopen : ∀ k, ∀ᶠ x in 𝓝 (0 : ℝ), γ k x ∈ range (ψ (comp k)) ∧
      ContDiffAt ℝ ∞ (γ k) x := fun k => by
    obtain ⟨ε, hε, hs⟩ := hγ k
    have hn : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    refine Filter.Eventually.and ((hs.contDiffAt hn).continuousAt.preimage_mem_nhds
      ((MonotoneInterpolation.isOpen_range_of_deriv_pos (hψ _) (hψ1 _)).mem_nhds ?_))
      (eventually_of_mem hn fun x hx => hs.contDiffAt (isOpen_Ioo.mem_nhds hx))
    rw [hγ0]
    exact ⟨base' k, hψb k⟩
  have hγ'0 : ∀ k, γ' k 0 = base' k := fun k => by
    simp only [γ', hγ0, ← hψb k, MonotoneInterpolation.invFun_apply (hψ1 _)]
  have hγ's : ∀ k, ∃ ε > 0, ContDiffOn ℝ ∞ (γ' k) (Ioo (-ε) ε) := fun k => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hopen k)
    refine ⟨ε, hε, fun x hx => ?_⟩
    obtain ⟨hr, hs⟩ := hball x (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt])
    exact ((MonotoneInterpolation.contDiffAt_invFun (hψ _) (hψ1 _) hr).comp x hs).contDiffWithinAt
  have hγ'1 : ∀ k, 0 < deriv (γ' k) 0 := fun k => by
    have h := MonotoneInterpolation.hasDerivAt_invFun (hψ (comp k)) (hψ1 _) (base' k)
    rw [hψb, ← hγ0] at h
    have h' : HasDerivAt (γ' k) _ 0 :=
      h.comp (0 : ℝ) ((hopen k).self_of_nhds.2.differentiableAt (by simp)).hasDerivAt
    rw [h'.deriv]
    exact mul_pos (inv_pos.2 (hψ1 _ _)) (hγ1 k)
  obtain ⟨L', φ, hL', hcar, hφ, hφ1, hφper, hφid, hφb, hgerm⟩ :=
    exists_germParam (L.reparam ψ hψ hψ1 hψper) comp base' γ' hγ's hγ'0 hγ'1 hsep'
  refine ⟨L', fun i t => ψ i (φ i t), base', fun i t => hL' i t,
    hcar.trans (L.carrier_reparam ψ hψ hψ1 hψper), fun i => (hψ i).comp (hφ i), fun i t => ?_,
    fun i t => by simp only [hφper, hψper], fun i hi t => by simp only [hφid i hi, hψid i hi],
    fun k => by simp only [hφb, hψb], hapart, fun k => ?_⟩
  · have h : HasDerivAt (fun t => ψ i (φ i t)) _ t :=
      (MonotoneInterpolation.hasDerivAt_of_contDiff (hψ i) _).comp t
        (MonotoneInterpolation.hasDerivAt_of_contDiff (hφ i) t)
    rw [h.deriv]
    exact mul_pos (hψ1 _ _) (hφ1 _ _)
  · filter_upwards [hgerm k, hopen k] with x hx hr
    rw [← hx, Link.reparam_apply, MonotoneInterpolation.apply_invFun hr.1]

end SeibergWitten.TorsionSide.BallCut

end
