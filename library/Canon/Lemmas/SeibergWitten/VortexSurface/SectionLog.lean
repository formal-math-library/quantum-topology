/-
Logarithms of sections of the spinor line bundle in tubes about closed orbits.
-/
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeBound
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Logarithms of sections in tubes

Periodic functions without zeros in a tube about a closed orbit are phases that turn along the
orbit, times exponentials of functions with bounded derivatives. So near a multiple core a section
with zeros on a current is a power of the coordinate times such functions.

## Main results

* `SeibergWitten.VortexSurface.exists_log_path`: functions in a tube.
* `SeibergWitten.VortexSurface.exists_log_core`: sections near a multiple core.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

section Log

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {g : E → ℂ}

/-- **Logarithms of functions** without zeros on star-shaped sets. -/
theorem exists_log_of_starConvex (hU : IsOpen U) {a : E} (ha : StarConvex ℝ a U) (hne : U.Nonempty)
    (hg : ContDiffOn ℝ ∞ g U) (h0 : ∀ x ∈ U, g x ≠ 0) :
    ∃ L : E → ℂ, ContDiffOn ℝ ∞ L U ∧ ∀ x ∈ U, exp (L x) = g x := by
  have hs : IsSimplyConnected U :=
    have := ha.contractibleSpace hne
    SimplyConnectedSpace.ofContractible U
  obtain ⟨L, h1, h2⟩ := exists_continuousOn_eqOn_exp_comp hs hU hg.continuousOn
    (fun ⟨x, hx, h⟩ => h0 x hx h)
  exact ⟨L, fun x hx => (Lasagna.contDiffAt_of_exp_eq
    (h1.continuousAt (hU.mem_nhds hx)) (hg.contDiffAt (hU.mem_nhds hx))
    (by filter_upwards [hU.mem_nhds hx] with y hy using h2 hy)).contDiffWithinAt, h2⟩

/-- **Logarithms of periodic functions** without zeros on convex sets. -/
theorem exists_log_of_periodic (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hg : ContDiffOn ℝ ∞ g U) (h0 : ∀ x ∈ U, g x ≠ 0) {v : E}
    (hv : ∀ x ∈ U, x + v ∈ U ∧ g (x + v) = g x) :
    ∃ (n : ℤ) (L : E → ℂ), ContDiffOn ℝ ∞ L U ∧
      ∀ x ∈ U, exp (L x) = g x ∧ L (x + v) = L x + n * (2 * Real.pi * I) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨L, h1, h2⟩ := exists_log_of_starConvex hU (hc.starConvex ha) ⟨a, ha⟩ hg h0
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hc.isPreconnected (φ := fun x => L (x + v))
    (h1.continuousOn.comp (by fun_prop) fun x hx => (hv x hx).1) h1.continuousOn (fun x hx =>
      (h2 _ (hv x hx).1).trans ((hv x hx).2.trans (h2 x hx).symm)) ha
  exact ⟨n, L, h1, fun x hx => ⟨h2 x hx, hn x hx⟩⟩

end Log

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [T2Space Y]

include he

omit [T2Space Y] in
/-- The logarithm of a function with values in a half plane. -/
theorem hasBoundedDerivs_log {q : ℝ → Y → ℂ}
    (hq : HasBoundedDerivs e q) {d : ℝ} (hd : 0 < d) (h : ∀ t y, d ≤ (q t y).re) :
    HasBoundedDerivs e fun t y => log (q t y) := by
  set Φ : ℂ → ℂ := fun z => Real.smoothTransition (2 * z.re / d - 1) • log z
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : 0 < z.re
    · refine (Real.smoothTransition.contDiff.comp (((contDiff_const.mul
        reCLM.contDiff).div_const d).sub contDiff_const)).contDiffAt.smul
          ((contDiffAt_log (.inl hz)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_re.continuousAt.eventually_lt_const
        (show z.re < d / 2 by linarith)] with w hw
      simp only [Φ]
      rw [Real.smoothTransition.zero_of_nonpos, zero_smul]
      rw [sub_nonpos, div_le_one hd]
      linarith
  have h1 : (fun t y => log (q t y)) = fun t y => Φ (q t y) := by
    funext t y
    simp only [Φ]
    rw [Real.smoothTransition.one_of_one_le, one_smul]
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith [h t y]
  rw [h1]
  exact hq.comp he hΦ

/-- **Logarithms in a tube.** -/
theorem exists_log_path (T : LinearTube e) {a a' R R' : ℝ} (ha : 0 < a' ∧ a' < a)
    (hR : 0 < R' ∧ R' < R) (hRT : R ≤ T.radius) {g : ℝ × ℝ × ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g {x | |x.1| < a ∧ ‖x.2.2‖ < R})
    (h0 : ∀ x, |x.1| < a → ‖x.2.2‖ < R → g x ≠ 0)
    (hp : ∀ s t z, g (s, t + T.period, z) = g (s, t, z)) :
    ∃ (n : ℤ) (f : ℝ → Y → ℂ), HasBoundedDerivs e f ∧ ∀ s (p : ℝ × ℂ), |s| ≤ a' → ‖p.2‖ ≤ R' →
      g (s, p) = exp (f s (T p)) * exp (2 * Real.pi * I * n * p.1 / T.period) := by
  set U : Set (ℝ × ℝ × ℂ) := {x | |x.1| < a ∧ ‖x.2.2‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.snd.norm continuous_const)
  have hUc : Convex ℝ U := fun x hx y hy s t hs ht hst => by
    have h1 := convex_ball (0 : ℝ) a (mem_ball_zero_iff.2 hx.1) (mem_ball_zero_iff.2 hy.1) hs ht hst
    have h2 := convex_ball (0 : ℂ) R (mem_ball_zero_iff.2 hx.2) (mem_ball_zero_iff.2 hy.2) hs ht hst
    exact ⟨mem_ball_zero_iff.1 h1, mem_ball_zero_iff.1 h2⟩
  obtain ⟨n, L, hL, h1⟩ := exists_log_of_periodic hU hUc
    ⟨0, by simpa using ha.1.trans ha.2, by simpa using hR.1.trans hR.2⟩ hg
    (fun x hx => h0 x hx.1 hx.2) (v := (0, T.period, 0)) fun x hx => ⟨by simpa [U] using hx, by
      simpa [Prod.add_def] using hp x.1 x.2.1 x.2.2⟩
  obtain ⟨a'', ha1, ha2⟩ := exists_between ha.2
  obtain ⟨R'', hR1, hR2⟩ := exists_between hR.2
  set β : ContDiffBump (0 : ℝ) := ⟨a', a'', ha.1, ha1⟩
  set ψ : ContDiffBump (0 : ℂ) := ⟨R', R'', hR.1, hR1⟩
  set F : ℝ × ℝ × ℂ → ℂ := fun x =>
    (β x.1 * ψ x.2.2) • (L x - 2 * Real.pi * I * n * x.2.1 / T.period)
  have h2 (x : ℝ × ℝ × ℂ) (hx : a'' < |x.1| ∨ R'' < ‖x.2.2‖) : F x = 0 := by
    simp only [F]
    rcases hx with hx | hx
    · rw [β.zero_of_le_dist (by simpa using hx.le), zero_mul, zero_smul]
    · rw [ψ.zero_of_le_dist (by simpa using hx.le), mul_zero, zero_smul]
  have h3 (x : ℝ × ℝ × ℂ) (hx : x ∉ U) : F =ᶠ[𝓝 x] 0 := by
    have h3 : a'' < |x.1| ∨ R'' < ‖x.2.2‖ := by
      by_contra! h3
      exact hx ⟨h3.1.trans_lt ha2, h3.2.trans_lt hR2⟩
    filter_upwards [((isOpen_lt continuous_const continuous_fst.abs).union
      (isOpen_lt continuous_const continuous_snd.snd.norm)).mem_nhds h3] with x hx using h2 x hx
  have h4 : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · refine ((β.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp (by fun_prop))).contDiffAt.smul
        ((hL.contDiffAt (hU.mem_nhds hx)).sub ((contDiff_const.mul
          (ofRealCLM.contDiff.comp contDiff_snd.fst)).div_const _).contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (h3 x hx)
  have h5 (s t : ℝ) (z : ℂ) : F (s, t + T.period, z) = F (s, t, z) := by
    by_cases hx : (s, t, z) ∈ U
    · have h5 := (h1 _ hx).2
      have h6 : (T.period : ℂ) ≠ 0 := ofReal_ne_zero.2 T.period_pos.ne'
      simp only [Prod.mk_add_mk, add_zero] at h5
      simp only [F, h5]
      congr 1
      push_cast
      field_simp
      ring
    · rw [(h3 _ hx).eq_of_nhds, (h3 _ fun h => hx (by simpa [U] using h)).eq_of_nhds]
      rfl
  refine ⟨n, fun s => T.extend fun p => F (s, p), hasBoundedDerivs_extend he T (hR2.trans_le hRT) h5
    (fun x hx => h2 x (.inr hx)) h4 fun N => ?_, fun s p hs hp' => ?_⟩
  · refine .of_eventuallyEq_zero (fun _ _ => zero_le_one) (.of_invariant isOpen_univ h4.contDiffOn
      ((isCompact_Icc (a := -a) (b := a)).prod ((isCompact_Icc (a := 0) (b := T.period)).prod
        (isCompact_closedBall (0 : ℂ) R))) (subset_univ _) (S := U) fun x hx => ?_)
          fun x _ => h3 x
    refine ⟨(0, toIcoDiv T.period_pos 0 x.2.1 * T.period, 0), ⟨?_, ?_, ?_⟩, fun y => ?_⟩
    · simpa using abs_le.1 hx.1.le
    · have h6 := toIcoMod_mem_Ico T.period_pos 0 x.2.1
      rw [zero_add, toIcoMod, zsmul_eq_mul] at h6
      exact Ico_subset_Icc_self h6
    · simpa using hx.2.le
    · have h6 : Function.Periodic (fun t => F (y.1, t, y.2.2)) T.period := fun t => h5 _ _ _
      simpa [Prod.add_def] using h6.int_mul (toIcoDiv T.period_pos 0 x.2.1) y.2.1
  · have h6 : (s, p) ∈ U := ⟨hs.trans_lt ha.2, hp'.trans_lt hR.2⟩
    have h7 : F (s, p) = L (s, p) - 2 * Real.pi * I * n * p.1 / T.period := by
      simp only [F]
      rw [β.one_of_mem_closedBall (by simpa using hs), ψ.one_of_mem_closedBall (by simpa using hp'),
        mul_one, one_smul]
    have h8 : T.extend (fun p => F (s, p)) (T p) = F (s, p) :=
      T.extend_apply (h5 s) ((hp'.trans_lt hR.2).trans_le hRT)
    change g (s, p) = exp (T.extend (fun p => F (s, p)) (T p)) * _
    rw [h8, h7, ← exp_add, sub_add_cancel, (h1 _ h6).1]

omit [IsManifold (𝓡 3) ∞ Y] he in
/-- The complex function of a spinor in a tube. -/
theorem firstValue_orbitSpinor (z : ℂ) : firstValue (orbitSpinor z) = z := by
  rw [firstValue_apply]
  exact Complex.ext rfl (neg_neg z.im)

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*}
  {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]}

omit he in
/-- **Logarithms near a core** of a section. -/
theorem exists_log_core {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {i : ι} (hσ : ∀ s t, IsMovingSectionAt he u T k C v σ (s, T i (t, 0))) (hk : k i ≠ 0) (a : ℝ) :
    ∃ (n : ℤ) (f : ℝ → Y → ℂ) (r : ℝ), 0 < r ∧ r < (T i).radius ∧ HasBoundedDerivs e f ∧
      ∀ s (p : ℝ × ℂ), |s| ≤ a → ‖p.2‖ ≤ r → σ s (T i p) = orbitSpinor (exp (f s (T i p)) *
        (exp (2 * Real.pi * I * n * p.1 / (T i).period) * p.2 ^ k i)) := by
  choose f hf0 hf using fun s t => (hσ s t).exists_eq i t hk rfl
  set g : ℝ × ℝ × ℂ → ℂ := fun x =>
    limUnder (𝓝[≠] x.2.2) fun z => firstValue ((T i).pull (σ x.1) (x.2.1, z)) / z ^ k i
  have hi := (T i).radius_pos
  have hP := (T i).period_pos
  -- the function has the normal form near the core
  have h1 (s t : ℝ) : ∀ᶠ x in 𝓝 (s, t, (0 : ℂ)), ContDiffAt ℝ ∞ g x ∧ g x ≠ 0 ∧
      σ x.1 (T i x.2) = orbitSpinor (g x * x.2.2 ^ k i) := by
    have h1 : ∀ᶠ x in 𝓝 (s, t, (0 : ℂ)), g x = f s t x := by
      filter_upwards [eventually_eventually_nhds.2 (hf s t),
        continuousAt_snd.snd.norm.eventually_lt_const
          (show ‖((s, t, 0) : ℝ × ℝ × ℂ).2.2‖ < (T i).radius by simpa using hi)] with x hx hx'
      refine Tendsto.limUnder_eq ?_
      have h2 : ContinuousAt (fun z : ℂ => f s t (x.1, x.2.1, z)) x.2.2 :=
        ContinuousAt.comp (f := fun z : ℂ => (x.1, x.2.1, z)) hx.self_of_nhds.1.continuousAt
          (by fun_prop)
      refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have h3 : ContinuousAt (fun z : ℂ => (x.1, x.2.1, z)) x.2.2 := by fun_prop
      have h4 : ∀ᶠ z in 𝓝[≠] x.2.2, z ≠ 0 := by
        by_cases h : x.2.2 = 0
        · rw [h]
          exact self_mem_nhdsWithin
        · exact (continuousAt_id.eventually_ne h).filter_mono nhdsWithin_le_nhds
      filter_upwards [h4, (h3.eventually hx).filter_mono nhdsWithin_le_nhds,
        (continuousAt_id.norm.eventually_lt_const hx').filter_mono nhdsWithin_le_nhds]
        with z h5 h6 h7
      rw [(T i).pull_apply h7, h6.2, firstValue_orbitSpinor,
        mul_div_cancel_right₀ _ (pow_ne_zero _ h5)]
    filter_upwards [eventually_eventually_nhds.2 h1, hf s t,
      (hf s t).self_of_nhds.1.continuousAt.eventually_ne (hf0 s t)] with x h2 h3 h4
    exact ⟨h3.1.congr_of_eventuallyEq h2, h2.self_of_nhds ▸ h4, h2.self_of_nhds ▸ h3.2⟩
  have h2 (s t : ℝ) (z : ℂ) : g (s, t + (T i).period, z) = g (s, t, z) := by
    simp only [g, (T i).pull_add_period]
  have h3 := ((isCompact_Icc (a := -(|a| + 2)) (b := |a| + 2)).prod (isCompact_Icc (a := 0)
    (b := (T i).period))).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ)) (P := fun z q =>
      ContDiffAt ℝ ∞ g (q.1, q.2, z) ∧ g (q.1, q.2, z) ≠ 0 ∧
        σ q.1 (T i (q.2, z)) = orbitSpinor (g (q.1, q.2, z) * z ^ k i)) fun q _ => by
      have h3 : Continuous fun w : ℂ × ℝ × ℝ => (w.2.1, w.2.2, w.1) := by fun_prop
      exact (h3.tendsto (0, q)).eventually (h1 q.1 q.2)
  obtain ⟨R, hR, hR'⟩ := Metric.eventually_nhds_iff.1 h3
  have h4 (x : ℝ × ℝ × ℂ) (hx : |x.1| < |a| + 2) (hx' : ‖x.2.2‖ < min R (T i).radius) :
      ContDiffAt ℝ ∞ g x ∧ g x ≠ 0 ∧ σ x.1 (T i x.2) = orbitSpinor (g x * x.2.2 ^ k i) := by
    set n := toIcoDiv hP 0 x.2.1
    have h4 := toIcoMod_mem_Ico hP 0 x.2.1
    rw [zero_add, toIcoMod, zsmul_eq_mul] at h4
    obtain ⟨h5, h6, h7⟩ := hR' (by simpa using hx'.trans_le (min_le_left _ _))
      (x.1, x.2.1 - n * (T i).period) ⟨abs_le.1 hx.le, Ico_subset_Icc_self h4⟩
    have h8 (y : ℝ × ℝ × ℂ) : g (y.1, y.2.1 - n * (T i).period, y.2.2) = g y := by
      have h8 : Function.Periodic (fun t => g (y.1, t, y.2.2)) (T i).period := fun t => h2 _ _ _
      exact h8.sub_int_mul_eq n
    have h9 := (T i).apply_add_int_mul (p := x.2) (-n) (hx'.trans_le (min_le_right _ _))
    refine ⟨?_, h8 x ▸ h6, ?_⟩
    · have h10 : ContDiffAt ℝ ∞
          (fun y : ℝ × ℝ × ℂ => (y.1, y.2.1 - n * (T i).period, y.2.2)) x := by fun_prop
      simpa only [Function.comp_def, h8] using ContDiffAt.comp x h5 h10
    · rw [← h8 x, ← h7, ← h9]
      simp [sub_eq_add_neg]
  obtain ⟨n, f, h5, h6⟩ := exists_log_path he (T i) (a := |a| + 2) (a' := |a| + 1)
    (R := min R (T i).radius) (R' := min R (T i).radius / 2) ⟨by positivity, by linarith⟩
      ⟨by positivity, half_lt_self (by positivity)⟩ (min_le_right _ _)
        (fun x hx => (h4 x hx.1 hx.2).1.contDiffWithinAt) (fun x hx hx' => (h4 x hx hx').2.1) h2
  have h7 : min R (T i).radius / 2 < min R (T i).radius := half_lt_self (by positivity)
  refine ⟨n, f, min R (T i).radius / 2, by positivity, h7.trans_le (min_le_right _ _), h5,
    fun s p hs hp => ?_⟩
  rw [(h4 (s, p) (by linarith [le_abs_self a]) (hp.trans_lt h7)).2.2,
    h6 s p (by linarith [le_abs_self a]) hp, mul_assoc]

end SeibergWitten.VortexSurface
