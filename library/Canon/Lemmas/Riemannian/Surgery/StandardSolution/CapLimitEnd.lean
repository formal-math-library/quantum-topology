/-
Limits of pinched flows from nearly standard caps up to their lifetimes.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.PinchedLimit

/-!
# Cap flows up to their lifetimes

Pinched flows from nearly standard caps that last for times `L k → T` have limits on the closed
interval `[0, T]`, and along a subsequence the metrics at the last times tend to the limit at `T`
with all derivatives, uniformly on compact sets.  For `T > 0` the flows are rescaled in time by
`L k / T`; for `T = 0` their space derivatives are Lipschitz in time, uniformly in the sequence.

* `Riemannian.IsPinchedScaled.exists_subseq_lifetimes_of_pos`: times with a positive limit.
* `Riemannian.IsPinchedScaled.tendstoUniformlyOn_lifetimes_of_zero`: times that tend to zero.
* `Riemannian.IsPinchedScaled.exists_subseq_lifetimes`: the general case.
-/

open Set Filter
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)
open StandardCap (capCoord isMetricOn_capCoord)

/-- Factors that tend to one do not change a uniform limit that is bounded. -/
private theorem tendstoUniformlyOn_smul_one {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → α → E} {g : α → E} {S : Set α} {c : ℕ → ℝ} {M : ℝ}
    (h : TendstoUniformlyOn f g atTop S) (hc : Tendsto c atTop (𝓝 1))
    (hM : ∀ x ∈ S, ‖g x‖ ≤ M) : TendstoUniformlyOn (fun k x => c k • f k x) g atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hsmall : ∀ᶠ k in atTop, |c k - 1| * |M| < ε / 2 := by
    have h := (hc.sub_const 1).abs.mul_const |M|
    rw [sub_self, abs_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, hc.eventually (isOpen_Ioo.mem_nhds
      (show (1 : ℝ) ∈ Ioo 0 2 from ⟨one_pos, one_lt_two⟩)),
    Metric.tendstoUniformlyOn_iff.1 h (ε / 4) (by linarith)] with k h1 h2 h3 x hx
  have h4 := h3 x hx
  rw [dist_eq_norm, norm_sub_rev] at h4
  rw [dist_eq_norm, norm_sub_rev,
    show c k • f k x - g x = c k • (f k x - g x) + (c k - 1) • g x by
      rw [smul_sub, sub_smul, one_smul]
      abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2.1]
  nlinarith [norm_nonneg (f k x - g x), h2.2,
    mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self M)) (abs_nonneg (c k - 1))]

namespace IsPinchedScaled

variable {G : ℕ → ℝ → Space 3 → Form 3} {Q L : ℕ → ℝ} {C T : ℝ}

/-- **Times with a positive limit.** Along a subsequence there is a limit flow on `[0, T]` that
begins at the cap, to which the flows tend on the earlier times and at their last times. -/
theorem exists_subseq_lifetimes_of_pos (hp : IsPinchedScaled G Q L C) (hT : 0 < T)
    (hL : Tendsto L atTop (𝓝 T))
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ S, IsCompact S → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop S)
    (hQ : Tendsto Q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space 3 → Form 3), StrictMono φ ∧
      Coord.IsFlowOn H (Icc 0 T) univ ∧ H 0 = capCoord ∧
      (∀ t ∈ Icc 0 T, ∀ y u v, 0 ≤ H t y (curvature (H t) y u v v) u) ∧
      (∀ m, ∃ D, ∀ t ∈ Icc 0 T, ∀ y, Coord.derivSq (H t) m y ≤ D) ∧
      (∀ τ ∈ Ioo 0 T, ∀ S, IsCompact S → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ S)) ∧
      ∀ S, IsCompact S → ∀ l,
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G (φ k) (L (φ k))))
          (iteratedFDeriv ℝ l (H T)) atTop S := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ k in atTop, L k ∈ Ioo (T / 2) (2 * T) from
    hL.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
  set c : ℕ → ℝ := fun k => L (k + N) / T with hc
  have hcT : ∀ k, c k * T = L (k + N) := fun k => div_mul_cancel₀ _ hT.ne'
  have hc0 : ∀ k, 1 / 2 < c k ∧ c k < 2 := fun k => by
    obtain ⟨h1, h2⟩ := hN (k + N) (by omega)
    constructor <;> rw [hc]
    · rw [lt_div_iff₀ hT]; linarith
    · rw [div_lt_iff₀ hT]; linarith
  have hcpos : ∀ k, 0 < c k := fun k => lt_trans one_half_pos (hc0 k).1
  have hc1 : Tendsto c atTop (𝓝 1) := by
    simpa [hc, div_self hT.ne'] using (hL.comp (tendsto_add_atTop_nat N)).div_const T
  have hadd := tendsto_add_atTop_nat N
  set F : ℕ → ℝ → Space 3 → Form 3 := fun k t y => (c k)⁻¹ • G (k + N) (c k * t) y with hF
  have hIcc : ∀ k, ∀ t ∈ Icc 0 T, c k * t ∈ Icc 0 (L (k + N)) := fun k t ht =>
    ⟨mul_nonneg (hcpos k).le ht.1,
      (mul_le_mul_of_nonneg_left ht.2 (hcpos k).le).trans_eq (hcT k)⟩
  have hflowF : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (F k) (Icc 0 T) (Metric.ball 0 r) :=
    fun r => (hadd.eventually (hflow r)).mono fun k hk => hk.scale (hcpos k) (hIcc k)
  have hinitF : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (F k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop K := fun K hK l => by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_univ.1 isMetricOn_capCoord.contDiffOn).continuous_iteratedFDeriv
        (m := l) (WithTop.coe_le_coe.2 le_top)).continuousOn
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    refine (tendstoUniformlyOn_smul_one (f := fun k => iteratedFDeriv ℝ l (G (k + N) 0))
      (c := fun k => (c k)⁻¹) (fun u hu => hadd.eventually (hinit K hK l u hu))
      (by simpa using hc1.inv₀ one_ne_zero) hM).congr ?_
    filter_upwards [hadd.eventually (hflow R)] with k hk x hx
    simp only [hF, mul_zero]
    exact (iteratedFDeriv_const_smul_apply' (((hk.isMetricOn 0).contDiffOn.contDiffAt
      (Metric.isOpen_ball.mem_nhds (hR hx))).of_le (WithTop.coe_le_coe.2 le_top))).symm
  have hQF : Tendsto (fun k => Q (k + N) / c k) atTop atTop :=
    tendsto_atTop_mono' _ ((hadd.eventually (hQ.eventually_ge_atTop 0)).mono fun k hk =>
      show Q (k + N) * (1 / 2) ≤ Q (k + N) / c k by
        rw [le_div_iff₀ (hcpos k)]
        nlinarith [(hc0 k).2]) ((hQ.comp hadd).atTop_mul_const one_half_pos)
  have hpF : IsPinchedScaled F (fun k => Q (k + N) / c k) (fun _ => T) (2 * |C|) := fun r => by
    filter_upwards [hadd.eventually (hp r), hadd.eventually (hQ.eventually_ge_atTop 0)]
      with k hk hk0 t ht y hy
    obtain ⟨g, V, s, hg, hyV, hs, hpi, hR, he⟩ := hk _ (hIcc k t ht) y hy
    refine ⟨g, V, s, hg, hyV, hs, hpi, hR.trans ?_, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ (hcpos k)]
      nlinarith [mul_le_mul_of_nonneg_left (hc0 k).2.le (mul_nonneg (abs_nonneg C) hk0),
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hk0 (hcpos k).le)]
    · funext z
      simp only [hF, he, smul_smul, inv_mul_eq_div]
  have hTI : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  obtain ⟨φ, H, hφ, hH, hH0, hnn, hbd, hlim, -⟩ := exists_subseq_capFlows ordConnected_Icc
    (left_mem_Icc.2 hT.le) Icc_subset_Ici_self hTI hT
    (fun τ hτ _ r => (hflowF r).mono fun k hk => hk.mono (Icc_subset_Icc_right hτ.2)) hinitF
    (fun τ hτ _ m => by
      obtain ⟨D, hD⟩ := hpF.exists_derivSq_le hT (fun _ => ⟨hT, le_rfl⟩) hflowF hinitF hQF m
      exact ⟨D, fun r => (hD r).mono fun k hk t ht => hk t ⟨ht.1, ht.2.trans hτ.2⟩⟩)
    (fun τ hτ _ r ε hε => (hpF.eventually_neg_le_curvature hQF r hε).mono
      fun k hk t ht => hk t ⟨ht.1, ht.2.trans hτ.2⟩)
  have hcont : ∀ l, ContinuousOn (fun p : ℝ × Space 3 => iteratedFDeriv ℝ l (H p.1) p.2)
      (Icc 0 T ×ˢ univ) := fun l =>
    (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc hT) isOpen_univ
      hH.contDiffOn l).continuousOn
  -- the derivatives of `G` at the times `c t` are multiples of those of `F` at the times `t`
  have hA : ∀ S, IsCompact S → ∀ l, TendstoUniformlyOn
      (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (φ k + N) (c (φ k) * p.1)) p.2)
      (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 T ×ˢ S) := by
    intro S hS l
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
      ((hcont l).mono (prod_mono subset_rfl (subset_univ S)))
    obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
    refine (tendstoUniformlyOn_smul_one (c := fun k => c (φ k)) (hlim T hTI hT S hS l)
      (hc1.comp hφ.tendsto_atTop) hM).congr ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hflowF R)] with k hk p hp
    have e : G (φ k + N) (c (φ k) * p.1) = fun z => c (φ k) • F (φ k) p.1 z := by
      funext z
      simp only [hF, smul_smul, mul_inv_cancel₀ (hcpos _).ne', one_smul]
    simp only [e]
    exact (iteratedFDeriv_const_smul_apply' (((hk.isMetricOn p.1).contDiffOn.contDiffAt
      (Metric.isOpen_ball.mem_nhds (hR hp.2))).of_le (WithTop.coe_le_coe.2 le_top))).symm
  refine ⟨fun k => φ k + N, H, fun i j hij => Nat.add_lt_add_right (hφ hij) N, hH, hH0, hnn,
    fun m => hbd T hTI m, fun τ hτ S hS l => ?_, fun S hS l => ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod hS).uniformContinuousOn_of_continuous
        ((hcont l).mono (prod_mono subset_rfl (subset_univ S)))) (ε / 2) (half_pos hε)
    have h1 : ∀ᶠ k in atTop, |(c (φ k))⁻¹ - 1| * T < d := by
      have h := (((hc1.comp hφ.tendsto_atTop).inv₀ one_ne_zero).sub_const 1).abs.mul_const T
      simp only [inv_one, sub_self, abs_zero, zero_mul, Function.comp_apply] at h
      exact h.eventually (gt_mem_nhds hd)
    have h2 : ∀ᶠ k in atTop, τ / T < c (φ k) :=
      (hc1.comp hφ.tendsto_atTop).eventually (lt_mem_nhds ((div_lt_one hT).2 hτ.2))
    filter_upwards [h1, h2, Metric.tendstoUniformlyOn_iff.1 (hA S hS l) (ε / 2) (half_pos hε)]
      with k hk1 hk2 hk3 p hp
    have hs : p.1 / c (φ k) ∈ Icc 0 T := by
      refine ⟨div_nonneg hp.1.1 (hcpos _).le, (div_le_iff₀ (hcpos _)).2 ?_⟩
      rw [div_lt_iff₀ hT] at hk2
      linarith [hp.1.2]
    have hdist : dist (p.1, p.2) (p.1 / c (φ k), p.2) < d := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm,
        show p.1 / c (φ k) - p.1 = ((c (φ k))⁻¹ - 1) * p.1 by ring, abs_mul,
        abs_of_nonneg hp.1.1]
      exact (mul_le_mul_of_nonneg_left (hp.1.2.trans hτ.2.le) (abs_nonneg _)).trans_lt hk1
    have h4 := huc (p.1, p.2) ⟨⟨hp.1.1, hp.1.2.trans hτ.2.le⟩, hp.2⟩ (p.1 / c (φ k), p.2)
      ⟨hs, hp.2⟩ hdist
    have h5 := hk3 (p.1 / c (φ k), p.2) ⟨hs, hp.2⟩
    simp only [mul_div_cancel₀ _ (hcpos (φ k)).ne'] at h5
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hA S hS l) ε hε] with k hk y hy
    have h := hk (T, y) ⟨hTI, hy⟩
    simp only [hcT] at h
    exact h

/-- **Times that tend to zero.** The metrics at the last times tend to the cap. -/
theorem tendstoUniformlyOn_lifetimes_of_zero (hp : IsPinchedScaled G Q L C)
    (hL0 : ∀ k, 0 < L k) (hL : Tendsto L atTop (𝓝 0))
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ S, IsCompact S → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop S)
    (hQ : Tendsto Q atTop atTop) {S : Set (Space 3)} (hS : IsCompact S) (l : ℕ) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k (L k)))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop S := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball 0
  obtain ⟨τ, hτ⟩ := hL.bddAbove_range
  have hL' : ∀ k, 0 < L k ∧ L k ≤ max τ 1 := fun k =>
    ⟨hL0 k, (hτ ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  have hcap := isMetricOn_capCoord (E := Space 3)
  obtain ⟨a, ha, ha'⟩ := Coord.exists_bounds_of_isMetricOn hcap hS (subset_univ S)
  have hlow : ∀ᶠ k in atTop, ∀ y ∈ S, ∀ v, a / 2 * ‖v‖ ^ 2 ≤ G k 0 y v v := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hinit S hS 0) (a / 2) (half_pos ha)]
      with k hk y hy v
    have h1 := hk y hy
    rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
    have h2 := (capCoord y - G k 0 y).le_opNorm₂ v v
    rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs] at h2
    have h4 := (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1.le (norm_nonneg v)) (norm_nonneg v)))
    nlinarith [(ha' y hy v).1]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hflow R).and hlow)
  obtain ⟨-, hlip⟩ := Coord.IsFlowOn.exists_bound_uniform (ι := {k : ℕ // N ≤ k})
    (G := fun k => G k.1) (T := fun k => L k.1) (b := 0) (t₀ := 0) (len := max τ 1)
    (fun k => (hN k k.2).1) (fun _ => ordConnected_Icc) (fun k => hL0 k.1)
    (fun k => by linarith [(hL' k.1).2]) (fun _ => subset_rfl) hR
    (fun k => left_mem_Icc.2 (hL0 k.1).le) ⟨a / 2, half_pos ha, fun k => (hN k k.2).2⟩
    (fun j => by
      obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
        ((contDiffOn_univ.1 hcap.contDiffOn).continuous_iteratedFDeriv
          (m := j) (WithTop.coe_le_coe.2 le_top)).continuousOn
      obtain ⟨D, hD⟩ := Coord.exists_bound_ge
        (f := fun k y => ‖iteratedFDeriv ℝ j (G k 0) y‖) (N := N) hS (fun k hk => by
          have hm := (hN k hk).1.isMetricOn 0
          exact (((hm.contDiffOn.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top)
            hm.isOpen.uniqueDiffOn).congr fun z hz =>
              (iteratedFDerivWithin_of_isOpen j hm.isOpen hz).symm).mono hR).norm)
        ⟨M + 1, (Metric.tendstoUniformlyOn_iff.1 (hinit S hS j) 1 one_pos).mono fun k hk y hy => by
          have h1 := hk y hy
          rw [dist_eq_norm, norm_sub_rev] at h1
          linarith [hM y hy, norm_le_insert' (iteratedFDeriv ℝ j (G k 0) y)
            (iteratedFDeriv ℝ j (capCoord (E := Space 3)) y)]⟩
      exact ⟨D, fun k y hy => hD k.1 k.2 y hy⟩)
    (fun m => by
      obtain ⟨D, hD⟩ := hp.exists_derivSq_le (lt_max_of_lt_right one_pos) hL' hflow hinit hQ m
      -- a common parameter for the intervals of time
      obtain ⟨D', hD'⟩ := Coord.exists_bound_ge (N := N)
        (f := fun k (p : ℝ × Space 3) => Coord.compSq (G k (L k * p.1))
          (Coord.covIter (G k (L k * p.1)) m (Coord.ricComp (G k (L k * p.1)))) p.2)
        (S := Icc (0 : ℝ) 1 ×ˢ S) (isCompact_Icc.prod hS) (fun k hk => by
          have hF := (hN k hk).1.isMetricFamilyOn ordConnected_Icc (nontrivial_of_mem_mem_ne
            (left_mem_Icc.2 (hL0 k).le) (right_mem_Icc.2 (hL0 k).le) (hL0 k).ne)
          have hs := hF.contDiffOn_covIter (S := fun s => Coord.ricComp (G k s))
            (fun a => hF.contDiffOn_ric (a 0) (a 1)) m
          refine (hF.contDiffOn_compInner (S := fun s => Coord.covIter (G k s) m
            (Coord.ricComp (G k s))) (S' := fun s => Coord.covIter (G k s) m
              (Coord.ricComp (G k s))) hs hs).continuousOn.comp
            (f := fun p : ℝ × Space 3 => (L k * p.1, p.2))
            ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
            fun p hp => ⟨⟨mul_nonneg (hL0 k).le hp.1.1, mul_le_of_le_one_right (hL0 k).le hp.1.2⟩,
              hR hp.2⟩)
        ⟨(3 : ℝ) ^ 2 * D, ((hD R).and (hflow R)).mono fun k hk p hp => by
          refine (Coord.compSq_covIter_ricComp_le (hk.2.isMetricOn _) (hR hp.2) m).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (hk.1 _ ⟨mul_nonneg (hL0 k).le hp.1.1,
            mul_le_of_le_one_right (hL0 k).le hp.1.2⟩ p.2 (hR hp.2)) (by norm_num)⟩
      refine ⟨D', fun k t ht y hy => ?_⟩
      have h := hD' k.1 k.2 (t / L k.1, y)
        ⟨⟨div_nonneg ht.1 (hL0 k.1).le, (div_le_one (hL0 k.1)).2 ht.2⟩, hy⟩
      simp only [mul_div_cancel₀ _ (hL0 k.1).ne'] at h
      exact h)
  obtain ⟨D, hD⟩ := hlip l
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hsmall : ∀ᶠ k in atTop, D * |L k - 0| < ε / 2 := by
    have h := ((hL.sub_const 0).abs).const_mul D
    rw [sub_zero, abs_zero, mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, eventually_ge_atTop N,
    Metric.tendstoUniformlyOn_iff.1 (hinit S hS l) (ε / 2) (half_pos hε)] with k h1 hk h2 y hy
  have h3 := (hD ⟨k, hk⟩ y hy).2 0 (left_mem_Icc.2 (hL0 k).le) (L k) (right_mem_Icc.2 (hL0 k).le)
  rw [← dist_eq_norm, dist_comm] at h3
  exact (dist_triangle _ _ _).trans_lt (add_lt_of_lt_sub_left (by linarith [h2 y hy]))

/-- **Flows from nearly standard caps up to their lifetimes.** Along a subsequence the metrics at
the last times `L k → T` tend to a metric `H T` of bounded curvature; it is the cap for `T = 0` and
the value at `T` of the limit, a standard solution, for `T > 0`. -/
theorem exists_subseq_lifetimes (hp : IsPinchedScaled G Q L C) (hL0 : ∀ k, 0 ≤ L k)
    (hL : Tendsto L atTop (𝓝 T))
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ S, IsCompact S → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop S)
    (hQ : Tendsto Q atTop atTop) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space 3 → Form 3), StrictMono φ ∧ H 0 = capCoord ∧
      IsMetricOn (H T) univ ∧
      (0 < T → Coord.IsFlowOn H (Icc 0 T) univ ∧ IsStandardSolution H T ∧
        ∀ τ ∈ Ioo 0 T, ∀ S, IsCompact S → ∀ l,
          TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
            (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ S)) ∧
      (∃ K, ∀ t ∈ Icc 0 T, ∀ y, Coord.derivSq (H t) 0 y ≤ K) ∧
      (∀ S, IsCompact S → ∀ l,
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G (φ k) (L (φ k))))
          (iteratedFDeriv ℝ l (H T)) atTop S) ∧
      ∀ y, TendstoNear atTop (fun k => G (φ k) (L (φ k))) (H T) y := by
  obtain ⟨φ, H, hφ, h0, hm, hsol, hbd, hend⟩ : ∃ (φ : ℕ → ℕ) (H : ℝ → Space 3 → Form 3),
      StrictMono φ ∧ H 0 = capCoord ∧ IsMetricOn (H T) univ ∧
      (0 < T → Coord.IsFlowOn H (Icc 0 T) univ ∧ IsStandardSolution H T ∧
        ∀ τ ∈ Ioo 0 T, ∀ S, IsCompact S → ∀ l,
          TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
            (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ S)) ∧
      (∃ K, ∀ t ∈ Icc 0 T, ∀ y, Coord.derivSq (H t) 0 y ≤ K) ∧
      ∀ S, IsCompact S → ∀ l,
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G (φ k) (L (φ k))))
          (iteratedFDeriv ℝ l (H T)) atTop S := by
    rcases (ge_of_tendsto' hL hL0).eq_or_lt with rfl | hT
    · obtain ⟨K, hK⟩ := StandardCap.exists_derivSq_capCoord_le (n := 3) 0
      refine (?_ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ S, IsCompact S → ∀ l,
          TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G (φ k) (L (φ k))))
            (iteratedFDeriv ℝ l (capCoord (E := Space 3))) atTop S).elim fun φ hφ =>
        ⟨φ, fun _ => capCoord, hφ.1, rfl, isMetricOn_capCoord, fun h => absurd h (lt_irrefl 0),
          ⟨K, fun _ _ => hK⟩, hφ.2⟩
      by_cases hz : ∃ᶠ k in atTop, L k = 0
      · obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hz
        exact ⟨φ, hφ, fun S hS l u hu => (hφ.tendsto_atTop.eventually (hinit S hS l u hu)).mono
          fun k hk y hy => by simpa only [hφ'] using hk y hy⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hz)
      have hadd := tendsto_add_atTop_nat N
      exact ⟨fun k => k + N, fun i j hij => Nat.add_lt_add_right hij N, fun S hS l =>
        tendstoUniformlyOn_lifetimes_of_zero (G := fun k => G (k + N)) (Q := fun k => Q (k + N))
          (L := fun k => L (k + N)) (fun r => hadd.eventually (hp r))
          (fun k => (hL0 _).lt_of_ne' (hN _ (Nat.le_add_left N k))) (hL.comp hadd)
          (fun r => hadd.eventually (hflow r))
          (fun K hK j u hu => hadd.eventually (hinit K hK j u hu)) (hQ.comp hadd) hS l⟩
    · obtain ⟨φ, H, hφ, hH, h0, hnn, hbd, hlim, hend⟩ :=
        hp.exists_subseq_lifetimes_of_pos hT hL hflow hinit hQ
      refine ⟨φ, H, hφ, h0, hH.isMetricOn T, fun _ => ⟨hH, ⟨hT, hH.mono Ico_subset_Icc_self, h0,
        fun t ht => hnn t (Ico_subset_Icc_self ht), fun τ hτ m => ?_⟩, hlim⟩, hbd 0, hend⟩
      exact (hbd m).imp fun D hD t ht => hD t ⟨ht.1, ht.2.trans hτ.le⟩
  exact ⟨φ, H, hφ, h0, hm, hsol, hbd, hend, fun y => tendstoNear_of_exhausting
    (contDiffOn_univ.1 hm.contDiffOn)
    (fun r => (hφ.tendsto_atTop.eventually (hflow r)).mono fun k hk => hk.isMetricOn _) hend y⟩

end IsPinchedScaled

end Riemannian
