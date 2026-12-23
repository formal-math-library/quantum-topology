import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Tangential
import Mathlib.Analysis.ODE.Gronwall

/-!
# Continuous dependence of solutions on coefficients

Solutions whose coefficients converge uniformly on a compact interval and whose values at its left
end converge have converging values, also when the left end is a simple pole and the solutions
are the tangential ones.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {ι : Type*} {l : Filter ι}

/-- Grönwall's estimate for two linear equations. -/
theorem norm_sub_le_gronwallBound {κ₁ κ₂ G₁ G₂ : ℝ → 𝔸} {a b δ K M e : ℝ} (he : 0 ≤ e)
    (h₁ : IsSolutionOn κ₁ G₁ (Icc a b)) (h₂ : IsSolutionOn κ₂ G₂ (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖κ₁ t‖ ≤ K) (he' : ∀ t ∈ Icc a b, ‖κ₁ t - κ₂ t‖ ≤ e)
    (hM : ∀ t ∈ Icc a b, ‖G₂ t‖ ≤ M) (hδ : ‖G₁ a - G₂ a‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖G₁ t - G₂ t‖ ≤ gronwallBound δ K (e * M) (t - a) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => G₁ u - G₂ u)
      (κ₁ t * (G₁ t - G₂ t) + (κ₁ t - κ₂ t) * G₂ t) t := fun t ht =>
    ((h₁ t ht).sub (h₂ t ht)).congr_deriv (by noncomm_ring)
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) hδ (fun u hu => ?_) t ht
  have hu' := Ico_subset_Icc_self hu
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK u hu') (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul (he' u hu') (hM u hu') (norm_nonneg _) he)))

/-- Values of solutions with uniformly converging coefficients and converging initial values
converge. -/
theorem tendsto_solution {κ : ι → ℝ → 𝔸} {G : ι → ℝ → 𝔸} {κ₀ G₀ : ℝ → 𝔸} {a b : ℝ}
    (hG : ∀ᶠ i in l, IsSolutionOn (κ i) (G i) (Icc a b)) (hG₀ : IsSolutionOn κ₀ G₀ (Icc a b))
    (hκ₀ : ContinuousOn κ₀ (Icc a b)) {e : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (he' : ∀ᶠ i in l, ∀ t ∈ Icc a b, ‖κ i t - κ₀ t‖ ≤ e i)
    (h0 : Tendsto (fun i => G i a) l (𝓝 (G₀ a))) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun i => G i t) l (𝓝 (G₀ t)) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG₀.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
  have hK' : (K + 1 : ℝ) ≠ 0 := by linarith
  have hlim : Tendsto (fun i => gronwallBound ‖G i a - G₀ a‖ (K + 1) (e i * M) (t - a)) l
      (𝓝 0) := by
    simp only [gronwallBound_of_K_ne_0 hK']
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 h0).mul_const
        (Real.exp ((K + 1) * (t - a)))).add
      (((he.mul_const M).div_const (K + 1)).mul_const (Real.exp ((K + 1) * (t - a)) - 1))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [hG, he', he.eventually (eventually_le_nhds zero_lt_one)] with i hi hi' hi1
  refine norm_sub_le_gronwallBound ((norm_nonneg _).trans (hi' t ht)) hi hG₀ (fun u hu => ?_)
    hi' hM le_rfl ht
  calc ‖κ i u‖ = ‖κ₀ u + (κ i u - κ₀ u)‖ := by rw [add_sub_cancel]
    _ ≤ K + 1 := (norm_add_le _ _).trans (add_le_add (hK u hu) ((hi' u hu).trans hi1))

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {n : ℕ}

/-- Conjugation by `(u ^ 2) ^ C`, against the velocity of `u ↦ u ^ 2`, costs at most a constant. -/
theorem exists_norm_squareConj_le (h : IsNilpotentSpace I n) {C : 𝔸} (hC : C ∈ I) :
    ∃ L, 0 ≤ L ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ r : 𝔸,
      ‖(2 * u) • (logExp (-C) (u * u) * r * logExp C (u * u))‖ ≤ L * ‖r‖ := by
  obtain ⟨L, hL0, hL⟩ := h.exists_norm_logConj_le hC
  refine ⟨2 * L, by positivity, fun u hu hu1 r => ?_⟩
  have huu : 0 < u * u := mul_pos hu hu
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  refine (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hL (u * u) huu (by nlinarith) r))
    (by linarith)).trans_eq ?_
  · simp [logExp]
  · rw [Real.rpow_neg huu.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hu.le]
    field_simp

/-- Tangential solutions with uniformly converging regular parts converge. -/
theorem tendsto_tangential (h : IsNilpotentSpace I n) {C : 𝔸} (hC : C ∈ I)
    {R : ι → ℝ → 𝔸} {G : ι → ℝ → 𝔸} {R₀ G₀ : ℝ → 𝔸} {b t : ℝ}
    (hG : ∀ᶠ i in l, IsTangentialSolution C (R i) (G i) b)
    (hG₀ : IsTangentialSolution C R₀ G₀ b) (hR₀ : ContinuousOn R₀ (Ico 0 b))
    (ht : t ∈ Ioo 0 b) (ht1 : t ≤ 1) {e : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (he' : ∀ᶠ i in l, ∀ u ∈ Ioc 0 t, ‖R i u - R₀ u‖ ≤ e i) :
    Tendsto (fun i => G i t) l (𝓝 (G₀ t)) := by
  set c := Real.sqrt t with hc_def
  have hc0 : 0 < c := Real.sqrt_pos.2 ht.1
  have hcc : c * c = t := Real.mul_self_sqrt ht.1.le
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 ht1
  have hsq : ∀ u ∈ Ioc 0 c, u * u ∈ Ioc 0 t := fun u hu =>
    ⟨mul_pos hu.1 hu.1, hcc ▸ mul_le_mul hu.2 hu.2 hu.1.le hc0.le⟩
  have hsub : Ioc 0 t ⊆ Ioo 0 b := fun v hv => ⟨hv.1, hv.2.trans_lt ht.2⟩
  -- the gauged solutions as functions of the square root
  set P : (ℝ → 𝔸) → ℝ → 𝔸 := fun G u => logExp (-C) (u * u) * G (u * u) with hP_def
  set κ : (ℝ → 𝔸) → ℝ → 𝔸 := fun R u =>
    (2 * u) • (logExp (-C) (u * u) * R (u * u) * logExp C (u * u)) with hκ_def
  have hsol : ∀ {R G : ℝ → 𝔸}, IsTangentialSolution C R G b →
      IsSolutionOn (κ R) (P G) (Ioc 0 c) ∧ Tendsto (P G) (𝓝[>] 0) (𝓝 1) := fun {R G} hG => by
    refine ⟨?_, ?_⟩
    · exact hG.logExp_neg_mul_isSolutionOn.comp (φ := fun u => u * u) (φ' := fun u => 2 * u)
        (fun u hu => hsub (hsq u hu))
        fun u _ => ((hasDerivAt_id' u).mul (hasDerivAt_id' u)).congr_deriv (by ring)
    · refine hG.2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
        fun u hu => mul_pos (mem_Ioi.1 hu) (mem_Ioi.1 hu)⟩)
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul tendsto_id).mono_left nhdsWithin_le_nhds
  obtain ⟨L, hL0, hL⟩ := exists_norm_squareConj_le h hC
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hR₀.mono (fun v hv => ⟨hv.1, hv.2.trans_lt ht.2⟩ : Icc 0 t ⊆ Ico 0 b))
  obtain ⟨h₀, h₀lim⟩ := hsol hG₀
  obtain ⟨d, hd, hd1⟩ : ∃ d ∈ Ioi (0 : ℝ), ∀ u ∈ Ioc 0 d, ‖P G₀ u‖ ≤ ‖(1 : 𝔸)‖ + 1 := by
    have := h₀lim.norm.eventually (eventually_le_nhds (lt_add_one ‖(1 : 𝔸)‖))
    obtain ⟨d, hd, hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 this
    exact ⟨d, hd, fun u hu => hd' hu⟩
  set d' := min d c
  have hd' : 0 < d' := lt_min hd hc0
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := d') (b := c)).exists_bound_of_continuousOn
    (h₀.continuousOn.mono fun u hu => ⟨hd'.trans_le hu.1, hu.2⟩)
  set B' := max B (‖(1 : 𝔸)‖ + 1)
  have hB' : ∀ u ∈ Ioc 0 c, ‖P G₀ u‖ ≤ B' := fun u hu => by
    rcases le_total u d' with hle | hle
    · exact (hd1 u ⟨hu.1, hle.trans (min_le_left _ _)⟩).trans (le_max_right _ _)
    · exact (hB u ⟨hle, hu.2⟩).trans (le_max_left _ _)
  set K := L * (max M 0 + 1) + 1
  have hK : K ≠ 0 := ne_of_gt (by positivity)
  have key : ∀ᶠ i in l, ‖P (G i) c - P G₀ c‖ ≤ gronwallBound 0 K (L * e i * B') c := by
    filter_upwards [hG, he', he.eventually (eventually_le_nhds zero_lt_one)] with i hi hie hi1
    obtain ⟨h₁, h₁lim⟩ := hsol hi
    have hei : 0 ≤ e i := (norm_nonneg _).trans (hie t (right_mem_Ioc.2 ht.1))
    have hbound : ∀ δ ∈ Ioo 0 c, ‖P (G i) c - P G₀ c‖ ≤
        gronwallBound ‖P (G i) δ - P G₀ δ‖ K (L * e i * B') (c - δ) := fun δ hδ => by
      have hs : Icc δ c ⊆ Ioc 0 c := fun u hu => ⟨hδ.1.trans_le hu.1, hu.2⟩
      refine norm_sub_le_gronwallBound (by positivity) (fun u hu => h₁ u (hs hu))
        (fun u hu => h₀ u (hs hu)) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => hB' u (hs hu))
        le_rfl (right_mem_Icc.2 hδ.2.le)
      · refine (hL u (hs hu).1 ((hs hu).2.trans hc1) _).trans ?_
        have hv := hsq u (hs hu)
        have hR : ‖R i (u * u)‖ ≤ max M 0 + 1 := calc
          ‖R i (u * u)‖ = ‖R₀ (u * u) + (R i (u * u) - R₀ (u * u))‖ := by rw [add_sub_cancel]
          _ ≤ max M 0 + 1 := (norm_add_le _ _).trans (add_le_add
              ((hM _ ⟨hv.1.le, hv.2⟩).trans (le_max_left _ _)) ((hie _ hv).trans hi1))
        exact (mul_le_mul_of_nonneg_left hR hL0).trans (by simp [K])
      · simp only [hκ_def]
        rw [← smul_sub, ← sub_mul, ← mul_sub]
        exact (hL u (hs hu).1 ((hs hu).2.trans hc1) _).trans
          (mul_le_mul_of_nonneg_left (hie _ (hsq u (hs hu))) hL0)
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ (eventually_of_mem (Ioo_mem_nhdsGT hc0) hbound)
    simp only [gronwallBound_of_K_ne_0 hK]
    have h1 := (h₁lim.sub h₀lim).norm
    simp only [sub_self, norm_zero] at h1
    have h2 : Tendsto (fun δ : ℝ => Real.exp (K * (c - δ))) (𝓝[>] 0) (𝓝 (Real.exp (K * c))) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).tendsto' 0 _
        (by simp [K, c])).mono_left nhdsWithin_le_nhds
    have h3 := (h1.mul h2).add ((h2.sub_const 1).const_mul (L * e i * B' / K))
    simp only [zero_mul, zero_add] at h3 ⊢
    exact h3
  have hlim : Tendsto (fun i => gronwallBound 0 K (L * e i * B') c) l (𝓝 0) := by
    have := ((gronwallBound_continuous_ε 0 K c).tendsto 0).comp
      (show Tendsto (fun i => L * e i * B') l (𝓝 0) by simpa using (he.const_mul L).mul_const B')
    simpa [Function.comp_def, gronwallBound_ε0_δ0] using this
  have hP : Tendsto (fun i => P (G i) c) l (𝓝 (P G₀ c)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) key hlim)
  simpa [hP_def, hcc, ← mul_assoc, logExp_mul_neg] using hP.const_mul (logExp C t)

end Canon.NilpotentODE
