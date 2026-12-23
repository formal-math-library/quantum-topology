/-
Paths near a broken chain are near a spliced path, whose two parameters they determine.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Paths near a broken chain

A path that is near the first trajectory up to its neck, near the common end along the neck and
near the second trajectory after it is uniformly near the spliced path. The length of the neck and
the origin of time are determined up to an error that tends to zero.

* `FarTopology.InstantonClosed.eventually_norm_sub_preglue_le`: near a chain is near a spliced path.
* `FarTopology.InstantonClosed.tendsto_of_norm_preglue_sub`: nearby spliced paths have nearby
  lengths and origins.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- Shifts that move a path with distinct limits at its two ends less and less, where path and
shifted path both lie before a given time, tend to zero. -/
theorem tendsto_zero_of_shift_near {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (hf : Continuous f) {p q : V} (hp : Tendsto f atBot (𝓝 p)) (hq : Tendsto f atTop (𝓝 q))
    (hpq : p ≠ q) {d : ℕ → ℝ}
    (h : ∀ L, ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ≤ L, r + d n ≤ L → ‖f r - f (r + d n)‖ ≤ ε) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ : ∃ s, f s ≠ p := by
    by_contra! hall
    exact hpq (tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hall s).symm) hq)
  set η := ‖f s - p‖
  have hη : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 hs)
  obtain ⟨l, hl⟩ := eventually_atBot.1
    (Metric.tendsto_nhds.1 hp (η / 2) (half_pos hη))
  have hfar : ∀ r ≤ l, η / 2 < ‖f s - f r‖ := fun r hr => by
    have h1 := hl r hr
    rw [dist_eq_norm] at h1
    linarith [norm_sub_le_norm_sub_add_norm_sub (f s) (f r) p]
  have hbd : ∀ᶠ n in atTop, d n ∈ Icc (-|s - l|) |s - l| := by
    filter_upwards [h (max l s) (η / 2) (half_pos hη)] with n hn
    constructor
    · by_contra! hc
      have hr : s + d n ≤ l := by linarith [le_abs_self (s - l)]
      linarith [hn s (le_max_right _ _) (hr.trans (le_max_left _ _)), hfar _ hr]
    · by_contra! hc
      have hr : s - d n ≤ l := by linarith [le_abs_self (s - l)]
      have h1 := hn (s - d n) (hr.trans (le_max_left _ _)) (by simp)
      rw [sub_add_cancel, norm_sub_rev] at h1
      linarith [hfar _ hr]
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbd fun y _ hy => ?_
  have hper : Function.Periodic f y := fun r => by
    have hg : Tendsto (fun n => f r - f (r + d n)) atTop (𝓝 0) :=
      NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
        filter_upwards [h (r + |s - l|) (ε / 2) (half_pos hε), hbd] with n hn hn'
        exact (hn r (by linarith [abs_nonneg (s - l)]) (by linarith [hn'.2])).trans_lt
          (half_lt_self hε)
    exact (sub_eq_zero.1 (eq_of_nhds_neBot ((hy.continuousAt_comp
      (f := fun v => f r - f (r + v)) (by fun_prop)).clusterPt.mono hg))).symm
  by_contra hy0
  have hlim : ∀ {l : Filter ℝ} {v : V}, Tendsto f l (𝓝 v) →
      ∀ m : ℕ → ℤ, Tendsto (fun k => s + m k * y) atTop l → f s = v := fun hv m hm =>
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ((hper.int_mul (m k)) s).symm)
      (hv.comp hm)
  have hup : Tendsto (fun k : ℕ => (k : ℝ) * |y|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 hy0)
  rcases lt_or_gt_of_ne hy0 with hn | hn
  · refine hs (hlim hp (fun k => k) (tendsto_atBot_add_const_left _ s ?_))
    simpa [abs_of_neg hn] using hup
  · refine hs (hlim hp (fun k => -k) (tendsto_atBot_add_const_left _ s ?_))
    simpa [abs_of_pos hn] using hup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {α β γ : Form M} {A A' : ℝ → Form M}

/-- A path near a broken chain is uniformly near the spliced path. -/
theorem eventually_norm_sub_preglue_le (hA : IsFlowLine P π α β A)
    (hA' : IsFlowLine P π β γ A') {B : ℕ → ℝ → Form M} {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hleft : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, ∀ a x, ‖B n (t - T n) a x - A t a x‖ ≤ ε)
    (hright : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, K ≤ t → ∀ a x,
      ‖B n (t + T n) a x - A' t a x‖ ≤ ε)
    (hneck : ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T n + K) (T n - K), ∀ a x,
      ‖B n t a x - β a x‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t a x, ‖B n t a x - preglue β A A' (T n) t a x‖ ≤ ε := by
  intro ε hε
  obtain ⟨C, δ, hC, hδ, hb⟩ := exists_isExpSmall_bounds hA.2.2.2.2
  obtain ⟨C', δ', hC', hδ', hb'⟩ := exists_isExpSmall_bounds hA'.2.2.2.1
  obtain ⟨K₀, hK₀⟩ := hneck (ε / 2) (half_pos hε)
  have hlim : ∀ {C δ : ℝ}, 0 < δ →
      ∀ᶠ r : ℝ in atTop, C * Real.exp (-δ * r) ≤ ε / 2 := fun {C δ} hδ => by
    have h0 : Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    exact h0.eventually_le_const (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 ((hlim (C := C) hδ).and (hlim (C := C') hδ'))
  set K := max (max K₀ K₁) 0
  have hK : 0 ≤ K := le_max_right _ _
  filter_upwards [hK₀, hleft K ε hε, hright (-K) ε hε, hT.eventually_ge_atTop (K + 1)]
    with n hn hl hr hTn
  intro t a x
  by_cases h₁ : t + T n ≤ K
  · rw [preglue_of_le β A A' (T n) (by linarith)]
    simpa using hl (t + T n) h₁ a x
  by_cases h₂ : -K ≤ t - T n
  · rw [preglue_of_ge β A A' (T n) (by linarith)]
    simpa using hr (t - T n) h₂ a x
  simp only [not_le] at h₁ h₂
  have hK₀K : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₁K : K₁ ≤ K := (le_max_right K₀ K₁).trans (le_max_left _ _)
  have hn' := hn t ⟨by linarith, by linarith⟩ a x
  have hu : ‖A (t + T n) a x - β a x‖ ≤ ε / 2 := by
    refine ((hb _ (mem_Ici.2 (by linarith)) a x).1).trans ?_
    rw [abs_of_nonneg (by linarith)]
    exact (hK₁ _ (by linarith)).1
  have hu' : ‖A' (t - T n) a x - β a x‖ ≤ ε / 2 := by
    refine ((hb' _ (mem_Iic.2 (by linarith)) a x).1).trans ?_
    rw [abs_of_nonpos (by linarith)]
    exact (hK₁ _ (by linarith)).2
  obtain ⟨hχ0, hχ1⟩ := spliceCutOff_mem t
  have hmix : ‖spliceCutOff t • (A (t + T n) a x - β a x) +
      (1 - spliceCutOff t) • (A' (t - T n) a x - β a x)‖ ≤ ε / 2 :=
    mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℍ[ℝ]) (ε / 2)
      (mem_closedBall_zero_iff.2 hu) (mem_closedBall_zero_iff.2 hu') hχ0 (sub_nonneg.2 hχ1)
      (by ring))
  calc ‖B n t a x - preglue β A A' (T n) t a x‖
      = ‖(B n t a x - β a x) - (spliceCutOff t • (A (t + T n) a x - β a x) +
          (1 - spliceCutOff t) • (A' (t - T n) a x - β a x))‖ := by
        congr 1; simp [preglue]; abel
    _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add hn' hmix)
    _ = ε := by ring

/-- Spliced paths that are uniformly near each other after a shift have nearby lengths, and the
shift is small. -/
theorem tendsto_of_norm_preglue_sub (hA : IsFlowLine P π α β A) (hA' : IsFlowLine P π β γ A')
    (hαβ : α ≠ β) (hβγ : β ≠ γ) {T T' c : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hT' : Tendsto T' atTop atTop)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t a x,
      ‖preglue β A A' (T n) t a x - preglue β A A' (T' n) (t + c n) a x‖ ≤ ε) :
    Tendsto (fun n => T' n - T n) atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hαβ
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨a', ha'⟩ := Function.ne_iff.1 hβγ
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 ha'
  have hl : Tendsto (fun n => c n + T' n - T n) atTop (𝓝 0) := by
    refine tendsto_zero_of_shift_near (differentiable_path hA.2.1 a x).continuous
      (tendsto_ends_of_isFlowLine hA a x).1 (tendsto_ends_of_isFlowLine hA a x).2 hx
      fun L ε hε => ?_
    filter_upwards [h ε hε, hT.eventually_ge_atTop (L + 1), hT'.eventually_ge_atTop (L + 1)]
      with n hn hTn hTn'
    intro r hr hrd
    have h1 := hn (r - T n) a x
    rw [preglue_of_le β A A' (T n) (by linarith), preglue_of_le β A A' (T' n) (by linarith),
      sub_add_cancel] at h1
    rwa [show r + (c n + T' n - T n) = r - T n + c n + T' n by ring]
  have hr : Tendsto (fun n => -(c n - T' n + T n)) atTop (𝓝 0) := by
    refine tendsto_zero_of_shift_near (f := fun r => A' (-r) a' x')
      ((differentiable_path hA'.2.1 a' x').continuous.comp continuous_neg)
      ((tendsto_ends_of_isFlowLine hA' a' x').2.comp tendsto_neg_atBot_atTop)
      ((tendsto_ends_of_isFlowLine hA' a' x').1.comp tendsto_neg_atTop_atBot) hx'.symm
      fun L ε hε => ?_
    filter_upwards [h ε hε, hT.eventually_ge_atTop (L + 1), hT'.eventually_ge_atTop (L + 1)]
      with n hn hTn hTn'
    intro r hr hrd
    have h1 := hn (-r + T n) a' x'
    rw [preglue_of_ge β A A' (T n) (by linarith), preglue_of_ge β A A' (T' n) (by linarith),
      add_sub_cancel_right] at h1
    rwa [show -(r + -(c n - T' n + T n)) = -r + T n + c n - T' n by ring]
  constructor
  · have h2 := (hl.add hr).div_const 2
    rw [add_zero, zero_div] at h2
    exact h2.congr fun n => by ring
  · have h2 := (hl.sub hr).div_const 2
    rw [sub_zero, zero_div] at h2
    exact h2.congr fun n => by ring

end FarTopology.InstantonClosed

end
