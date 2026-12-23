/-
Derivatives of paths near a broken chain.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# Derivatives of spliced curves

For families of curves, uniformly in the parameter: exponential decay of the velocity along a neck
keeps a curve near the common end there, and then closeness before, along and after the neck in
all derivatives is closeness to the spliced curve in all derivatives.

* `FarTopology.InstantonClosed.norm_sub_le_of_exp_bound`: little motion along a neck.
* `FarTopology.InstantonClosed.exists_neck_of_decay`: closeness along the neck from decay.
* `FarTopology.InstantonClosed.eventually_iteratedDeriv_sub_splice_le`: closeness to the spliced
  curve in all derivatives.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every derivative of the cut-off is bounded. -/
theorem exists_bound_iteratedDeriv_spliceCutOff (i : ℕ) :
    ∃ C : ℝ, ∀ t, ‖iteratedDeriv i spliceCutOff t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (contDiff_spliceCutOff.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  have hconst : ∀ (r : ℝ) (t : ℝ), 0 ≤ r → r ≤ 1 → ‖iteratedDeriv i (fun _ : ℝ => r) t‖ ≤ 1 :=
    fun r t h0 h1 => by
      rw [iteratedDeriv_const]
      split_ifs
      · rwa [Real.norm_eq_abs, abs_of_nonneg h0]
      · simp
  refine ⟨max C 1, fun t => ?_⟩
  rcases lt_trichotomy t (-1) with h | h | h
  · have he : spliceCutOff =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (eventually_lt_nhds h).mono fun s hs => spliceCutOff_of_le hs.le
    rw [he.iteratedDeriv_eq]
    exact (hconst 1 t zero_le_one le_rfl).trans (le_max_right _ _)
  · exact (hC t (by simp [h])).trans (le_max_left _ _)
  rcases le_or_gt t 1 with h' | h'
  · exact (hC t ⟨h.le, h'⟩).trans (le_max_left _ _)
  · have he : spliceCutOff =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (eventually_gt_nhds h').mono fun s hs => spliceCutOff_of_ge hs.le
    rw [he.iteratedDeriv_eq]
    exact (hconst 0 t le_rfl zero_le_one).trans (le_max_right _ _)

/-- A curve whose velocity decays exponentially from both ends of an interval moves little in the
middle of it. -/
theorem norm_sub_le_of_exp_bound {f f' : ℝ → V} {a b C δ K : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, ‖f' t‖ ≤ C * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - t))))
    {s t : ℝ} (hs : s ∈ Icc (a + K) (b - K)) (ht : t ∈ Icc (a + K) (b - K)) :
    ‖f t - f s‖ ≤ 2 * C / δ * Real.exp (-δ * K) := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev]
    exact this ht hs (le_of_not_ge hst)
  have hsub : Icc s t ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [hs.1]) (by linarith [ht.2])
  set F : ℝ → ℝ := fun r => C / δ * (Real.exp (-δ * (b - r)) - Real.exp (-δ * (r - a)))
  have hF : ∀ r, HasDerivAt F
      (C * (Real.exp (-δ * (r - a)) + Real.exp (-δ * (b - r)))) r := fun r => by
    have h1 := ((((hasDerivAt_id r).const_sub b).const_mul (-δ)).exp)
    have h2 := ((((hasDerivAt_id r).sub_const a).const_mul (-δ)).exp)
    refine ((h1.sub h2).const_mul (C / δ)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hB := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r => f r - f s) (f' := f') (B := fun r => F r - F s)
    (B' := fun r => C * (Real.exp (-δ * (r - a)) + Real.exp (-δ * (b - r))))
    (a := s) (b := t)
    ((HasDerivAt.continuousOn fun r hr => (hf r (hsub hr))).sub continuousOn_const)
    (fun r hr => ((hf r (hsub (Ico_subset_Icc_self hr))).sub_const _).hasDerivWithinAt)
    (by simp) (fun r => (hF r).sub_const _)
    (fun r hr => hf' r (hsub (Ico_subset_Icc_self hr))) ⟨hst, le_rfl⟩
  refine hB.trans ?_
  have hcd : 0 ≤ C / δ := div_nonneg hC hδ.le
  have h1 : Real.exp (-δ * (b - t)) ≤ Real.exp (-δ * K) :=
    Real.exp_le_exp.2 (by nlinarith [ht.2])
  have h2 : Real.exp (-δ * (s - a)) ≤ Real.exp (-δ * K) :=
    Real.exp_le_exp.2 (by nlinarith [hs.1])
  calc F t - F s = C / δ * (Real.exp (-δ * (b - t)) + Real.exp (-δ * (s - a))) -
        C / δ * (Real.exp (-δ * (t - a)) + Real.exp (-δ * (b - s))) := by simp only [F]; ring
    _ ≤ C / δ * (Real.exp (-δ * K) + Real.exp (-δ * K)) - 0 :=
        sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcd)
          (mul_nonneg hcd (add_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    _ = _ := by ring

variable {b : ι → V} {f f' : ι → ℝ → V} {B : ℕ → ι → ℝ → V} {T : ℕ → ℝ}

/-- A family of curves whose velocities decay along a neck from both sides, and which follows
curves tending to `b` up to the neck, is near `b` along the neck in all derivatives. -/
theorem exists_neck_of_decay (hB : ∀ n p, Differentiable ℝ (B n p))
    (hf : ∀ ε > 0, ∃ K, ∀ r ≥ K, ∀ p, ‖f p r - b p‖ ≤ ε)
    (hleft : ∀ K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p, ‖B n p (K - T n) - f p K‖ ≤ ε)
    (hdecay : ∀ j, ∃ C δ K₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T n + K₀) (T n - K₀), ∀ p, ‖iteratedDeriv (j + 1) (B n p) t‖ ≤
        C * (Real.exp (-δ * (t - (-T n + K₀))) + Real.exp (-δ * (T n - K₀ - t))))
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ K, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T n + K) (T n - K), ∀ p,
      ‖iteratedDeriv j (B n p) t - iteratedDeriv j (fun _ => b p) t‖ ≤ ε := by
  have hlim : ∀ (C : ℝ) {δ : ℝ}, 0 < δ →
      ∀ᶠ r : ℝ in atTop, C * Real.exp (-δ * r) ≤ ε / 3 := fun C δ hδ => by
    have h0 : Tendsto (fun r : ℝ => C * Real.exp (-δ * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    exact h0.eventually_le_const (by linarith)
  cases j with
  | succ j =>
    obtain ⟨C, δ, K₀, hC, hδ, hev⟩ := hdecay j
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((hlim C hδ).and (eventually_ge_atTop 0))
    refine ⟨K₀ + R, hev.mono fun n hn t ht p => ?_⟩
    obtain ⟨hR1, hR0⟩ := hR R le_rfl
    rw [iteratedDeriv_const, if_neg (Nat.succ_ne_zero j), sub_zero]
    refine (hn t ⟨by linarith [ht.1], by linarith [ht.2]⟩ p).trans ?_
    have h1 : Real.exp (-δ * (t - (-T n + K₀))) ≤ Real.exp (-δ * R) :=
      Real.exp_le_exp.2 (by nlinarith [ht.1])
    have h2 : Real.exp (-δ * (T n - K₀ - t)) ≤ Real.exp (-δ * R) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans ?_
    linarith
  | zero =>
    obtain ⟨C, δ, K₀, hC, hδ, hev⟩ := hdecay 0
    obtain ⟨K₁, hK₁⟩ := hf (ε / 3) (by linarith)
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((hlim (2 * C / δ) hδ).and
      ((eventually_ge_atTop 0).and (eventually_ge_atTop (K₁ - K₀))))
    obtain ⟨hR1, hR0, hR2⟩ := hR R le_rfl
    refine ⟨K₀ + R, ?_⟩
    filter_upwards [hev, hleft (K₀ + R) (ε / 3) (by linarith)] with n hn hl
    intro t ht p
    simp only [iteratedDeriv_zero]
    have hmove := norm_sub_le_of_exp_bound hC hδ hR0
      (fun r _ => (hB n p r).hasDerivAt) (fun r hr => by simpa using hn r hr p)
      (s := K₀ + R - T n) (t := t) ⟨by linarith, by linarith [ht.1, ht.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub (B n p t) (B n p (K₀ + R - T n)) (b p),
      norm_sub_le_norm_sub_add_norm_sub (B n p (K₀ + R - T n)) (f p (K₀ + R)) (b p),
      hl p, hK₁ (K₀ + R) (by linarith) p]

/-- **Near a chain is near the spliced curve in all derivatives**, uniformly in the parameter. -/
theorem eventually_iteratedDeriv_sub_splice_le (hf : ∀ p, ContDiff ℝ ∞ (f p))
    (hf' : ∀ p, ContDiff ℝ ∞ (f' p))
    (hflim : ∀ j, ∀ ε > 0, ∀ᶠ r in atTop, ∀ p, ‖iteratedDeriv j (fun s => f p s - b p) r‖ ≤ ε)
    (hf'lim : ∀ j, ∀ ε > 0, ∀ᶠ r in atBot, ∀ p, ‖iteratedDeriv j (fun s => f' p s - b p) r‖ ≤ ε)
    (hT : Tendsto T atTop atTop)
    (hleft : ∀ j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, ∀ p,
      ‖iteratedDeriv j (B n p) (t - T n) - iteratedDeriv j (f p) t‖ ≤ ε)
    (hright : ∀ j K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, K ≤ t → ∀ p,
      ‖iteratedDeriv j (B n p) (t + T n) - iteratedDeriv j (f' p) t‖ ≤ ε)
    (hneck : ∀ j, ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T n + K) (T n - K), ∀ p,
      ‖iteratedDeriv j (B n p) t - iteratedDeriv j (fun _ => b p) t‖ ≤ ε)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t p,
      ‖iteratedDeriv j (B n p) t - iteratedDeriv j (fun s => b p +
        (spliceCutOff s • (f p (s + T n) - b p) +
          (1 - spliceCutOff s) • (f' p (s - T n) - b p))) t‖ ≤ ε := by
  choose M hM using exists_bound_iteratedDeriv_spliceCutOff
  set S := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |M i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  set η := ε / (2 * (2 * S + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨K₀, hK₀⟩ := hneck j (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1
    ((Finset.range (j + 1)).eventually_all.2 fun i _ => hflim i η hη0)
  obtain ⟨K₂, hK₂⟩ := eventually_atBot.1
    ((Finset.range (j + 1)).eventually_all.2 fun i _ => hf'lim i η hη0)
  set K := max (max K₀ (max K₁ (-K₂))) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hK₀K : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₁K : K₁ ≤ K := ((le_max_left _ _).trans (le_max_right K₀ _)).trans (le_max_left _ _)
  have hK₂K : -K₂ ≤ K := ((le_max_right K₁ _).trans (le_max_right K₀ _)).trans (le_max_left _ _)
  filter_upwards [hK₀, hleft j K ε hε, hright j (-K) ε hε, hT.eventually_ge_atTop (K + 2)]
    with n hn hl hr hTn
  intro t p
  by_cases h₁ : t + T n ≤ K
  · have he : (fun s => b p + (spliceCutOff s • (f p (s + T n) - b p) +
        (1 - spliceCutOff s) • (f' p (s - T n) - b p))) =ᶠ[𝓝 t] fun s => f p (s + T n) :=
      (eventually_lt_nhds (show t < -1 by linarith)).mono fun s hs => by
        simp [spliceCutOff_of_le hs.le]
    rw [he.iteratedDeriv_eq, iteratedDeriv_comp_add_const]
    simpa using hl (t + T n) h₁ p
  by_cases h₂ : -K ≤ t - T n
  · have he : (fun s => b p + (spliceCutOff s • (f p (s + T n) - b p) +
        (1 - spliceCutOff s) • (f' p (s - T n) - b p))) =ᶠ[𝓝 t] fun s => f' p (s - T n) :=
      (eventually_gt_nhds (show 1 < t by linarith)).mono fun s hs => by
        simp [spliceCutOff_of_ge hs.le]
    rw [he.iteratedDeriv_eq, iteratedDeriv_comp_sub_const]
    simpa using hr (t - T n) h₂ p
  simp only [not_le] at h₁ h₂
  set u := fun s => f p (s + T n) - b p
  set u' := fun s => f' p (s - T n) - b p
  have hu : ContDiff ℝ ∞ u := ((hf p).comp (contDiff_id.add contDiff_const)).sub contDiff_const
  have hu' : ContDiff ℝ ∞ u' := ((hf' p).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hub : ∀ i ∈ Finset.range (j + 1), ‖iteratedDeriv i u t‖ ≤ η := fun i hi => by
    show ‖iteratedDeriv i (fun s => (fun r => f p r - b p) (s + T n)) t‖ ≤ η
    rw [iteratedDeriv_comp_add_const (f := fun r => f p r - b p)]
    exact hK₁ (t + T n) (by linarith) i hi p
  have hub' : ∀ i ∈ Finset.range (j + 1), ‖iteratedDeriv i u' t‖ ≤ η := fun i hi => by
    show ‖iteratedDeriv i (fun s => (fun r => f' p r - b p) (s - T n)) t‖ ≤ η
    rw [iteratedDeriv_comp_sub_const (f := fun r => f' p r - b p)]
    exact hK₂ (t - T n) (by linarith) i hi p
  have hle : ∀ {k : ℕ}, (k : ℕ∞ω) ≤ ∞ := fun {k} => by exact_mod_cast le_top
  have hd : ∀ i ∈ Finset.range (j + 1), ‖iteratedDeriv i (u - u') t‖ ≤ 2 * η := fun i hi => by
    rw [iteratedDeriv_sub (hu.of_le hle).contDiffAt (hu'.of_le hle).contDiffAt]
    exact (norm_sub_le _ _).trans (by linarith [hub i hi, hub' i hi])
  have hsm : ‖iteratedDeriv j (fun s => spliceCutOff s • (u - u') s) t‖ ≤ S * (2 * η) := by
    have h := norm_iteratedFDeriv_smul_le (n := j) contDiff_spliceCutOff (hu.sub hu') t hle
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
    refine h.trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq (Finset.sum_mul _ _ _).symm)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hM i t).trans (le_abs_self _)) (Nat.cast_nonneg _))
      (hd _ (Finset.mem_range.2 (by omega))) (norm_nonneg _) (by positivity)
  have hcd : ContDiff ℝ ∞ fun s => spliceCutOff s • (u - u') s :=
    contDiff_spliceCutOff.smul (hu.sub hu')
  have hsplit : (fun s => b p + (spliceCutOff s • u s + (1 - spliceCutOff s) • u' s)) =
      (fun _ => b p) + (u' + fun s => spliceCutOff s • (u - u') s) := by
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, sub_smul, one_smul, smul_sub]
    abel
  have hn' := hn t ⟨by linarith, by linarith⟩ p
  rw [show (fun s => b p + (spliceCutOff s • (f p (s + T n) - b p) +
      (1 - spliceCutOff s) • (f' p (s - T n) - b p))) = _ from hsplit,
    iteratedDeriv_add (f := fun _ => b p) (g := u' + fun s => spliceCutOff s • (u - u') s)
      contDiffAt_const ((hu'.add hcd).of_le hle).contDiffAt,
    iteratedDeriv_add (hu'.of_le hle).contDiffAt (hcd.of_le hle).contDiffAt, ← sub_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hn' ((norm_add_le _ _).trans
    (add_le_add (hub' j (Finset.self_mem_range_succ j)) hsm))).trans_eq ?_)
  rw [hη]
  field_simp
  ring

end FarTopology.InstantonClosed

end
