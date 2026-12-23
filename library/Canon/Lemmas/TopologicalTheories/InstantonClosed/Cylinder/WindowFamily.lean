/-
Green operators of a path of symmetric operators run near one of its times, continuous in the run.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GreenContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SymmetricWindow

/-!
# Windows that depend continuously on the run

A relatively continuous family of symmetric operators over a proper metric space, run by any
function of the time with values near a point `t₀` at which a shift leaves no kernel, has a Green
operator of bounded norm, and two runs which are uniformly close have Green operators close in
norm.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isSmallTerm_of_symmetric`: relative bounds of a symmetric
  difference.
* `FarTopology.InstantonClosed.Cylinder.exists_window_family`: the windows.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {e : ι → S} {i : S →ₗ[ℝ] H}

/-- **A symmetric difference** bounded relative to an operator with eigenbasis is a small term. -/
theorem isSmallTerm_of_symmetric {A₀ : S →ₗ[ℝ] H} (hie : ∀ k, i (e k) = b k)
    (hAe : ∀ k, A₀ (e k) = lam k • b k) {L : ℝ → S →ₗ[ℝ] H}
    (hLs : ∀ t φ ψ, ⟪L t φ, i ψ⟫ = ⟪i φ, L t ψ⟫) (hLc : ∀ k, Continuous fun t => L t (e k))
    {c μ a : ℝ} (hμ : 0 < μ) (hgap : ∀ k, μ ≤ |lam k + c|) (ha : 0 ≤ a)
    (hbound : ∀ t φ, ‖L t φ‖ ≤ a * (‖A₀ φ‖ + ‖i φ‖)) :
    IsSmallTerm b (fun k => lam k + c) (fun t k => L t (e k)) (a * (1 + (|c| + 1) / μ)) := by
  have hmain : ∀ t (F : Finset ι) (x : ι → ℝ), ‖∑ k ∈ F, x k • L t (e k)‖ ^ 2 ≤
      (a * (1 + (|c| + 1) / μ)) ^ 2 * ∑ k ∈ F, ((lam k + c) * x k) ^ 2 := fun t F x => by
    set S₀ := ∑ k ∈ F, ((lam k + c) * x k) ^ 2
    have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hle : ∀ (w : ι → ℝ) (K : ℝ), 0 ≤ K → (∀ k, |w k| ≤ K * |lam k + c|) →
        ‖∑ k ∈ F, (w k * x k) • b k‖ ≤ K * √S₀ := fun w K hK hw => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum, mul_pow, sq_sqrt hS0,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [conj_trivial]
      rw [← sq, mul_pow, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← mul_pow]
      exact sq_le_sq.2 (by rw [abs_mul, abs_of_nonneg hK]; exact hw k)
    set φ := ∑ k ∈ F, x k • e k with hφ
    have h1 : ‖A₀ φ‖ ≤ (1 + |c| / μ) * √S₀ := by
      rw [hφ, map_sum, show ∑ k ∈ F, A₀ (x k • e k) = ∑ k ∈ F, (lam k * x k) • b k from
        Finset.sum_congr rfl fun k _ => by rw [map_smul, hAe, smul_smul, mul_comm]]
      refine hle lam _ (by positivity) fun k => ?_
      have h := abs_sub (lam k + c) c
      rw [add_sub_cancel_right] at h
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      refine h.trans (add_le_add le_rfl ?_)
      rw [le_div_iff₀ hμ]
      exact mul_le_mul_of_nonneg_left (hgap k) (abs_nonneg c)
    have h2 : ‖i φ‖ ≤ 1 / μ * √S₀ := by
      rw [hφ, map_sum, show ∑ k ∈ F, i (x k • e k) = ∑ k ∈ F, ((1 : ℝ) * x k) • b k from
        Finset.sum_congr rfl fun k _ => by rw [map_smul, hie, one_mul]]
      refine hle (fun _ => 1) _ (by positivity) fun k => ?_
      rw [abs_one, div_mul_eq_mul_div, one_mul]
      exact (one_le_div hμ).2 (hgap k)
    have h3 : ‖∑ k ∈ F, x k • L t (e k)‖ ≤ a * (1 + (|c| + 1) / μ) * √S₀ := by
      rw [show ∑ k ∈ F, x k • L t (e k) = L t φ by simp [hφ, map_sum]]
      exact ((hbound t φ).trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha)).trans_eq
        (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by rw [mul_pow, sq_sqrt hS0])
  refine ⟨hLc, fun t F G x => le_trans (le_of_eq ?_) ((sum_inner_sq_le (b := b) G
    (∑ k ∈ F, x k • L t (e k))).trans (hmain t F x)), fun t F x => hmain t F x⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, ← hie j, ← hie k, hLs, real_inner_comm]

variable {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] {A : Y → S →ₗ[ℝ] H} {t₀ : Y}
  [CompleteSpace H]
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A t₀ (e k) = lam k • b k)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

omit [CompleteSpace H] in
include hrel in
/-- Near a point the family is uniformly continuous relative to its value there. -/
theorem exists_uniform_relative (t₀ : Y) :
    ∃ r > 0, ∀ a > 0, ∃ ρ > 0, ∀ s s', dist s t₀ ≤ r → dist s' t₀ ≤ r → dist s' s ≤ ρ →
      ∀ φ, ‖A s' φ - A s φ‖ ≤ a * (‖A t₀ φ‖ + ‖i φ‖) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (hrel t₀ 1 one_pos)
  have hnorm : ∀ s, dist s t₀ ≤ r₀ / 2 → ∀ φ, ‖A s φ‖ ≤ 2 * (‖A t₀ φ‖ + ‖i φ‖) := fun s hs φ => by
    have h := hball (show dist s t₀ < r₀ by linarith) φ
    have := norm_le_norm_add_norm_sub' (A s φ) (A t₀ φ)
    linarith [norm_nonneg (i φ)]
  refine ⟨r₀ / 2, half_pos hr₀, fun a ha => ?_⟩
  choose ρ hρ hclose using fun s => Metric.eventually_nhds_iff.1 (hrel s (a / 6) (by positivity))
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_closedBall t₀ (r₀ / 2))
    (c := fun s : Metric.closedBall t₀ (r₀ / 2) => Metric.ball (s : Y) (ρ s))
    (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ x)⟩
  refine ⟨δ / 2, half_pos hδ, fun s s' hs hs' hss φ => ?_⟩
  obtain ⟨⟨w, hw⟩, hwball⟩ := hleb s (Metric.mem_closedBall.2 hs)
  have hb1 := hclose w (Metric.mem_ball.1 (hwball (Metric.mem_ball_self hδ))) φ
  have hb2 := hclose w (Metric.mem_ball.1 (hwball
    (Metric.mem_ball.2 (show dist s' s < δ by linarith)))) φ
  have hwn := hnorm w (Metric.mem_closedBall.1 hw) φ
  calc ‖A s' φ - A s φ‖ ≤ ‖A s' φ - A w φ‖ + ‖A s φ - A w φ‖ := by
        rw [norm_sub_rev (A s φ)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ a / 6 * (‖A w φ‖ + ‖i φ‖) + a / 6 * (‖A w φ‖ + ‖i φ‖) := add_le_add hb2 hb1
    _ ≤ a * (‖A t₀ φ‖ + ‖i φ‖) := by nlinarith [norm_nonneg (i φ), norm_nonneg (A t₀ φ)]

include hsymm hrel hie hAe hfin in
/-- **Windows that depend continuously on the run.** -/
theorem exists_window_family {c μ : ℝ} (hμ : 0 < μ) (hgap : ∀ k, μ ≤ |lam k + c|) :
    ∃ r > 0, ∃ C : ℝ,
      (∀ s : ℝ → Y, Continuous s → (∀ t, dist (s t) t₀ ≤ r) →
        ∃ G, IsPathOperator i (fun t => A (s t)) (fun _ => c • ContinuousLinearMap.id ℝ H) G ∧
          ‖G‖ ≤ C) ∧
      ∀ η > 0, ∃ ρ > 0, ∀ (s s' : ℝ → Y) (G G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        Continuous s → Continuous s' → (∀ t, dist (s t) t₀ ≤ r) → (∀ t, dist (s' t) t₀ ≤ r) →
        (∀ t, dist (s' t) (s t) ≤ ρ) →
        IsPathOperator i (fun t => A (s t)) (fun _ => c • ContinuousLinearMap.id ℝ H) G →
        IsPathOperator i (fun t => A (s' t)) (fun _ => c • ContinuousLinearMap.id ℝ H) G' →
        ‖G' - G‖ ≤ η := by
  obtain ⟨r₀, hr₀, huni⟩ := exists_uniform_relative hrel t₀
  set K := 1 + (|c| + 1) / μ
  have hK0 : 0 < K := by positivity
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := huni (1 / (8 * K)) (by positivity)
  set r := min r₀ ρ₀
  have hr : 0 < r := lt_min hr₀ hρ₀
  set lam' := fun k => lam k + c
  have hfin' : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam' k| := fun N => by
    obtain ⟨F, hF⟩ := hfin (N + |c|)
    refine ⟨F, fun k hk => ?_⟩
    have h := abs_sub (lam k + c) c
    rw [add_sub_cancel_right] at h
    show N ≤ |lam k + c|
    linarith [hF k hk]
  set C := √(exp (μ / 2) * 64 / μ ^ 2)
  have hcont : ∀ {s : ℝ → Y}, Continuous s → ∀ φ, Continuous fun t => A (s t) φ :=
    fun hs φ => (continuous_apply_of_relative hrel φ).comp hs
  have hterm : ∀ {s : ℝ → Y}, Continuous s → (∀ t, dist (s t) t₀ ≤ r) →
      IsSmallTerm b lam' (fun t k => (A (s t) - A t₀) (e k)) (1 / 8) := fun {s} hs hsr => by
    have h := isSmallTerm_of_symmetric (L := fun t => A (s t) - A t₀) hie hAe
      (fun t φ ψ => by simp [inner_sub_left, inner_sub_right, hsymm])
      (fun k => by simpa [Pi.sub_def] using (hcont hs (e k)).sub continuous_const)
      hμ hgap (by positivity : (0 : ℝ) ≤ 1 / (8 * K))
      fun t φ => hρ₀' t₀ (s t) (by simp [hr₀.le]) ((hsr t).trans (min_le_left _ _))
        ((hsr t).trans (min_le_right _ _)) φ
    rwa [show 1 / (8 * K) * (1 + (|c| + 1) / μ) = 1 / 8 by
      rw [show 1 + (|c| + 1) / μ = K from rfl]
      field_simp] at h
  have hgreen : ∀ s : ℝ → Y, Continuous s → (∀ t, dist (s t) t₀ ≤ r) →
      ∃ G, IsPathOperator i (fun t => A (s t)) (fun _ => c • ContinuousLinearMap.id ℝ H) G ∧
        ∀ f : ℝ →ᵇ H,
          IsVaryingSolution b lam' (fun t k => (A (s t) - A t₀) (e k)) f (G f) := by
    intro s hs hsr
    obtain ⟨G, hG1, hG2, hG3⟩ := exists_isWeakPath_green (A₀ := A t₀ + c • i)
      (A := fun t => A (s t) + c • i) (lam := lam') hie
      (fun k => by simp [lam', hie, hAe, add_smul])
      (fun φ ψ => by simp [inner_add_left, inner_add_right, hsymm, inner_smul_right,
        real_inner_smul_left])
      (fun t k => by
        simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hie, hAe,
          add_smul]
        abel)
      (fun t k => ⟨A (s t) (e k) + c • b k, fun φ => by
        simp [← hie, inner_add_left, inner_add_right, hsymm, inner_smul_right,
          real_inner_smul_left]⟩)
      (hterm hs hsr) (by norm_num) hμ hgap hfin'
    refine ⟨G, IsPathOperator.absorb_smul ⟨hG1, hG2, hG3⟩, fun f => ?_⟩
    exact (hG1 f).isVaryingSolution hie fun t k => by
      simp only [lam', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, hie, hAe,
        add_smul]
      abel
  refine ⟨r, hr, C, fun s hs hsr => ?_, fun η hη => ?_⟩
  · obtain ⟨G, hG, hsol⟩ := hgreen s hs hsr
    refine ⟨G, hG, ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun f => ?_⟩
    exact (hsol f).norm_le hμ hgap hfin' (hterm hs hsr) (by norm_num)
  · obtain ⟨δ, hδ, hclose⟩ := exists_pos_norm_sub_le (b := b) hμ hgap hfin' hη
    obtain ⟨ρ, hρ, hρ'⟩ := huni (δ / K) (by positivity)
    refine ⟨ρ, hρ, fun s s' G G' hs hs' hsr hsr' hss hG hG' => ?_⟩
    obtain ⟨G₁, hG₁, hsol₁⟩ := hgreen s hs hsr
    obtain ⟨G₂, hG₂, hsol₂⟩ := hgreen s' hs' hsr'
    have hD := isSmallTerm_of_symmetric (L := fun t => A (s' t) - A (s t)) hie hAe
      (fun t φ ψ => by simp [inner_sub_left, inner_sub_right, hsymm])
      (fun k => by simpa [Pi.sub_def] using (hcont hs' (e k)).sub (hcont hs (e k)))
      hμ hgap (by positivity : (0 : ℝ) ≤ δ / K)
      fun t φ => hρ' (s t) (s' t) ((hsr t).trans (min_le_left _ _))
        ((hsr' t).trans (min_le_left _ _)) (hss t) φ
    rw [show δ / K * (1 + (|c| + 1) / μ) = δ from div_mul_cancel₀ δ hK0.ne'] at hD
    refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun f => ?_
    rw [sub_apply, hG.apply_eq (hG₁.isWeak f), hG'.apply_eq (hG₂.isWeak f)]
    refine hclose _ _ (1 / 8) (by norm_num) (hterm hs hsr) (hterm hs' hsr') ?_ f _ _ (hsol₁ f)
      (hsol₂ f)
    simpa using hD

end FarTopology.InstantonClosed.Cylinder
