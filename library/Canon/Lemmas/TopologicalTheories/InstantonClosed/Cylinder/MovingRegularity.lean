/-
Bounded weak solutions of a moving equation on the cylinder gain orders and are smooth in time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Regularity for a moving operator

In `v' + A(t) v + B(t) v = f` each `A t` is diagonal in a basis of its own, with a scale `R` which
has the orders of a fixed inclusion `R₀`, and `A t` is a continuous path of operators from each
order to the one below.  On a short window of time `A t` is then small relative to its value at
the centre, with the finitely many eigenvalues below a threshold `N` moved out to `N`, both in
order zero and in the order `n`.  The solution operators of the windows have norm `O(1 / N)`,
commute with the inclusion and are glued by a partition of unity in the time: for large `N` the
solution in the order `p` is the image of a fixed point in the order `p + q`.  The windows only
need continuity in a parameter and the time together, so the gain is uniform near a parameter.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsOrderPath i A R₀ n As`: `As` is `A` from the order
  `n + 1` to the order `n`.
* `FarTopology.InstantonClosed.Cylinder.IsOrderFamily i A R₀ n As`: the same for a continuous
  family of paths.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_largeGap_green`: the Green operator of a large gap.
* `FarTopology.InstantonClosed.Cylinder.exists_lift_moving_bound`: the gain of orders with a
  bound, uniform near a parameter.
* `FarTopology.InstantonClosed.Cylinder.exists_lift_moving_order`: the gain of orders from any
  order.
* `FarTopology.InstantonClosed.Cylinder.exists_lift_moving`: the gain from order zero.
* `FarTopology.InstantonClosed.Cylinder.exists_smooth_lift_moving`: smoothness in time.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {κ S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {b : HilbertBasis κ ℝ H} {lam ρ : κ → ℝ}

omit [CompleteSpace H] in
/-- The powers of a diagonal operator are diagonal. -/
theorem inner_pow_of_diag {R : H →L[ℝ] H} (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) (n : ℕ) (k : κ)
    (x : H) : ⟪b k, (R ^ n) x⟫ = ρ k ^ n * ⟪b k, x⟫ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ' R, mul_apply_eq_comp, hρ, ih, pow_succ']; ring

section Green

variable {Q : ℝ → κ → H} {ε N : ℝ}

omit [CompleteSpace H] in
/-- A small term stays small when the time and the equation are scaled. -/
theorem IsSmallTerm.scale (hQ : IsSmallTerm b lam Q ε) (N : ℝ) :
    IsSmallTerm b (fun k => lam k / N) (fun t k => N⁻¹ • Q (t / N) k) ε := by
  refine ⟨fun k => ((hQ.continuous k).comp (continuous_id.div_const N)).const_smul N⁻¹,
    fun t F G c => ?_, fun t G c => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hQ.sum_inner_le (t / N) F G c) (sq_nonneg N⁻¹)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · simp only [real_inner_smul_left, ← mul_pow, Finset.mul_sum, mul_left_comm N⁻¹]
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  · have h := mul_le_mul_of_nonneg_left (hQ.norm_sum_le (t / N) G c) (sq_nonneg N⁻¹)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · simp only [smul_comm (c _) N⁻¹, ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- **A large gap.**  If no eigenvalue is smaller than `N` then bounded solutions of an equation
with a small term are unique and at most `12 / N` times the right hand side. -/
theorem exists_largeGap_green (hQ : IsSmallTerm b lam Q ε) (hε : 16 * ε ^ 2 ≤ 1) (hN : 0 < N)
    (hlam : ∀ k, N ≤ |lam k|) (hfin : ∀ M, ∃ F : Finset κ, ∀ k ∉ F, M ≤ |lam k|) :
    ∃ G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), ‖G‖ ≤ 12 / N ∧
      (∀ f : ℝ →ᵇ H, IsVaryingSolution b lam Q f (G f)) ∧
      ∀ f v : ℝ →ᵇ H, IsVaryingSolution b lam Q f v → v = G f := by
  have huniq : ∀ {f u u' : ℝ →ᵇ H}, IsVaryingSolution b lam Q f u →
      IsVaryingSolution b lam Q f u' → u = u' := fun {f u u'} h h' => by
    refine sub_eq_zero.1 (IsVaryingSolution.eq_zero ?_ hQ hε hN hlam hfin)
    simpa [← sub_eq_add_neg] using h.add (h'.smul (-1))
  have hgap : ∀ k, (1 : ℝ) ≤ |lam k / N| := fun k => by
    rw [abs_div, abs_of_pos hN, le_div_iff₀ hN, one_mul]
    exact hlam k
  have hfin' : ∀ M, ∃ F : Finset κ, ∀ k ∉ F, M ≤ |lam k / N| := fun M => by
    obtain ⟨F, hF⟩ := hfin (M * N)
    exact ⟨F, fun k hk => by
      rw [abs_div, abs_of_pos hN, le_div_iff₀ hN]
      exact hF k hk⟩
  have hexp : exp (1 / 2 : ℝ) ≤ 2 := by
    have h : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
      rw [← exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, exp_pos (1 / 2 : ℝ)]
  have hex : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsVaryingSolution b lam Q f v ∧
      ‖v‖ ≤ 12 / N * ‖f‖ := fun f => by
    set f' : ℝ →ᵇ H :=
      N⁻¹ • f.compContinuous ⟨fun t => t / N, continuous_id.div_const N⟩ with hf'
    obtain ⟨u, hu, huE⟩ :=
      exists_varyingSolution (hQ.scale N) hε zero_lt_one hgap hfin' f'
    have hfn : ‖f'‖ ≤ N⁻¹ * ‖f‖ := (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
      rw [hf', BoundedContinuousFunction.coe_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hN)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (inv_pos.2 hN).le
    refine ⟨u.compContinuous ⟨fun t => t * N, continuous_id.mul continuous_const⟩, fun k t => ?_,
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_⟩
    · refine ((hu k (t * N)).comp t ((hasDerivAt_id t).mul_const N)).congr_deriv ?_
      simp [hf', hN.ne', inner_smul_right, real_inner_smul_left]
      field_simp
    · refine norm_le_of_sum_sq_le (b := b) (by positivity) fun G => ?_
      refine le_trans (Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (sq_nonneg _) (hgap k))
        ((huE (t * N) G).trans ?_)
      rw [mul_pow, div_pow, div_one]
      calc exp (1 / 2) * (64 * ‖f'‖ ^ 2) ≤ 2 * (64 * (N⁻¹ * ‖f‖) ^ 2) := by
            gcongr
        _ ≤ _ := by
            rw [mul_pow, inv_pow, div_eq_mul_inv]
            nlinarith [mul_nonneg (inv_nonneg.2 (sq_nonneg N)) (sq_nonneg ‖f‖)]
  choose g hg hgn using hex
  exact ⟨LinearMap.mkContinuous
      { toFun := g
        map_add' := fun f f' => huniq (hg _) ((hg f).add (hg f'))
        map_smul' := fun c f => huniq (hg _) ((hg f).smul c) } (12 / N) hgn,
    LinearMap.mkContinuous_norm_le _ (by positivity) _, hg, fun f v hv => huniq hv (hg f)⟩

end Green

omit [CompleteSpace H] in
/-- A term which factors through operators small against the scale is small. -/
theorem isSmallTerm_of_factor {R : H →L[ℝ] H} (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫)
    (hρ0 : ∀ k, ρ k ≠ 0) {c ε : ℝ} (hc : 0 ≤ c) (hlam : ∀ k, |ρ k|⁻¹ ≤ c * |lam k|)
    {Q : ℝ → κ → H} {Φ Ψ : ℝ → H →L[ℝ] H} (hΦc : Continuous Φ)
    (hΦ : ∀ t k, Q t k = (ρ k)⁻¹ • Φ t (b k)) (hΨ : ∀ t j x, ⟪Q t j, R x⟫ = ⟪Ψ t x, b j⟫)
    (hΦε : ∀ t, ‖Φ t‖ * c ≤ ε) (hΨε : ∀ t, ‖Ψ t‖ * c ≤ ε) : IsSmallTerm b lam Q ε := by
  classical
  have hy : ∀ (F : Finset κ) (a : κ → ℝ), ‖∑ k ∈ F, (a k / ρ k) • b k‖ ^ 2 ≤
      c ^ 2 * ∑ k ∈ F, (lam k * a k) ^ 2 := fun F a => by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [starRingEnd_apply, star_trivial, ← sq, ← mul_pow]
    refine sq_le_sq.2 ?_
    rw [abs_div, div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg hc, ← mul_assoc,
      mul_comm (|a k|)]
    exact mul_le_mul_of_nonneg_right (hlam k) (abs_nonneg _)
  have hbd : ∀ (T : H →L[ℝ] H) (F : Finset κ) (a : κ → ℝ), ‖T‖ * c ≤ ε →
      ‖T (∑ k ∈ F, (a k / ρ k) • b k)‖ ^ 2 ≤ ε ^ 2 * ∑ k ∈ F, (lam k * a k) ^ 2 :=
    fun T F a hT => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2).trans ?_
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (hy F a) (sq_nonneg _)).trans ?_
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hT 2)
        (Finset.sum_nonneg fun k _ => sq_nonneg _)
  refine ⟨fun k => ?_, fun t F G a => ?_, fun t F a => ?_⟩
  · simp only [hΦ]
    exact ((ContinuousLinearMap.apply ℝ H (b k)).continuous.comp hΦc).const_smul (ρ k)⁻¹
  · have hx : R (∑ k ∈ F, (a k / ρ k) • b k) = ∑ k ∈ F, a k • b k :=
      ext_inner (b := b) fun j => by
        simp only [hρ, inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq]
        split_ifs <;> simp [mul_div_cancel₀ _ (hρ0 j)]
    refine le_trans (le_of_eq ?_) ((sum_inner_sq_le (b := b) G _).trans (hbd (Ψ t) F a (hΨε t)))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (Ψ t _) (b j), ← hΨ, hx]
    simp [inner_sum, inner_smul_right]
  · refine le_trans (le_of_eq ?_) (hbd (Φ t) F a (hΦε t))
    simp only [hΦ, map_sum, map_smul, smul_smul, div_eq_mul_inv]

/-- **A partition of the time.**  Finitely many windows, each as short as prescribed about its
centre in a bounded interval, with the two rays outside. -/
theorem exists_timePartition (a : ℝ) {η : ℝ → ℝ} (hη : ∀ s, 0 < η s) :
    ∃ (N : ℕ) (s : Fin N → ℝ) (σ ξ d : Fin N → ℝ → ℝ) (C : ℝ),
      (∀ j, Continuous (σ j)) ∧ (∀ j t, |σ j t - s j| < η (s j)) ∧
        (∀ j t, HasDerivAt (ξ j) (d j t) t) ∧ (∀ j, Continuous (d j)) ∧
        (∀ j t, |ξ j t| ≤ C ∧ |d j t| ≤ C) ∧ (∀ t, ∑ j, ξ j t = 1) ∧
        ∀ j t, ξ j t ≠ 0 → σ j t = t ∨ a ≤ t ∧ a ≤ σ j t ∨ t ≤ -a ∧ σ j t ≤ -a := by
  set a₁ := |a| + 1 with ha₁
  have ha : a ≤ a₁ := by linarith [le_abs_self a]
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -a₁) (b := a₁))
    (c := fun s => Metric.ball s (η s)) (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hη x)⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * a₁ / δ)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  set h := 2 * a₁ / M with hh
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  set x : ℕ → ℝ := fun k => -a₁ + k * h with hx
  have hxM : x M = a₁ := by
    simp only [hx, hh]
    field_simp
    ring
  have hxmem : ∀ k : Fin (M + 1), x k ∈ Icc (-a₁) a₁ := fun k =>
    ⟨by simp only [hx]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ)) hh0.le],
      hxM ▸ add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) hh0.le)⟩
  choose s hs using fun k : Fin (M + 1) => hleb (x k) (hxmem k)
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d₀, hχ, hdc, hχ01, hχ0, hχ1, hdC, -⟩ := hstep 0
  -- the steps: `τ 0 = 1`, `τ (M + 1) = 0` and between them a rise on each interval of the grid
  set τ : ℕ → ℝ → ℝ := fun k t =>
    if k = 0 then 1 else if M < k then 0 else χ ((t - x (k - 1)) / h)
  set τd : ℕ → ℝ → ℝ := fun k t =>
    if k = 0 then 0 else if M < k then 0 else d₀ ((t - x (k - 1)) / h) / h
  have hτd : ∀ k t, HasDerivAt (τ k) (τd k t) t := fun k t => by
    simp only [τ, τd]
    split_ifs
    · exact hasDerivAt_const t 1
    · exact hasDerivAt_const t 0
    · simpa [div_eq_mul_inv, Function.comp_def] using
        (hχ _).comp t (((hasDerivAt_id t).sub_const (x (k - 1))).div_const h)
  have hτc : ∀ k, Continuous (τd k) := fun k => by
    simp only [τd]
    split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact (hdc.comp ((continuous_id.sub continuous_const).div_const h)).div_const h
  have hτb : ∀ k t, τ k t ∈ Icc (0 : ℝ) 1 ∧ |τd k t| ≤ Cd / h := fun k t => by
    have : 0 ≤ Cd / h := by positivity
    simp only [τ, τd]
    split_ifs
    · exact ⟨right_mem_Icc.2 zero_le_one, by rwa [abs_zero]⟩
    · exact ⟨left_mem_Icc.2 zero_le_one, by rwa [abs_zero]⟩
    · refine ⟨hχ01 _, ?_⟩
      rw [abs_div, abs_of_pos hh0]
      exact (div_le_div_iff_of_pos_right hh0).2 (hdC _)
  have hxsucc : ∀ k : ℕ, x (k + 1) = x k + h := fun k => by
    simp only [hx, Nat.cast_succ]
    ring
  refine ⟨M + 1, s, fun k t => max (x k - h) (min (x k + h) t), fun k t => τ k t - τ (k + 1) t,
    fun k t => τd k t - τd (k + 1) t, max 2 (2 * (Cd / h)), fun k => by fun_prop,
    fun k t => ?_, fun k t => (hτd k t).sub (hτd (k + 1) t), fun k => (hτc k).sub (hτc (k + 1)),
    fun k t => ?_, fun t => ?_, fun k t ht => ?_⟩
  · have hb : max (x k - h) (min (x k + h) t) ∈ Metric.ball (x k) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      refine ⟨by linarith [le_max_left (x k - h) (min (x k + h) t)], ?_⟩
      linarith [max_le (by linarith : x k - h ≤ x k + h) (min_le_left (x k + h) t)]
    simpa [Real.dist_eq] using Metric.mem_ball.1 (hs k hb)
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hτb k t
    obtain ⟨⟨b1, b2⟩, b3⟩ := hτb (k + 1) t
    exact ⟨le_max_of_le_left (abs_le.2 ⟨by linarith, by linarith⟩),
      le_max_of_le_right ((abs_sub _ _).trans (by linarith))⟩
  · rw [Fin.sum_univ_eq_sum_range (fun k => τ k t - τ (k + 1) t),
      Finset.sum_range_sub' (fun k => τ k t)]
    simp [τ]
  · rcases le_or_gt (x k - h) t with h1 | h1
    · rcases le_or_gt t (x k + h) with h2 | h2
      · left
        dsimp only
        rw [min_eq_right h2, max_eq_right h1]
      · -- beyond the window: only the last one
        refine .inr (.inl ?_)
        dsimp only
        rw [min_eq_left h2.le, max_eq_right (by linarith)]
        have hk : (k : ℕ) = M := by
          by_contra hne
          have hlt : (k : ℕ) < M := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hne
          refine ht ?_
          have e1 : τ (k + 1) t = 1 := by
            simp only [τ, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
              if_neg (show ¬ M < (k : ℕ) + 1 by omega)]
            refine hχ1 _ ?_
            rw [zero_add, le_div_iff₀ hh0]
            linarith
          have e2 : τ k t = 1 := by
            simp only [τ]
            split_ifs with h3 h4
            · rfl
            · omega
            · refine hχ1 _ ?_
              have := hxsucc ((k : ℕ) - 1)
              rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h3)] at this
              rw [zero_add, le_div_iff₀ hh0]
              linarith
          show τ k t - τ (k + 1) t = 0
          rw [e1, e2, sub_self]
        rw [hk, hxM]
        constructor <;> linarith [hk ▸ h2, hxM]
    · refine .inr (.inr ?_)
      dsimp only
      rw [min_eq_right (by linarith : t ≤ x k + h), max_eq_left h1.le]
      have hk : (k : ℕ) = 0 := by
        by_contra hne
        refine ht ?_
        have e1 : τ k t = 0 := by
          simp only [τ, if_neg hne]
          split_ifs
          · rfl
          · refine hχ0 _ ?_
            have := hxsucc ((k : ℕ) - 1)
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at this
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le
        have e2 : τ (k + 1) t = 0 := by
          simp only [τ, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
          split_ifs
          · rfl
          · exact hχ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le)
        show τ k t - τ (k + 1) t = 0
        rw [e1, e2, sub_self]
      have hx0 : x 0 = -a₁ := by simp [hx]
      rw [hk, hx0] at h1 ⊢
      constructor <;> linarith

section Window

variable {i : S →ₗ[ℝ] H} {e : κ → S} {D : ℝ → S →ₗ[ℝ] H} {R : H →L[ℝ] H}
  (hi : DenseRange i) (hie : ∀ k, i (e k) = b k) (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫)
  (hρ0 : ∀ k, ρ k ≠ 0) (hD : ∀ t φ ψ, ⟪D t φ, i ψ⟫ = ⟪i φ, D t ψ⟫)
  {c : ℝ} (hc : 0 ≤ c) (hsc : ∀ k, |ρ k|⁻¹ ≤ c * |lam k|)

include hi hie hρ hρ0 hD hc hsc in
omit [CompleteSpace H] in
/-- In order zero the variation is a small term of the window. -/
theorem isSmallTerm_zero {P : ℝ → H →L[ℝ] H} (hP : ∀ t x φ, ⟪P t x, i φ⟫ = ⟪R x, D t φ⟫)
    (hcont : Continuous P) (hb : ∀ t, ‖P t‖ * c ≤ 1 / 4) :
    IsSmallTerm b lam (fun t k => D t (e k)) (1 / 4) := by
  have hRb : ∀ k, R (b k) = ρ k • b k := fun k => ext_inner (b := b) fun j => by
    rw [hρ, inner_smul_right]
    rcases eq_or_ne j k with rfl | hjk
    · rfl
    · simp [b.orthonormal.2 hjk]
  refine isSmallTerm_of_factor hρ hρ0 hc hsc hcont (fun t k => ?_)
    (fun t j x => by rw [← hie, hP, real_inner_comm]) hb hb
  exact sub_eq_zero.1 (hi.eq_zero_of_inner_left ℝ fun φ => by
    rw [inner_sub_left, real_inner_smul_left, hP, hRb, real_inner_smul_left, hD, hie,
      ← mul_assoc, inv_mul_cancel₀ (hρ0 k), one_mul, sub_self])

include hie hρ hρ0 hc hsc in
/-- In the order `m + 1` the variation is a small term of the window. -/
theorem exists_isSmallTerm_succ {m : ℕ} {Pm Pn : ℝ → H →L[ℝ] H}
    (hPm : ∀ t x φ, ⟪(R ^ m) (Pm t x), i φ⟫ = ⟪(R ^ (m + 1)) x, D t φ⟫)
    (hPn : ∀ t x φ, ⟪(R ^ (m + 1)) (Pn t x), i φ⟫ = ⟪(R ^ (m + 1 + 1)) x, D t φ⟫)
    (hcont : Continuous Pm) (hbm : ∀ t, ‖Pm t‖ * c ≤ 1 / 4) (hbn : ∀ t, ‖Pn t‖ * c ≤ 1 / 4) :
    ∃ Q, IsSmallTerm b lam Q (1 / 4) ∧
      ∀ t k u, ρ k ^ (m + 1) * ⟪Q t k, u⟫ = ⟪D t (e k), (R ^ (m + 1)) u⟫ := by
  set Q : ℝ → κ → H := fun t k => (ρ k)⁻¹ • ContinuousLinearMap.adjoint (Pm t) (b k) with hQ
  have hkey : ∀ t k u, ρ k ^ (m + 1) * ⟪Q t k, u⟫ = ⟪D t (e k), (R ^ (m + 1)) u⟫ :=
    fun t k u => by
      rw [real_inner_comm ((R ^ (m + 1)) u), ← hPm, hie, real_inner_comm (b k),
        inner_pow_of_diag hρ]
      simp only [hQ, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, pow_succ]
      rw [mul_assoc, ← mul_assoc (ρ k), mul_inv_cancel₀ (hρ0 k), one_mul]
  refine ⟨Q, isSmallTerm_of_factor hρ hρ0 hc hsc
    (Φ := fun t => ContinuousLinearMap.adjoint (Pm t))
    ((LinearIsometryEquiv.continuous _).comp hcont) (fun t k => rfl) (Ψ := Pn)
    (fun t j x => mul_left_cancel₀ (pow_ne_zero (m + 1) (hρ0 j)) (by
      rw [hkey, ← mul_apply_eq_comp (R ^ (m + 1)) R, ← pow_succ, real_inner_comm, ← hPn, hie,
        real_inner_comm (b j), inner_pow_of_diag hρ, real_inner_comm (b j)]))
    (fun t => by rw [LinearIsometryEquiv.norm_map]; exact hbm t) hbn, hkey⟩

end Window

/-- `As` is the path `A` from the order `n + 1` to the order `n` of the scale of `R₀`, and it is
continuous. -/
def IsOrderPath (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (R₀ : H →L[ℝ] H) (n : ℕ)
    (As : ℝ → H →L[ℝ] H) : Prop :=
  Continuous As ∧ ∀ t x φ, ⟪(R₀ ^ n) (As t x), i φ⟫ = ⟪(R₀ ^ (n + 1)) x, A t φ⟫

/-- `As` is the family of paths `A` from the order `n + 1` to the order `n` of the scale of `R₀`,
continuous in the parameter and the time together. -/
def IsOrderFamily {X : Type*} [TopologicalSpace X] (i : S →ₗ[ℝ] H) (A : X → ℝ → S →ₗ[ℝ] H)
    (R₀ : H →L[ℝ] H) (n : ℕ) (As : X → ℝ → H →L[ℝ] H) : Prop :=
  Continuous (fun z : X × ℝ => As z.1 z.2) ∧
    ∀ x t v φ, ⟪(R₀ ^ n) (As x t v), i φ⟫ = ⟪(R₀ ^ (n + 1)) v, A x t φ⟫

section Family

variable {X : Type*} [TopologicalSpace X] {i : S →ₗ[ℝ] H} {A : X → ℝ → S →ₗ[ℝ] H}
  {R₀ : H →L[ℝ] H} {A₁ : X → ℝ → H →L[ℝ] H} {a : ℝ} {x₀ : X}
  (hi : DenseRange i) (hsymm : ∀ x t φ ψ, ⟪A x t φ, i ψ⟫ = ⟪i φ, A x t ψ⟫)
  (hA₁c : Continuous fun z : X × ℝ => A₁ z.1 z.2)
  (hA₁ : ∀ x t v φ, ⟪A₁ x t v, i φ⟫ = ⟪R₀ v, A x t φ⟫)
  (hAp : ∀ x t, a ≤ t → A x t = A x a) (hAm : ∀ x t, t ≤ -a → A x t = A x (-a))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam ρ : κ → ℝ) (R : H →L[ℝ] H)
    (c : ℝ), (∀ k, i (e k) = b k) ∧ (∀ k, A x₀ s (e k) = lam k • b k) ∧
      (∀ M, ∃ F : Finset κ, ∀ k ∉ F, M ≤ |lam k|) ∧ (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧
      (∀ k, ρ k ≠ 0) ∧ (∀ k, |ρ k|⁻¹ ≤ c * (1 + |lam k|)) ∧
      ∀ n, ∃ L L' : H →L[ℝ] H, (∀ x, (R ^ n) (L x) = (R₀ ^ n) x) ∧
        ∀ x, (R₀ ^ n) (L' x) = (R ^ n) x)

include hi hsymm hA₁c hA₁ in
/-- **The small term of a window in an order.**  It is the variation read in that order. -/
theorem exists_orderTerm_near {κ : Type} {b : HilbertBasis κ ℝ H} {e : κ → S} {ρ : κ → ℝ}
    {R : H →L[ℝ] H} {s : ℝ} (hie : ∀ k, i (e k) = b k)
    (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) (hρ0 : ∀ k, ρ k ≠ 0)
    (hL : ∀ n, ∃ L L' : H →L[ℝ] H, (∀ x, (R ^ n) (L x) = (R₀ ^ n) x) ∧
      ∀ x, (R₀ ^ n) (L' x) = (R ^ n) x)
    {c : ℝ} (hc : 0 ≤ c) {n : ℕ}
    (hn : n = 0 ∨
      (∃ As, IsOrderFamily i A R₀ (n - 1) As) ∧ ∃ As, IsOrderFamily i A R₀ n As) :
    ∃ U ∈ 𝓝 x₀, ∃ η > 0, ∀ x ∈ U, ∀ σ : ℝ → ℝ, Continuous σ → (∀ t, |σ t - s| < η) →
      ∀ lam' : κ → ℝ, (∀ k, |ρ k|⁻¹ ≤ c * |lam' k|) → ∃ Q, IsSmallTerm b lam' Q (1 / 4) ∧
        ∀ t k u, ρ k ^ n * ⟪Q t k, u⟫ = ⟪(A x (σ t) - A x₀ s) (e k), (R ^ n) u⟫ := by
  have hsmall : ∀ Δ : X × ℝ → H →L[ℝ] H, Continuous Δ → Δ (x₀, s) = 0 →
      ∀ᶠ z in 𝓝 (x₀, s), ‖Δ z‖ * c ≤ 1 / 4 := fun Δ hΔ h0 => by
    have h := (hΔ.norm.mul_const c).tendsto (x₀, s)
    rw [h0, norm_zero, zero_mul] at h
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun t ht => le_of_lt ht
  have hD : ∀ (x : X) (σ : ℝ → ℝ), ∀ t φ ψ,
      ⟪(A x (σ t) - A x₀ s) φ, i ψ⟫ = ⟪i φ, (A x (σ t) - A x₀ s) ψ⟫ := fun x σ t φ ψ => by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hsymm]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨-, L', -, hL'⟩ := hL 1
    set Δ := fun z : X × ℝ => (A₁ z.1 z.2 - A₁ x₀ s) ∘L L'
    have hΔ : Continuous Δ := (hA₁c.sub continuous_const).clm_comp continuous_const
    obtain ⟨U, hU, V, hV, hball⟩ := mem_nhds_prod_iff.1 (hsmall Δ hΔ (by simp [Δ]))
    obtain ⟨η, hη, hV'⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨U, hU, η, hη, fun x hx σ hσ hση lam' hsc => ⟨fun t k => (A x (σ t) - A x₀ s) (e k),
      isSmallTerm_zero (D := fun t => A x (σ t) - A x₀ s) hi hie hρ hρ0 (hD x σ) hc hsc
        (P := fun t => Δ (x, σ t)) (fun t v φ => ?_) (hΔ.comp (continuous_const.prodMk hσ))
        fun t => hball (mk_mem_prod hx (hV' (hση t))),
      fun t k u => by rw [pow_zero, pow_zero, one_mul, one_apply_eq_self]⟩⟩
    simp only [pow_one] at hL'
    simp only [Δ, ContinuousLinearMap.comp_apply, sub_apply, LinearMap.sub_apply,
      inner_sub_left, inner_sub_right, hA₁, hL']
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨⟨Am', hAmc, hAm'⟩, An', hAnc, hAn'⟩ := hn.resolve_left (by omega)
    simp only [Nat.add_sub_cancel] at hAm'
    obtain ⟨Lm, -, hLm, -⟩ := hL m
    obtain ⟨L, L', hLn, hLn'⟩ := hL (m + 1)
    obtain ⟨-, L₂', -, hL₂'⟩ := hL (m + 1 + 1)
    set Δm := fun z : X × ℝ => Lm ∘L (Am' z.1 z.2 - Am' x₀ s) ∘L L'
    set Δn := fun z : X × ℝ => L ∘L (An' z.1 z.2 - An' x₀ s) ∘L L₂'
    have hcm : Continuous Δm :=
      continuous_const.clm_comp ((hAmc.sub continuous_const).clm_comp continuous_const)
    have hcn : Continuous Δn :=
      continuous_const.clm_comp ((hAnc.sub continuous_const).clm_comp continuous_const)
    obtain ⟨U, hU, V, hV, hball⟩ := mem_nhds_prod_iff.1
      ((hsmall Δm hcm (by simp [Δm])).and (hsmall Δn hcn (by simp [Δn])))
    obtain ⟨η, hη, hV'⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨U, hU, η, hη, fun x hx σ hσ hση lam' hsc => exists_isSmallTerm_succ
      (D := fun t => A x (σ t) - A x₀ s) (m := m) hie hρ hρ0 hc hsc
      (Pm := fun t => Δm (x, σ t)) (Pn := fun t => Δn (x, σ t)) (fun t v φ => ?_)
      (fun t v φ => ?_) (hcm.comp (continuous_const.prodMk hσ))
      (fun t => (hball (mk_mem_prod hx (hV' (hση t)))).1)
      fun t => (hball (mk_mem_prod hx (hV' (hση t)))).2⟩
    · simp only [Δm, ContinuousLinearMap.comp_apply, hLm, sub_apply, map_sub,
        LinearMap.sub_apply, inner_sub_left, inner_sub_right, hAm', hLn']
    · simp only [Δn, ContinuousLinearMap.comp_apply, hLn, sub_apply, map_sub,
        LinearMap.sub_apply, inner_sub_left, inner_sub_right, hAn', hL₂']

variable {p q : ℕ}
  (hp : p = 0 ∨ (∃ As, IsOrderFamily i A R₀ (p - 1) As) ∧ ∃ As, IsOrderFamily i A R₀ p As)
  (hpq : p + q = 0 ∨
    (∃ As, IsOrderFamily i A R₀ (p + q - 1) As) ∧ ∃ As, IsOrderFamily i A R₀ (p + q) As)
  (hinj : Function.Injective (R₀ ^ p : H →L[ℝ] H))

include hi hsymm hA₁c hA₁ heig hp hpq hinj in
/-- **A window.**  Near each time and parameter a cut-off solution in the order `p` is an affine
function of the solution, small for a large threshold `N`, with a lift to the order `p + q`; its
constant part is bounded by the right hand side and the solution. -/
theorem exists_movingWindow (s : ℝ) :
    ∃ W ∈ 𝓝 x₀, ∃ η > 0, ∀ σ ξ d : ℝ → ℝ, Continuous σ → (∀ t, |σ t - s| < η) →
      (∀ t, HasDerivAt ξ (d t) t) → Continuous d → ∀ C, (∀ t, |ξ t| ≤ C ∧ |d t| ≤ C) →
      ∀ β : ℝ, ∃ K, ∀ N : ℝ, 1 ≤ N → ∃ K', ∀ x ∈ W, (∀ t, ξ t ≠ 0 → A x t = A x (σ t)) →
        ∀ B B' : ℝ →ᵇ (H →L[ℝ] H), ‖B‖ ≤ β → ‖B'‖ ≤ β →
          (∀ t v, (R₀ ^ q) (B' t v) = B t ((R₀ ^ q) v)) → ∀ f y : ℝ →ᵇ H,
          IsWeakPath i (A x) 0 (fun t => (R₀ ^ p) ((R₀ ^ q) (f t) - B t (y t)))
            (fun t => (R₀ ^ p) (y t)) →
          ∃ (T T₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (r r₀ : ℝ →ᵇ H), ‖T‖ ≤ K / N ∧ ‖T₀‖ ≤ K / N ∧
            ‖r‖ ≤ K' * (‖f‖ + ‖y‖) ∧ (∀ t, ξ t • y t = r₀ t + T₀ y t) ∧
            ∀ w, mulOp (BoundedContinuousFunction.const ℝ (R₀ ^ q)) (r + T w) =
              r₀ + T₀ (mulOp (BoundedContinuousFunction.const ℝ (R₀ ^ q)) w) := by
  obtain ⟨κ, b, e, lam, ρ, R, c, hie, hAe, hfin, hρ, hρ0, hc, hL⟩ := heig s
  set c' := 2 * |c| with hc'
  obtain ⟨W₁, hW₁, η₁, hη₁, hQp⟩ :=
    exists_orderTerm_near hi hsymm hA₁c hA₁ (s := s) hie hρ hρ0 hL (c := c') (by positivity) hp
  obtain ⟨W₂, hW₂, η₂, hη₂, hQn⟩ :=
    exists_orderTerm_near hi hsymm hA₁c hA₁ (s := s) hie hρ hρ0 hL (c := c') (by positivity) hpq
  obtain ⟨Lp, Lp', hLp, hLp'⟩ := hL p
  obtain ⟨L, L', hLn, hLn'⟩ := hL (p + q)
  refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, min η₁ η₂, lt_min hη₁ hη₂,
    fun σ ξ d hσ hση hξ hd C hC β =>
    ⟨12 * (max ‖Lp'‖ ‖L'‖ * (|C| * (‖L‖ + ‖L‖ * |β| + ‖Lp‖ + ‖Lp‖ * |β|))), fun N hN => ?_⟩⟩
  classical
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨F, hF⟩ := hfin N
  set lam' := fun k => if k ∈ F then max N |lam k| else lam k with hlam'
  have hgap : ∀ k, N ≤ |lam' k| := fun k => by
    simp only [hlam']
    split_ifs with hk
    exacts [(le_max_left _ _).trans (le_abs_self _), hF k hk]
  have hfin' : ∀ M, ∃ K : Finset κ, ∀ k ∉ K, M ≤ |lam' k| := fun M => by
    obtain ⟨K, hK⟩ := hfin M
    refine ⟨K ∪ F, fun k hk => ?_⟩
    rw [Finset.notMem_union] at hk
    simpa only [hlam', if_neg hk.2] using hK k hk.1
  have hsc : ∀ k, |ρ k|⁻¹ ≤ c' * |lam' k| := fun k => by
    refine (hc k).trans ?_
    have h1 : |lam k| ≤ |lam' k| := by
      simp only [hlam']
      split_ifs
      exacts [(le_max_right N _).trans (le_abs_self _), le_rfl]
    calc c * (1 + |lam k|) ≤ |c| * (|lam' k| + |lam' k|) :=
          mul_le_mul (le_abs_self c) (add_le_add (hN.trans (hgap k)) h1) (by positivity)
            (abs_nonneg c)
      _ = _ := by rw [hc']; ring
  have hpow := fun n k x => inner_pow_of_diag (b := b) hρ n k x
  have hRinj : ∀ n, Function.Injective (R ^ n : H →L[ℝ] H) := fun n x z hxz =>
    ext_inner (b := b) fun k => mul_left_cancel₀ (pow_ne_zero n (hρ0 k)) (by
      rw [← hpow, ← hpow, hxz])
  have happ : ∀ (S : H →L[ℝ] H) j l x, (S ^ (j + l)) x = (S ^ j) ((S ^ l) x) := fun S j l x => by
    rw [pow_add, mul_apply_eq_comp]
  have hLq : ∀ x, Lp ((R₀ ^ q) x) = (R ^ q) (L x) := fun x => hRinj p (by
    rw [hLp, ← happ, ← happ, hLn])
  have hLq' : ∀ x, (R₀ ^ q) (L' x) = Lp' ((R ^ q) x) := fun x => hinj (by
    rw [hLp', ← happ, ← happ, hLn'])
  have hLid : ∀ x, Lp' (Lp x) = x := fun x => hinj (by rw [hLp', hLp])
  let cst := fun M : H →L[ℝ] H => BoundedContinuousFunction.const ℝ M
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  have hξb : ∀ t, |ξ t| ≤ |C| := fun t => (hC t).1.trans (le_abs_self C)
  have hdb : ∀ t, |d t| ≤ |C| := fun t => (hC t).2.trans (le_abs_self C)
  have hscale : ∀ (χ : ℝ → ℝ) (hχ : Continuous χ) (hb : ∀ t, |χ t| ≤ |C|)
      (M : ℝ →ᵇ (H →L[ℝ] H)), ‖mulOp (scalePath χ hχ hb M)‖ ≤ |C| * ‖M‖ := fun χ hχ hb M =>
    norm_mulOp_le_of_forall (by positivity) fun t => by
      rw [scalePath_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb t) (M.norm_coe_le_norm t) (norm_nonneg _) (abs_nonneg C)
  set P : H →L[ℝ] H := ∑ k ∈ F,
    (((lam' k - lam k) * (ρ k ^ q)⁻¹) • innerSL ℝ (b k)).smulRight (b k) with hP
  have hK : ∀ k x, ⟪b k, (R ^ q) (P x)⟫ = (lam' k - lam k) * ⟪b k, x⟫ := fun k x => by
    rw [hpow, hP]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, inner_sum, inner_smul_right, smul_eq_mul,
      orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · field_simp [pow_ne_zero q (hρ0 k)]
    · simp [hlam', hk]
  let comp : (H →L[ℝ] H) → (ℝ →ᵇ (H →L[ℝ] H)) → (ℝ →ᵇ (H →L[ℝ] H)) := fun S M =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => S ∘L M t)
      (continuous_const.clm_comp M.continuous) (‖S‖ * ‖M‖) fun t =>
      (S.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (M.norm_coe_le_norm t) (norm_nonneg S))
  have hnorm : ∀ (S : H →L[ℝ] H) (M : ℝ →ᵇ (H →L[ℝ] H)) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      ‖G‖ ≤ 12 / N → ∀ S' : H →L[ℝ] H, ‖mulOp (cst S') ∘L G ∘L
        (mulOp (scalePath d hd hdb (cst S)) - mulOp (scalePath ξ hξc hξb (comp S M)))‖ ≤
          ‖S'‖ * (12 / N * (|C| * ‖S‖ + |C| * (‖S‖ * ‖M‖))) := fun S M G hG S' =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_mulOp_le_of_forall (norm_nonneg _) fun _ => le_rfl)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hG
        ((norm_sub_le _ _).trans (add_le_add
          ((hscale _ _ _ _).trans (mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.norm_const_le _) (abs_nonneg C)))
          ((hscale _ _ _ _).trans (mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _)
            (abs_nonneg C)))))
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (norm_nonneg _))
  refine ⟨|C| * ‖L'‖ * (12 / N) * (‖L‖ + ‖P ∘L Lp‖), fun x hx hA B B' hBβ hBβ' hB f y hy => ?_⟩
  have hBa : ‖B‖ ≤ |β| := hBβ.trans (le_abs_self β)
  have hBa' : ‖B'‖ ≤ |β| := hBβ'.trans (le_abs_self β)
  obtain ⟨Qp, hQps, hkp⟩ :=
    hQp x hx.1 σ hσ (fun t => (hση t).trans_le (min_le_left _ _)) lam' hsc
  obtain ⟨Qn, hQns, hkn⟩ :=
    hQn x hx.2 σ hσ (fun t => (hση t).trans_le (min_le_right _ _)) lam' hsc
  obtain ⟨Gp, hGp, -, hGu⟩ := exists_largeGap_green hQps (by norm_num) hN0 hgap hfin'
  obtain ⟨Gn, hGn, hGs, -⟩ := exists_largeGap_green hQns (by norm_num) hN0 hgap hfin'
  -- the Green operators commute with the inclusion
  have hGR : ∀ g, mulOp (cst (R ^ q)) (Gn g) = Gp (mulOp (cst (R ^ q)) g) := fun g =>
    hGu _ _ fun k t => by
      simp only [cst, mulOp_apply, BoundedContinuousFunction.const_apply, hpow]
      refine ((hGs g k t).const_mul (ρ k ^ q)).congr_deriv
        (mul_left_cancel₀ (pow_ne_zero p (hρ0 k)) ?_)
      simp only [mul_sub]
      rw [hkp, ← happ, ← hkn, pow_add]
      ring
  set U := mulOp (scalePath d hd hdb (cst L)) - mulOp (scalePath ξ hξc hξb (comp L B'))
  set U₀ := mulOp (scalePath d hd hdb (cst Lp)) - mulOp (scalePath ξ hξc hξb (comp Lp B))
  set g := mulOp (scalePath ξ hξc hξb (cst L)) f + mulOp (scalePath ξ hξc hξb (cst (P ∘L Lp))) y
    with hg
  refine ⟨mulOp (cst L') ∘L Gn ∘L U, mulOp (cst Lp') ∘L Gp ∘L U₀, mulOp (cst L') (Gn g),
    mulOp (cst Lp') (Gp (mulOp (cst (R ^ q)) g)), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · calc _ ≤ ‖L'‖ * (12 / N * (|C| * ‖L‖ + |C| * (‖L‖ * ‖B'‖))) := hnorm L B' Gn hGn L'
      _ ≤ max ‖Lp'‖ ‖L'‖ * (12 / N * (|C| * (‖L‖ + ‖L‖ * |β| + ‖Lp‖ + ‖Lp‖ * |β|))) := by
          refine mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity) (le_max_of_le_left (norm_nonneg _))
          linarith [mul_nonneg (abs_nonneg C) (norm_nonneg Lp),
            mul_le_mul_of_nonneg_left hBa' (mul_nonneg (abs_nonneg C) (norm_nonneg L)),
            mul_nonneg (abs_nonneg C) (mul_nonneg (norm_nonneg Lp) (abs_nonneg β))]
      _ = _ := by ring
  · calc _ ≤ ‖Lp'‖ * (12 / N * (|C| * ‖Lp‖ + |C| * (‖Lp‖ * ‖B‖))) := hnorm Lp B Gp hGp Lp'
      _ ≤ max ‖Lp'‖ ‖L'‖ * (12 / N * (|C| * (‖L‖ + ‖L‖ * |β| + ‖Lp‖ + ‖Lp‖ * |β|))) := by
          refine mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity) (le_max_of_le_left (norm_nonneg _))
          linarith [mul_nonneg (abs_nonneg C) (norm_nonneg L),
            mul_le_mul_of_nonneg_left hBa (mul_nonneg (abs_nonneg C) (norm_nonneg Lp)),
            mul_nonneg (abs_nonneg C) (mul_nonneg (norm_nonneg L) (abs_nonneg β))]
      _ = _ := by ring
  · have hg' : ‖g‖ ≤ |C| * ‖L‖ * ‖f‖ + |C| * ‖P ∘L Lp‖ * ‖y‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((hscale _ _ _ _).trans (mul_le_mul_of_nonneg_left
            (BoundedContinuousFunction.norm_const_le _) (abs_nonneg C))) (norm_nonneg _))
    calc _ ≤ ‖L'‖ * (12 / N * ‖g‖) := ((mulOp (cst L')).le_opNorm _).trans
          (mul_le_mul (norm_mulOp_le_of_forall (norm_nonneg _) fun _ => le_rfl)
            ((Gn.le_opNorm g).trans (mul_le_mul_of_nonneg_right hGn (norm_nonneg _)))
            (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖L'‖ * (12 / N * (|C| * (‖L‖ + ‖P ∘L Lp‖) * (‖f‖ + ‖y‖))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg'.trans ?_)
            (by positivity)) (norm_nonneg _)
          nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C) (norm_nonneg L)) (norm_nonneg y),
            mul_nonneg (mul_nonneg (abs_nonneg C) (norm_nonneg (P ∘L Lp))) (norm_nonneg f)]
      _ = _ := by ring
  · have hz : mulOp (scalePath ξ hξc hξb (cst Lp)) y =
        Gp (mulOp (cst (R ^ q)) g + U₀ y) := by
      refine hGu _ _ fun k t => ?_
      have h := (hξ t).mul (hy (e k) t)
      simp only [hie, real_inner_comm (b k), ← hLp, hpow] at h
      simp only [cst, mulOp_apply, scalePath_apply, BoundedContinuousFunction.const_apply,
        smul_apply, inner_smul_right]
      have hfun : ∀ r : ℝ, (ρ k ^ p)⁻¹ * (ξ r * (ρ k ^ p * ⟪b k, Lp (y r)⟫)) =
          ξ r * ⟪b k, Lp (y r)⟫ := fun r => by
        field_simp [pow_ne_zero p (hρ0 k)]
      refine ((h.const_mul (ρ k ^ p)⁻¹).congr_of_eventuallyEq
        (.of_eq (funext fun r => (hfun r).symm))).congr_deriv
          (mul_left_cancel₀ (pow_ne_zero p (hρ0 k)) ?_)
      rw [mul_inv_cancel_left₀ (pow_ne_zero p (hρ0 k))]
      simp only [hg, U₀, cst, comp, BoundedContinuousFunction.coe_add, Pi.add_apply, sub_apply,
        BoundedContinuousFunction.coe_sub, Pi.sub_apply, mulOp_apply, scalePath_apply,
        BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        Pi.zero_apply, zero_apply, inner_zero_right, smul_apply, ContinuousLinearMap.comp_apply,
        map_add, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right, hK,
        ← hLq, mul_sub, sub_zero]
      rcases eq_or_ne (ξ t) 0 with h0 | h0
      · rw [h0]
        ring
      · have hk := hkp t k (Lp (y t))
        simp only [LinearMap.sub_apply, inner_sub_left, hAe, real_inner_smul_left, hpow] at hk
        rw [hA t h0, real_inner_comm (A x (σ t) (e k))]
        linear_combination ξ t * hk
    intro t
    have h := congrArg (fun x => Lp' x) (DFunLike.congr_fun hz t)
    simpa [cst, map_add, hLid] using h
  · rw [map_add]
    have hR : ∀ u, mulOp (cst (R₀ ^ q)) (mulOp (cst L') u) =
        mulOp (cst Lp') (mulOp (cst (R ^ q)) u) := fun u =>
      BoundedContinuousFunction.ext fun t => by simp [cst, hLq']
    have hU : mulOp (cst (R ^ q)) (U w) = U₀ (mulOp (cst (R₀ ^ q)) w) :=
      BoundedContinuousFunction.ext fun t => by
        simp [cst, comp, U, U₀, ← hLq, hB]
    simp only [cst, ContinuousLinearMap.comp_apply] at hR hU hGR ⊢
    simp only [hR, hGR, hU]

include hi hsymm hA₁c hA₁ hAp hAm heig hp hpq hinj in
/-- **Gain of orders with a bound.**  Near a parameter the gain is uniform: a bounded solution in
the order `p` whose right hand side and term of order zero lie in the order `p + q` lies in that
order, bounded there by the right hand side and its bound in the order `p`. -/
theorem exists_lift_moving_bound : ∃ W ∈ 𝓝 x₀, ∀ β : ℝ, ∃ C, ∀ x ∈ W,
    ∀ B B' : ℝ →ᵇ (H →L[ℝ] H), ‖B‖ ≤ β → ‖B'‖ ≤ β →
      (∀ t v, (R₀ ^ q) (B' t v) = B t ((R₀ ^ q) v)) → ∀ f y : ℝ →ᵇ H,
      IsWeakPath i (A x) 0 (fun t => (R₀ ^ p) ((R₀ ^ q) (f t) - B t (y t)))
        (fun t => (R₀ ^ p) (y t)) →
      ∃ y' : ℝ →ᵇ H, (∀ t, (R₀ ^ q) (y' t) = y t) ∧ ‖y'‖ ≤ C * (‖f‖ + ‖y‖) := by
  choose W hW η hη hwin using exists_movingWindow hi hsymm hA₁c hA₁ heig hp hpq hinj
  obtain ⟨J, s, σ, ξ, d, Cξ, hσ, hση, hξ, hd, hC, hone, hmem⟩ := exists_timePartition a hη
  refine ⟨⋂ j, W (s j), iInter_mem.2 fun j => hW _, fun β => ?_⟩
  choose K hK using fun j =>
    hwin (s j) (σ j) (ξ j) (d j) (hσ j) (hση j) (hξ j) (hd j) Cξ (hC j) β
  set N := 1 + 2 * ∑ j, |K j| with hNdef
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  choose K' hK' using fun j => hK j N hN
  refine ⟨2 * ∑ j, K' j, fun x hx B B' hBβ hBβ' hB f y hy => ?_⟩
  choose T T₀ r r₀ hT hT₀ hr hfix hlift using fun j => hK' j x (mem_iInter.1 hx j)
    (fun t ht => by
      rcases hmem j t ht with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h]
      · rw [hAp x t h, hAp x _ h']
      · rw [hAm x t h, hAm x _ h'])
    B B' hBβ hBβ' hB f y hy
  have hnorm : ∀ W : Fin J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), (∀ j, ‖W j‖ ≤ K j / N) →
      ‖∑ j, W j‖ ≤ 1 / 2 := fun W hW => by
    refine (norm_sum_le Finset.univ W).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      (hW j).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
    linarith
  set U := Units.oneSub (∑ j, T j) ((hnorm T hT).trans_lt (by norm_num))
  set w := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (∑ j, r j)
  have hw : w = ∑ j, (r j + T j w) := by
    have h := congrArg (fun M : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => M (∑ j, r j)) U.mul_inv
    simp only [U, Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      sum_apply] at h
    rw [Finset.sum_add_distrib]
    exact sub_eq_iff_eq_add.1 h
  set RR := mulOp (BoundedContinuousFunction.const ℝ (R₀ ^ q))
  have hbound : ‖w‖ ≤ 2 * (∑ j, K' j) * (‖f‖ + ‖y‖) := by
    have h1 : ‖w‖ ≤ (∑ j, K' j) * (‖f‖ + ‖y‖) + 1 / 2 * ‖w‖ := by
      conv_lhs => rw [hw, Finset.sum_add_distrib, ← sum_apply]
      exact (norm_add_le _ _).trans (add_le_add
        (((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hr j)).trans_eq
          (Finset.sum_mul ..).symm)
        (((∑ j, T j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm T hT) (norm_nonneg _))))
    linarith
  refine ⟨w, fun t => ?_, hbound⟩
  have hω : RR w = ∑ j, (r₀ j + T₀ j (RR w)) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hlift j w
  have hy' : y = ∑ j, (r₀ j + T₀ j y) := BoundedContinuousFunction.ext fun u => by
    simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
      BoundedContinuousFunction.coe_add, Pi.add_apply, ← hfix, ← Finset.sum_smul, hone, one_smul]
  have hzero : RR w - y = 0 := norm_le_zero_iff.1 (by
    have h : RR w - y = (∑ j, T₀ j) (RR w - y) := by
      conv_lhs => rw [hω]; arg 2; rw [hy']
      simp [Finset.sum_add_distrib]
    have h2 := (congrArg norm h).trans_le (((∑ j, T₀ j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm T₀ hT₀) (norm_nonneg _)))
    linarith)
  exact DFunLike.congr_fun (sub_eq_zero.1 hzero) t

end Family

variable {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {R₀ : H →L[ℝ] H}
  {A₁ : ℝ → H →L[ℝ] H} {a : ℝ} {Ap Am : S →ₗ[ℝ] H}
  (hi : DenseRange i) (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hR₀ : Function.Injective R₀) (hA₁c : Continuous A₁)
  (hA₁ : ∀ t x φ, ⟪A₁ t x, i φ⟫ = ⟪R₀ x, A t φ⟫)
  (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam ρ : κ → ℝ) (R : H →L[ℝ] H)
    (c : ℝ), (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      (∀ M, ∃ F : Finset κ, ∀ k ∉ F, M ≤ |lam k|) ∧ (∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) ∧
      (∀ k, ρ k ≠ 0) ∧ (∀ k, |ρ k|⁻¹ ≤ c * (1 + |lam k|)) ∧
      ∀ n, ∃ L L' : H →L[ℝ] H, (∀ x, (R ^ n) (L x) = (R₀ ^ n) x) ∧
        ∀ x, (R₀ ^ n) (L' x) = (R ^ n) x)

include hi hsymm hA₁c hA₁ hAp hAm heig in
/-- **Gain of orders.**  A bounded solution in the order `p` whose right hand side and term of
order zero lie in the order `p + q` lies in that order. -/
theorem exists_lift_moving_order {p q : ℕ} {B' : ℝ →ᵇ (H →L[ℝ] H)}
    (hp : p = 0 ∨ (∃ As, IsOrderPath i A R₀ (p - 1) As) ∧ ∃ As, IsOrderPath i A R₀ p As)
    (hpq : p + q = 0 ∨
      (∃ As, IsOrderPath i A R₀ (p + q - 1) As) ∧ ∃ As, IsOrderPath i A R₀ (p + q) As)
    (hinj : Function.Injective (R₀ ^ p : H →L[ℝ] H))
    (hB : ∀ t x, (R₀ ^ q) (B' t x) = B t ((R₀ ^ q) x)) {f y : ℝ →ᵇ H}
    (hy : IsWeakPath i A 0 (fun t => (R₀ ^ p) ((R₀ ^ q) (f t) - B t (y t)))
      fun t => (R₀ ^ p) (y t)) : ∃ y' : ℝ →ᵇ H, ∀ t, (R₀ ^ q) (y' t) = y t := by
  have hfam : ∀ {n}, (∃ As, IsOrderPath i A R₀ n As) →
      ∃ As, IsOrderFamily i (fun _ : Unit => A) R₀ n As :=
    fun ⟨As, hc, h⟩ => ⟨fun _ => As, hc.comp continuous_snd, fun _ => h⟩
  obtain ⟨W, hW, hall⟩ := exists_lift_moving_bound (A := fun _ : Unit => A) (A₁ := fun _ => A₁)
    (a := a) (x₀ := ()) hi (fun _ => hsymm) (hA₁c.comp continuous_snd) (fun _ => hA₁)
    (fun _ t ht => (hAp t ht).trans (hAp a le_rfl).symm)
    (fun _ t ht => (hAm t ht).trans (hAm (-a) le_rfl).symm) heig
    (hp.imp_right (And.imp hfam hfam)) (hpq.imp_right (And.imp hfam hfam)) hinj
  obtain ⟨C, hC⟩ := hall (max ‖B‖ ‖B'‖)
  obtain ⟨y', hy', -⟩ := hC () (mem_of_mem_nhds hW) B B' (le_max_left _ _) (le_max_right _ _) hB
    f y hy
  exact ⟨y', hy'⟩

include hi hsymm hA₁c hA₁ hAp hAm heig in
/-- **Gain of orders from order zero.**  A bounded solution of the moving equation whose right
hand side and term of order zero lie in an order lies in it. -/
theorem exists_lift_moving {m : ℕ} {Asm Asn : ℝ → H →L[ℝ] H} {B' : ℝ →ᵇ (H →L[ℝ] H)}
    (hAsm : Continuous Asm)
    (hAsm' : ∀ t x φ, ⟪(R₀ ^ m) (Asm t x), i φ⟫ = ⟪(R₀ ^ (m + 1)) x, A t φ⟫)
    (hAsn : Continuous Asn)
    (hAsn' : ∀ t x φ, ⟪(R₀ ^ (m + 1)) (Asn t x), i φ⟫ = ⟪(R₀ ^ (m + 1 + 1)) x, A t φ⟫)
    (hB : ∀ t x, (R₀ ^ (m + 1)) (B' t x) = B t ((R₀ ^ (m + 1)) x))
    {f f' v : ℝ →ᵇ H} (hf : ∀ t, (R₀ ^ (m + 1)) (f' t) = f t) (hv : IsWeakPath i A B f v) :
    ∃ v' : ℝ →ᵇ H, ∀ t, (R₀ ^ (m + 1)) (v' t) = v t :=
  exists_lift_moving_order hi hsymm hA₁c hA₁ hAp hAm heig (p := 0) (q := m + 1) (.inl rfl)
    (.inr ⟨⟨Asm, by rw [zero_add, Nat.add_sub_cancel]; exact ⟨hAsm, hAsm'⟩⟩,
      ⟨Asn, by rw [zero_add]; exact ⟨hAsn, hAsn'⟩⟩⟩)
    (fun _ _ h => h) hB (f := f') (y := v) fun φ t => by
      refine (hv φ t).congr_deriv ?_
      simp [hf, inner_sub_left]
      ring

include hi hsymm hR₀ hA₁c hA₁ hAp hAm heig in
/-- **Smoothness in time.**  If in every high order the operator, the term of order zero and the
right hand side are bounded smooth then so is a bounded solution in every order. -/
theorem exists_smooth_lift_moving {k₀ : ℕ} {As : ℕ → ℝ → H →L[ℝ] H}
    (hAs : ∀ n, k₀ ≤ n → ∀ j, IsBddSmooth j (As n))
    (hAs' : ∀ n, k₀ ≤ n → ∀ t x φ,
      ⟪(R₀ ^ n) (As n t x), i φ⟫ = ⟪(R₀ ^ (n + 1)) x, A t φ⟫)
    {Bs : ℕ → ℝ → H →L[ℝ] H} (hBs : ∀ n, k₀ ≤ n → ∀ j, IsBddSmooth j (Bs n))
    (hB : ∀ n, k₀ ≤ n → ∀ t x, (R₀ ^ n) (Bs n t x) = B t ((R₀ ^ n) x))
    {f v : ℝ →ᵇ H} {fs : ℕ → ℝ → H} (hfs : ∀ n j, IsBddSmooth j (fs n))
    (hf : ∀ n t, (R₀ ^ n) (fs n t) = f t) (hv : IsWeakPath i A B f v) (n : ℕ) :
    ∃ u : ℝ → H, (∀ t, (R₀ ^ n) (u t) = v t) ∧ ∀ j, IsBddSmooth j u := by
  have hinj : ∀ m, Function.Injective (R₀ ^ m : H →L[ℝ] H) := fun m => by
    simpa [FunLike.coe_pow_eq_iterate] using hR₀.iterate m
  have hdown : ∀ m p (u : ℝ → H), (∀ t, (R₀ ^ (m + p)) (u t) = v t) →
      ∀ t, (R₀ ^ m) ((R₀ ^ p) (u t)) = v t := fun m p u hu t => by
    rw [← mul_apply_eq_comp, ← pow_add, hu]
  have main : ∀ j m, ∃ u : ℝ → H, (∀ t, (R₀ ^ m) (u t) = v t) ∧ IsBddSmooth j u := by
    intro j
    induction j with
    | zero =>
      intro m
      have hk : k₀ ≤ m + k₀ := Nat.le_add_left k₀ m
      obtain ⟨Cb, hCb⟩ := (hBs (m + k₀ + 1) (hk.trans (Nat.le_succ _)) 0).exists_bound
      obtain ⟨Cf, hCf⟩ := (hfs (m + k₀ + 1) 0).exists_bound
      obtain ⟨v', hv'⟩ := exists_lift_moving hi hsymm hA₁c hA₁ hAp hAm heig
        (hAs _ hk 0).continuous (hAs' _ hk) (hAs _ (hk.trans (Nat.le_succ _)) 0).continuous
        (hAs' _ (hk.trans (Nat.le_succ _)))
        (B' := BoundedContinuousFunction.ofNormedAddCommGroup (Bs (m + k₀ + 1))
          (hBs _ (hk.trans (Nat.le_succ _)) 0).continuous Cb hCb)
        (fun t x => hB _ (hk.trans (Nat.le_succ _)) t x)
        (f' := BoundedContinuousFunction.ofNormedAddCommGroup (fs (m + k₀ + 1))
          (hfs (m + k₀ + 1) 0).continuous Cf hCf) (hf (m + k₀ + 1)) hv
      exact ⟨fun t => (R₀ ^ (k₀ + 1)) (v' t), hdown m (k₀ + 1) v' hv',
        IsBddSmooth.map (j := 0) ⟨v'.continuous, ‖v'‖, v'.norm_coe_le_norm⟩ (R₀ ^ (k₀ + 1))⟩
    | succ j ih =>
      intro m
      have hk : k₀ ≤ m + k₀ := Nat.le_add_left k₀ m
      obtain ⟨u, hu, huj⟩ := ih (m + k₀)
      obtain ⟨u₁, hu₁, hu₁j⟩ := ih (m + k₀ + 1)
      set g := fun t => fs (m + k₀) t - As (m + k₀) t (u₁ t) - Bs (m + k₀) t (u t)
      have hg : IsBddSmooth j g :=
        ((hfs (m + k₀) j).sub ((hAs _ hk j).clmApply hu₁j)).sub ((hBs _ hk j).clmApply huj)
      have hd : ∀ t, HasDerivAt u (g t) t := hasDerivAt_of_weak hi (hinj (m + k₀))
        hg.continuous fun φ t => by
          simp only [hu]
          refine (hv φ t).congr_deriv ?_
          simp only [g, map_sub, inner_sub_left, hf, hAs' _ hk, hu₁, hB _ hk, hu]
      exact ⟨fun t => (R₀ ^ k₀) (u t), hdown m k₀ u hu,
        IsBddSmooth.map (j := j + 1) ⟨huj.exists_bound, g, hd, hg⟩ (R₀ ^ k₀)⟩
  obtain ⟨u, hu, -⟩ := main 0 n
  refine ⟨u, hu, fun j => ?_⟩
  obtain ⟨u', hu', hj⟩ := main j n
  rwa [show u = u' from funext fun t => hinj n ((hu t).trans (hu' t).symm)]

end FarTopology.InstantonClosed.Cylinder

end
