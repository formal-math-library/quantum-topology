/-
The remainder of Taylor of the gradient of a perturbation in square mean.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivLipschitz
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowEnergy

/-!
# The remainder of Taylor in square mean

The gradient of a perturbation differs from its linearisation at a connection, in square mean, by
a multiple of the supremum of the increment times its square mean: cut the segment into `N`
pieces; the remainders of the pieces vanish uniformly with `N`, and along the segment the
derivative moves by the supremum.

* `FarTopology.InstantonClosed.exists_sqMean_gradient_taylor_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **The remainder of Taylor of the gradient in square mean** is the supremum of the increment
times its square mean. -/
theorem exists_sqMean_gradient_taylor_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A c : Form M) (R : ℝ), IsConnection A → IsConnection c → 0 < R →
      (∀ a x, ‖c a x‖ ≤ R) →
        l2Inner e (P.gradient π (A + c) - P.gradient π A - P.gradientDeriv π A c)
            (P.gradient π (A + c) - P.gradient π A - P.gradientDeriv π A c) ≤
          (K * P.norm π * R) ^ 2 * l2Inner e c c := by
  obtain ⟨K₁, hK₁, hpt⟩ := exists_norm_gradient_taylor_le P
  obtain ⟨K₂, hK₂, hlip⟩ := exists_sqMean_gradientDeriv_sub_le P
  refine ⟨2 * K₂, by positivity, fun π A c R hA hc hR hcR => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ν := Manifold.frameVolume e.toFun
  set n := P.norm π
  have hn : 0 ≤ n := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set T := P.gradient π (A + c) - P.gradient π A - P.gradientDeriv π A c
  have hQ : ∀ b : Form M, l2Inner e b b = ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν := fun b => by
    simp only [l2Inner, real_inner_self_eq_norm_sq, ν]
  have hbound : ∀ N : ℕ, l2Inner e T T ≤
      6 * (∫ _x : M, (1 : ℝ) ∂ν) * (K₁ * n * R ^ 2) ^ 2 * ((N : ℝ) + 1)⁻¹ ^ 2 +
        2 * (K₂ * n * R) ^ 2 * l2Inner e c c := fun N => by
    set s : ℝ := ((N : ℝ) + 1)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hNs : ((N + 1 : ℕ) : ℝ) * s = 1 := by
      rw [hs, Nat.cast_add_one]
      field_simp
    set b : Form M := s • c
    have hb : IsConnection b := hc.smul s
    have hbR : ∀ a x, ‖b a x‖ ≤ s * R := fun a x => by
      simp only [b, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left (hcR a x) hs0.le
    set base : ℕ → Form M := fun k => A + (k : ℝ) • b
    have hbase : ∀ k, IsConnection (base k) := fun k => hA.add (hb.smul _)
    have hstep : ∀ k, base (k + 1) = base k + b := fun k => by
      simp [base, add_smul, add_assoc]
    set E : ℕ → Form M := fun k =>
      P.gradient π (base (k + 1)) - P.gradient π (base k) - P.gradientDeriv π (base k) b
    set Δ : ℕ → Form M := fun k => P.gradientDeriv π (base k) b - P.gradientDeriv π A b
    have hTsum : T = (∑ k ∈ Finset.range (N + 1), E k) + ∑ k ∈ Finset.range (N + 1), Δ k := by
      simp only [E, Δ, Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => P.gradient π (base k)),
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
      have h1 : base (N + 1) = A + c := by
        simp only [base, b, smul_smul, hNs, one_smul]
      have h2 : base 0 = A := by simp [base]
      simp only [T, h1, h2, b, gradientDeriv_smul P π hA hc, smul_smul, hNs, one_smul]
      abel
    have hEc : ∀ k a, Continuous (E k a) := fun k a =>
      ((P.isConnection_gradient π (hbase _) a).1.continuous.sub
        (P.isConnection_gradient π (hbase _) a).1.continuous).sub
          (isConnection_gradientDeriv P π (hbase k) hb a).1.continuous
    have hΔc : ∀ k a, Continuous (Δ k a) := fun k a =>
      (isConnection_gradientDeriv P π (hbase k) hb a).1.continuous.sub
        (isConnection_gradientDeriv P π hA hb a).1.continuous
    have hE : ∀ k a x, ‖E k a x‖ ≤ K₁ * n * (s * R) ^ 2 := fun k a x => by
      simp only [E, hstep, Pi.sub_apply]
      exact hpt π _ _ (s * R) (hbase k) hb (by positivity) hbR a x
    have hΔ : ∀ k ∈ Finset.range (N + 1),
        l2Inner e (Δ k) (Δ k) ≤ (K₂ * n * R) ^ 2 * (s ^ 2 * l2Inner e c c) := fun k hk => by
      have hks : (k : ℝ) * s ≤ 1 := by
        rw [← hNs]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Finset.mem_range.1 hk).le) hs0.le
      have h := hlip π A ((k : ℝ) • b) b R hA (hb.smul _) hb hR fun a x => by
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
        refine (mul_le_mul_of_nonneg_left (hbR a x) (Nat.cast_nonneg k)).trans ?_
        rw [← mul_assoc]
        exact mul_le_of_le_one_left hR.le hks
      refine h.trans_eq ?_
      have e1 : l2Inner e b b = s ^ 2 * l2Inner e c c := by
        simp only [hQ, b, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          ← Finset.mul_sum, integral_const_mul]
      rw [e1]
    rw [hTsum, hQ]
    have hcs : ∀ (F : ℕ → Form M) a x,
        ‖(∑ k ∈ Finset.range (N + 1), F k) a x‖ ^ 2 ≤
          ((N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖F k a x‖ ^ 2 := fun F a x => by
      simp only [Finset.sum_apply]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + 1)) (f := fun k => ‖F k a x‖)
      rwa [Finset.card_range] at h
    have hSi : ∀ k ∈ Finset.range (N + 1), Integrable (fun x => ∑ a, ‖Δ k a x‖ ^ 2) ν :=
      fun k _ => hint (continuous_finsetSum _ fun a _ => (hΔc k a).norm.fun_pow 2)
    refine (integral_mono (g := fun x => 6 * (K₁ * n * R ^ 2) ^ 2 * s ^ 2 +
        2 * ((N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), ∑ a, ‖Δ k a x‖ ^ 2)
      (hint (continuous_finsetSum _ fun a _ =>
      ((continuous_finsetSum (Finset.range (N + 1)) fun k _ => hEc k a).add
        (continuous_finsetSum (Finset.range (N + 1)) fun k _ => hΔc k a)).norm.fun_pow 2
        |>.congr fun x => by simp [Finset.sum_apply]))
      ((hint continuous_const).fun_add ((integrable_finsetSum _ hSi).const_mul _))
        fun x => ?_).trans ?_
    · refine (Finset.sum_le_sum (g := fun a => 2 * (K₁ * n * R ^ 2 * s) ^ 2 +
        2 * ((N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖Δ k a x‖ ^ 2) fun a _ => ?_).trans ?_
      · simp only [Pi.add_apply]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
        rw [mul_add, mul_assoc (2 : ℝ) ((N + 1 : ℕ) : ℝ)]
        refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          zero_le_two) (mul_le_mul_of_nonneg_left (hcs Δ a x) zero_le_two)
        simp only [Finset.sum_apply]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hE k a x).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
        linear_combination K₁ * n * R ^ 2 * s * hNs
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        refine add_le_add (le_of_eq ?_) le_rfl
        simp
        ring
    · rw [integral_add (hint continuous_const) ((integrable_finsetSum _ hSi).const_mul _),
        integral_const_mul (2 * ((N + 1 : ℕ) : ℝ)), integral_finsetSum _ hSi]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [show 6 * (K₁ * n * R ^ 2) ^ 2 * s ^ 2 = 6 * (K₁ * n * R ^ 2) ^ 2 * s ^ 2 * 1 by ring,
          integral_const_mul]
        ring
      · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          (hQ (Δ k)).ge.trans (hΔ k hk)) (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linear_combination 2 * (K₂ * n * R) ^ 2 * l2Inner e c c *
          (((N + 1 : ℕ) : ℝ) * s + 1) * hNs
  have hlim : Tendsto (fun N : ℕ =>
      6 * (∫ _x : M, (1 : ℝ) ∂ν) * (K₁ * n * R ^ 2) ^ 2 * ((N : ℝ) + 1)⁻¹ ^ 2 +
        2 * (K₂ * n * R) ^ 2 * l2Inner e c c) atTop
      (𝓝 (2 * (K₂ * n * R) ^ 2 * l2Inner e c c)) := by
    have h := ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2).const_mul
        (6 * (∫ _x : M, (1 : ℝ) ∂ν) * (K₁ * n * R ^ 2) ^ 2)
    simpa using (h.add_const (2 * (K₂ * n * R) ^ 2 * l2Inner e c c))
  refine (ge_of_tendsto' hlim hbound).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (l2Inner_self_nonneg c)
  nlinarith [sq_nonneg (K₂ * n * R)]

end FarTopology.InstantonClosed

end
