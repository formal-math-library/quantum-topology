import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors

/-!
# Test vectors for the exponentials of the generators of a Weyl family

A functional of the form `w ↦ ⟪f, B w⟫`, for a combination `B` of exponentials of the generators, is
determined by its values on any dense subspace of entire vectors that the Weyl operators preserve,
such as the products of polynomials and Gaussians.

## Main results

* `FurtherTheory.WeylOrbit.inner_eq_of_dense`: if the functional agrees with `w ↦ ⟪g, w⟫` on such a
  subspace, then it does so on all entire vectors.
-/

open MeasureTheory Complex Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherTheory.WeylOrbit

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]

/-- The averages of a function over Gaussians that shrink to the origin converge to its value. -/
theorem tendsto_gaussian [NormedSpace ℂ H] [CompleteSpace H] {h : (ι → ℝ) → H} (hc : Continuous h)
    (hh : ExponentialGrowth h) :
    Tendsto (fun n : ℕ => ∫ v : ι → ℝ,
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • h (((n : ℝ) + 1)⁻¹ • v)) atTop
      (𝓝 ((∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2)) • h 0)) := by
  obtain ⟨-, C, K, hK, hb⟩ := hh
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  rw [← integral_smul_const]
  refine tendsto_integral_of_dominated_convergence (fun v => Real.exp (∑ _i : ι, K ^ 2 / 2) *
    Real.exp (-(1 / 2) * ∑ i, v i ^ 2) * C) (fun n => ?_)
    ((integrable_half_gaussian.const_mul _).mul_const _) (fun n => .of_forall fun v => ?_)
    (.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • h (((n : ℝ) + 1)⁻¹ • v)).aestronglyMeasurable
  · have h1 : ∑ i, |(((n : ℝ) + 1)⁻¹ • v) i| ≤ ∑ i, |v i| := Finset.sum_le_sum fun i _ => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_inv, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have h2 : ‖cexp (-1 * ∑ i, (v i : ℂ) ^ 2)‖ ≤ Real.exp (-∑ i, v i ^ 2) := by
      simpa using norm_gaussian_le (0 : ι → ℂ) 0 (fun i => by simp) v
    rw [norm_smul]
    calc _ ≤ Real.exp (-∑ i, v i ^ 2) * (C * Real.exp (K * ∑ i, |v i|)) :=
          mul_le_mul h2 ((hb _).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hK)) hC)) (norm_nonneg _)
            (Real.exp_pos _).le
      _ = Real.exp (-∑ i, v i ^ 2 + K * ∑ i, |v i|) * C := by
          rw [Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_neg_sum_sq_add_le K v) hC
  · refine Tendsto.const_smul ?_ _
    refine (hc.tendsto 0).comp ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v

variable [InnerProductSpace ℂ H] [CompleteSpace H] {M : ι → ι → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}

/-- The combinations of the exponentials of the generators, as operators on the entire vectors. -/
def exponentialSpan
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v)) :
    Submodule ℂ (Module.End ℂ (entireVectors W)) :=
  Submodule.span ℂ (Set.range fun k : ι → ℝ => complexOperator hW fun e => -I * k e)

/-- Products of combinations of exponentials are combinations of exponentials. -/
theorem mul_mem_exponentialSpan
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    {A B : Module.End ℂ (entireVectors W)} (hA : A ∈ exponentialSpan hW)
    (hB : B ∈ exponentialSpan hW) : A * B ∈ exponentialSpan hW := by
  have h := Submodule.mul_mem_mul hA hB
  rw [exponentialSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  simp only [complexOperator_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + l, congrArg _ (funext fun e => ?_)⟩)
  simp [mul_add]

/-- The combinations of exponentials have formal adjoints. -/
theorem exists_inner_eq
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1)
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) {B : Module.End ℂ (entireVectors W)}
    (hB : B ∈ exponentialSpan hW) : ∃ B' : Module.End ℂ (entireVectors W),
      ∀ x y : entireVectors W, ⟪(B' x : H), y⟫_ℂ = ⟪(x : H), B y⟫_ℂ := by
  induction hB using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    exact ⟨_, inner_complexOperator hW hM h0 hn k⟩
  | zero => exact ⟨0, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨A', hA'⟩ := hA
    obtain ⟨B', hB'⟩ := hB
    exact ⟨A' + B', fun x y => by simp [inner_add_left, inner_add_right, hA', hB']⟩
  | smul c A _ hA =>
    obtain ⟨A', hA'⟩ := hA
    exact ⟨starRingEnd ℂ c • A', fun x y => by simp [inner_smul_left, inner_smul_right, hA']⟩

/-- Combinations of exponentials of the generators have exponential growth on real orbits. -/
theorem exponentialGrowth_exponentialSpan
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) {B : Module.End ℂ (entireVectors W)}
    (hB : B ∈ exponentialSpan hW) (x : entireVectors W) :
    Continuous (fun v : ι → ℝ => (B (complexOperator hW (fun i => v i) x) : H)) ∧
      ExponentialGrowth fun v : ι → ℝ => (B (complexOperator hW (fun i => v i) x) : H) := by
  suffices h : Continuous (fun v : ι → ℝ => (B (complexOperator hW (fun i => v i) x) : H)) ∧
      ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ v : ι → ℝ,
        ‖(B (complexOperator hW (fun i => v i) x) : H)‖ ≤ C * Real.exp (K * ∑ i, |v i|) by
    obtain ⟨hc, C, K, -, h⟩ := h
    exact ⟨hc, hc.aestronglyMeasurable, C, K, h⟩
  induction hB using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    have e1 : ∀ v : ι → ℝ, (complexOperator hW (fun e => -I * k e)
        (complexOperator hW (fun i => v i) x) : H) =
        cexp (-complexForm M (fun e => -I * k e) (fun i => v i) * I) •
          extendedOrbit W x ((fun e => -I * k e) + fun i => (v i : ℂ)) := fun v =>
      congrArg (fun A : Module.End ℂ (entireVectors W) => (A x : H)) (complexOperator_mul hW _ _)
    simp only [e1]
    refine ⟨?_, ‖extendedOrbit W x fun e => -I * k e‖, ∑ e, ∑ f, |k e * (M e f - M f e)|,
      norm_nonneg _, by positivity, fun v => ?_⟩
    · refine Continuous.smul ?_
        ((isEntireOrbit_extendedOrbit W x).contDiff.continuous.comp (by fun_prop))
      simp only [complexForm]
      fun_prop
    · have e2 : complexForm M (fun e => -I * k e) (fun i => v i) * I =
          ((∑ e, ∑ f, k e * v f * M e f : ℝ) : ℂ) := by
        rw [complexForm, Finset.sum_mul]
        push_cast
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        linear_combination (-(k e * v f * M e f) : ℂ) * I_mul_I
      have e3 : complexForm M (fun i => v i) (fun e => -I * k e) * I =
          ((∑ e, ∑ f, k e * v f * M f e : ℝ) : ℂ) := by
        rw [complexForm, Finset.sum_comm, Finset.sum_mul]
        push_cast
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        linear_combination (-(k e * v f * M f e) : ℂ) * I_mul_I
      have e4 := hn v (extendedOrbit W x fun e => -I * k e)
      rw [apply_extendedOrbit hW, norm_smul, neg_mul (complexForm _ _ _), e3, ← ofReal_neg,
        ← ofReal_exp, norm_real, Real.norm_eq_abs, Real.abs_exp] at e4
      rw [norm_smul, neg_mul (complexForm _ _ _), e2, ← ofReal_neg, ← ofReal_exp, norm_real,
        Real.norm_eq_abs, Real.abs_exp, add_comm (fun e => -I * (k e : ℂ)), ← e4, mul_right_comm,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [← sub_le_iff_le_add', sub_neg_eq_add, neg_add_eq_sub, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun f _ => ?_
      calc _ = -(k e * (M e f - M f e)) * v f := by ring
        _ ≤ |k e * (M e f - M f e)| * |v f| := by
          rw [← abs_neg (k e * _), ← abs_mul]
          exact le_abs_self _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ f))
          (abs_nonneg _)
  | zero => exact ⟨by simpa using continuous_const, 0, 0, le_rfl, le_rfl, by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨hc, C, K, hC, hK, h⟩ := hA
    obtain ⟨hc', C', K', hC', hK', h'⟩ := hB
    refine ⟨hc.add hc', C + C', K + K', by positivity, by positivity, fun v =>
      (norm_add_le _ _).trans ?_⟩
    have hv : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [add_mul]
    refine add_le_add ((h v).trans ?_) ((h' v).trans ?_) <;>
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ‹_› <;>
    nlinarith
  | smul c A _ hA =>
    obtain ⟨hc, C, K, hC, hK, h⟩ := hA
    refine ⟨hc.const_smul c, ‖c‖ * C, K, by positivity, hK, fun v => ?_⟩
    rw [LinearMap.smul_apply, Submodule.coe_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg c)

/-- **The test vectors do not matter.**  If the functional `w ↦ ⟪f, B w⟫` of a combination `B` of
exponentials of the generators agrees with `w ↦ ⟪g, w⟫` on a dense subspace of entire vectors that
the Weyl operators preserve, then it does so on all entire vectors. -/
theorem inner_eq_of_dense
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hM : ∀ u : ι → ℝ, ∑ e, ∑ f, u e * u f * M e f = 0) (h0 : W 0 = 1)
    (hn : ∀ v x, ‖W v x‖ = ‖x‖) (hc : ∀ x, Continuous fun v => W v x)
    {B : Module.End ℂ (entireVectors W)} (hB : B ∈ exponentialSpan hW) {K : Submodule ℂ H}
    (hK : K ≤ entireVectors W) (hd : Dense (K : Set H)) (hWK : ∀ v, ∀ x ∈ K, W v x ∈ K) {f g : H}
    (h : ∀ x (hx : x ∈ K), ⟪g, x⟫_ℂ = ⟪f, B ⟨x, hK hx⟩⟫_ℂ) (x : entireVectors W) :
    ⟪g, x⟫_ℂ = ⟪f, B x⟫_ℂ := by
  obtain ⟨B', hB'⟩ := exists_inner_eq hW hM h0 hn hB
  have hD := dense_entireVectors hW hM h0 hn hc
  have hγ := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι) (b := 1) (by norm_num) 0
  have hκ := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := ι) (b := 1) (by norm_num) 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hγ hκ
  have hκ0 : ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) ≠ 0 := by
    rw [hκ]
    simp [Real.pi_ne_zero]
  have hi : ∀ (r : ℝ) x, Integrable fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (r • v) x := fun r x =>
    (hγ.norm.mul_const ‖x‖).mono' ((by fun_prop : Continuous fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2)).smul ((hc x).comp (by fun_prop))).aestronglyMeasurable
      (.of_forall fun v => by rw [norm_smul, hn])
  let G (r : ℝ) : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x => ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) • W (r • v) x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (hi r x) (hi r y)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm _ c]
        exact integral_smul c _ }
    (∫ v : ι → ℝ, ‖cexp (-1 * ∑ i, (v i : ℂ) ^ 2)‖) fun x => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hγ.norm.mul_const _)
        (.of_forall fun v => by rw [norm_smul, hn])
  have hG : ∀ (n : ℕ) x, G ((n : ℝ) + 1)⁻¹ x ∈ entireVectors W := fun n x =>
    gaussian_mem_entireVectors hW hM hn hc (Nat.cast_add_one_ne_zero n) x
  have hP : ∀ (v : ι → ℝ) (x : entireVectors W),
      (complexOperator hW (fun i => v i) x : H) = W v x := fun v x =>
    (isEntireOrbit_extendedOrbit W x).apply_real v
  have hgr := exponentialGrowth_exponentialSpan hW hn hB
  have hi' : ∀ (r : ℝ) (x : entireVectors W), Integrable fun v : ι → ℝ =>
      cexp (-1 * ∑ i, (v i : ℂ) ^ 2) •
        (B (complexOperator hW (fun i => (r • v) i) x) : H) := fun r x => by
    obtain ⟨h1, -, C, L, hL, h2⟩ := hgr x
    have h3 : ExponentialGrowth fun v : ι → ℝ =>
        (B (complexOperator hW (fun i => (r • v) i) x) : H) :=
      ⟨(h1.comp (continuous_const_smul r)).aestronglyMeasurable, C, L * |r|, by positivity,
        fun v => (h2 (r • v)).trans_eq (by simp [abs_mul, ← Finset.mul_sum, mul_assoc])⟩
    simpa using h3.integrable 0
  have h1 : ∀ (n : ℕ) (x : entireVectors W), (B ⟨G ((n : ℝ) + 1)⁻¹ x, hG n x⟩ : H) =
      ∫ v : ι → ℝ, cexp (-1 * ∑ i, (v i : ℂ) ^ 2) •
        (B (complexOperator hW (fun i => ((((n : ℝ) + 1)⁻¹ • v) i : ℝ)) x) : H) := fun n x => by
    refine hD.eq_of_inner_right ℂ fun y hy => ?_
    rw [← hB' ⟨y, hy⟩]
    refine ((innerSL ℂ (B' ⟨y, hy⟩ : H)).integral_comp_comm (hi _ (x : H))).symm.trans
      (Eq.trans ?_ ((innerSL ℂ y).integral_comp_comm (hi' _ x)))
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [map_smul, innerSL_apply_apply, ← hP]
    rw [hB' ⟨y, hy⟩]
  have h2 : ∀ n : ℕ, Continuous fun x => (B ⟨G ((n : ℝ) + 1)⁻¹ x, hG n x⟩ : H) := fun n =>
    ((entireVectors W).subtype ∘ₗ B ∘ₗ (G ((n : ℝ) + 1)⁻¹ : H →ₗ[ℂ] H).codRestrict
      (entireVectors W) (hG n)).continuous_of_seq_closed_graph fun u x y hu hy =>
        hD.eq_of_inner_right ℂ fun z hz => by
          refine tendsto_nhds_unique (tendsto_const_nhds.inner hy) ?_
          have h3 := (((G ((n : ℝ) + 1)⁻¹).continuous.tendsto x).comp hu)
          have h4 := (tendsto_const_nhds (x := (B' ⟨z, hz⟩ : H))).inner (𝕜 := ℂ) h3
          refine (h4.congr fun m => ?_).trans_eq ?_
          · exact hB' ⟨z, hz⟩ ⟨_, hG n (u m)⟩
          · exact congrArg 𝓝 (hB' ⟨z, hz⟩ ⟨_, hG n x⟩)
  have h3 : ∀ (n : ℕ) (x : H), ⟪g, G ((n : ℝ) + 1)⁻¹ x⟫_ℂ =
      ⟪f, B ⟨G ((n : ℝ) + 1)⁻¹ x, hG n x⟩⟫_ℂ := fun n => by
    refine congrFun (Continuous.ext_on hd (by fun_prop) (continuous_const.inner (h2 n))
      fun x hx => ?_)
    refine Eq.trans ?_ (congrArg (⟪f, ·⟫_ℂ) (h1 n ⟨x, hK hx⟩)).symm
    refine ((innerSL ℂ g).integral_comp_comm (hi _ x)).symm.trans
      (Eq.trans ?_ ((innerSL ℂ f).integral_comp_comm (hi' _ ⟨x, hK hx⟩)))
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [map_smul, innerSL_apply_apply]
    rw [h _ (hWK _ x hx)]
    congr 4
    exact Subtype.ext (hP _ ⟨x, hK hx⟩).symm
  have h4 := tendsto_gaussian (hc x) ⟨(hc x).aestronglyMeasurable, ‖(x : H)‖, 0, le_rfl,
    fun v => by simp [hn]⟩
  have h5 := tendsto_gaussian (hgr x).1 (hgr x).2
  have h6 : complexOperator hW (fun i => ((0 : ι → ℝ) i : ℂ)) x = x :=
    Subtype.ext ((hP 0 x).trans (by rw [h0]; rfl))
  have h7 := tendsto_nhds_unique ((tendsto_const_nhds (x := g)).inner (𝕜 := ℂ) h4)
    (((tendsto_const_nhds (x := f)).inner (𝕜 := ℂ) h5).congr fun n =>
      (congrArg (⟪f, ·⟫_ℂ) (h1 n x)).symm.trans (h3 n x).symm)
  rw [h0, h6, inner_smul_right, inner_smul_right] at h7
  exact mul_left_cancel₀ hκ0 h7

end FurtherTheory.WeylOrbit
