import Canon.Lemmas.RefinedNotions.VertexOrders.StateSum
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Uniqueness

/-!
# Gluing with the kernels of coherent states

Up to a factor that is the same for all triangulations with as many faces, the state integrals with
coherent states tend to the partition function when the Gaussian weight widens.

## Main results

* `RefinedNotions.VertexOrders.tendsto_stateSum`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Finset QuantumTeichmuller OrderedTriangulation
open QuantisationTheory.FiveTwo (IsParameter)
open scoped Real SchwartzMap

namespace RefinedNotions.VertexOrders

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α : X.Shape} {β : Y.Shape}
  {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)

/-- The phase that the kernels add to a translation of the variables of the gluing, at given
differences across the seams. -/
def kernelPhase (w : h.Seam → ℝ) : (Y.Face → ℝ) →L[ℝ] ℝ :=
  -∑ d, (π * w d) • ContinuousLinearMap.proj (Y.face (e d.1.1) d.1.2)

theorem kernelPhase_apply (w : h.Seam → ℝ) (y : Y.Face → ℝ) :
    kernelPhase h w y = -∑ d, π * w d * y (Y.face (e d.1.1) d.1.2) := by
  simp [kernelPhase]

/-- The integrand across the seams with the phases of the kernels. -/
def kernelIntegrand (b : ℂ) (φ : (Y.BoundaryFace → ℝ) → ℂ) (w : h.Seam → ℝ) (y : Y.Face → ℝ) : ℂ :=
  h.seamIntegrand b φ w y *
    exp ((kernelPhase h w (y - h.seamShift w) - π / 2 * ∑ d, w d ^ 2 : ℝ) * I)

theorem norm_kernelIntegrand (φ : (Y.BoundaryFace → ℝ) → ℂ) (w : h.Seam → ℝ) (y : Y.Face → ℝ) :
    ‖kernelIntegrand h b φ w y‖ = ‖h.seamIntegrand b φ w y‖ := by
  rw [kernelIntegrand, norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem kernelIntegrand_add (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (φ : (Y.BoundaryFace → ℝ) → ℂ)
    (w : h.Seam → ℝ) (y : Y.Face → ℝ) {n : Y.Face → ℝ} (hn : n ∈ Y.silentSpace) :
    kernelIntegrand h b φ w (y + n) = kernelIntegrand h b φ w y *
      exp ((Y.phaseForm n y + (h.seamPhase w + kernelPhase h w) n : ℝ) * I) := by
  rw [kernelIntegrand, kernelIntegrand, h.seamIntegrand_add hQ hb φ w y hn, add_sub_right_comm,
    map_add, mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  congr 2
  simp only [add_apply]
  push_cast
  ring

theorem continuous_kernelPhase :
    Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => kernelPhase h p.1 p.2 := by
  simp only [kernelPhase_apply]
  fun_prop

theorem tendsto_kernelPhase : Tendsto (kernelPhase h) (𝓝 0) (𝓝 0) := by
  refine (continuous_clm_apply.2 fun y => ?_ : Continuous (kernelPhase h)).tendsto' 0 0 ?_
  · simp only [kernelPhase_apply]
    fun_prop
  · ext y
    simp [kernelPhase_apply]

theorem continuous_kernelIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) :
    Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => kernelIntegrand h b φ p.1 p.2 := by
  have h1 : Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => p.2 - h.seamShift p.1 :=
    continuous_snd.sub (h.seamShift.continuous_of_finiteDimensional.comp continuous_fst)
  have h2 := (continuous_kernelPhase h).comp (continuous_fst.prodMk h1)
  have h3 : Continuous fun p : (h.Seam → ℝ) × (Y.Face → ℝ) => π / 2 * ∑ d, p.1 d ^ 2 := by fun_prop
  exact (h.continuous_seamIntegrand hQ hb φ).mul (continuous_exp.comp
    ((continuous_ofReal.comp (h2.sub h3)).mul continuous_const))

theorem continuous_kernelIntegrand_right (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (w : h.Seam → ℝ) : Continuous (kernelIntegrand h b φ w) := by
  have h1 := continuous_kernelIntegrand h hQ hb φ
  fun_prop

/-- The damped integral over the variables of the gluing at given differences across the seams. -/
def kernelIntegral (b : ℂ) (φ : (Y.BoundaryFace → ℝ) → ℂ) (p : ℝ) (w : h.Seam → ℝ) : ℂ :=
  ∫ y, kernelIntegrand h b φ w y *
    (Real.exp (-∑ i, h.seamDamping (p, 0) i (h.seamChart (y, w)) ^ 2) : ℝ) ∂Y.constraintMeasure

/-- The damped integrals grow at most exponentially in the differences across the seams. -/
theorem exists_norm_kernelIntegral_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hY : Y.IsNondegenerate)
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) : ∃ K a : ℝ, 0 ≤ a ∧ ∀ (p : ℝ) (w : h.Seam → ℝ), 0 < p →
      ‖kernelIntegral h b φ p w‖ ≤ K * Real.exp (a * ‖w‖) := by
  obtain ⟨K, a, -, ha0, hK⟩ := h.exists_norm_seamIntegrand_le hQ hb φ Y.decayExponent
  obtain ⟨B, hB⟩ := hY.exists_norm_integral_le
  refine ⟨B * K, a, ha0, fun p w hp => ?_⟩
  have h1 := (hB _ _ (fun i => h.seamDamping (p, 0) i (h.seamChart (0, w)))
    (h.seamPhase w + kernelPhase h w) (kernelIntegrand h b φ w) _
    (fun n _ hn => h.eq_zero_of_seamDamping_diagonal (p := (p, 0)) hp hn)
    (continuous_kernelIntegrand_right h hQ hb φ w)
    (fun v n hn => kernelIntegrand_add h hQ hb φ w v hn)
    fun v => (norm_kernelIntegrand h φ w v).trans_le (hK w v)).2
  simp only [← h.seamDamping_seamChart] at h1
  rw [mul_assoc]
  exact h1

/-- At given rescaled differences across the seams the damped integrals tend to the partition
function of the gluing. -/
theorem tendsto_kernelIntegral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hY : Y.IsNondegenerate)
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) {p : ℕ → ℝ} (hp : ∀ n, 0 < p n) (hp0 : Tendsto p atTop (𝓝 0))
    {w : ℕ → h.Seam → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => kernelIntegral h b φ (p n) (w n)) atTop (𝓝 (β.partitionFunction b φ)) := by
  obtain ⟨K, a, hK0, ha0, hK⟩ := h.exists_norm_seamIntegrand_le hQ hb φ Y.decayExponent
  have hp1 : Tendsto (fun n => (p n, (0 : ℝ))) atTop (𝓝 0) :=
    hp0.prodMk_nhds tendsto_const_nhds
  have h1 := β.tendsto_integral_damped_sum hQ hb hY φ (J := ℕ) (l := atTop)
    (c := fun n i => h.seamDamping (p n, 0) i ∘ₗ h.diagonal.toLinearMap)
    (w := fun n i => h.seamDamping (p n, 0) i (h.seamChart (0, w n)))
    (η := fun n => h.seamPhase (w n) + kernelPhase h (w n))
    (F := fun n => kernelIntegrand h b φ (w n)) (K := K * Real.exp a)
    (Eventually.of_forall fun n m _ hm =>
      h.eq_zero_of_seamDamping_diagonal (p := (p n, 0)) (hp n) hm)
    (fun i v => ?_) (tendsto_pi_nhds.2 fun i => ?_)
    (by simpa using (h.tendsto_seamPhase.comp hw).add ((tendsto_kernelPhase h).comp hw))
    (Eventually.of_forall fun n => continuous_kernelIntegrand_right h hQ hb φ (w n))
    (Eventually.of_forall fun n v m hm => kernelIntegrand_add h hQ hb φ (w n) v hm) ?_ fun v => ?_
  · simp only [← h.seamDamping_seamChart] at h1
    exact h1
  · have h2 : Tendsto (fun q : ℕ × (Y.Face → ℝ) => ((p q.1, (0 : ℝ)), h.diagonal q.2))
        (atTop ×ˢ 𝓝 v) (𝓝 (0, h.diagonal v)) := (hp1.comp tendsto_fst).prodMk_nhds
          ((h.diagonal.continuous.tendsto v).comp tendsto_snd)
    have h3 := (h.tendsto_seamDamping i (h.diagonal v)).comp h2
    exact h3
  · have h3 := (h.tendsto_seamDamping i 0).comp (hp1.prodMk_nhds (h.tendsto_seamChart.comp hw))
    exact h3
  · filter_upwards [(by simpa using hw.norm : Tendsto (fun n => ‖w n‖) atTop (𝓝 0)).eventually
      (eventually_lt_nhds one_pos)] with n hn v
    refine (norm_kernelIntegrand h φ (w n) v).trans_le ((hK (w n) v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_of_le_one_right ha0 hn.le)) hK0) (by positivity)))
  · have h2 := ((continuous_kernelIntegrand h hQ hb φ).tendsto (0, v)).comp
      ((hw.comp tendsto_fst).prodMk_nhds (tendsto_snd (f := atTop) (g := 𝓝 v)))
    simpa [kernelIntegrand, h.seamIntegrand_zero, kernelPhase_apply] using! h2

/-- The rate at which the kernels decay in the difference of their variables. -/
def kernelRate (κ : ℝ) : ℝ :=
  3 * π ^ 2 / (2 * κ) + 3 * π ^ 2 / (2 * (κ + 2 * π * √3))

/-- The rate at which the kernels decay along the diagonal. -/
def dampingRate (κ : ℝ) : ℝ :=
  π * √3 * κ / (2 * (κ + 2 * π * √3))

/-- The integral of a kernel across the diagonal. -/
def kernelMass (κ : ℝ) : ℝ :=
  π / κ * √(π / (κ + 2 * π * √3)) / √(kernelRate κ / π)

theorem integrand_mul_stateKernel (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed)
    {φ : (Y.BoundaryFace → ℝ) → ℂ} (hφ : ∀ x, φ x = 1) {κ : ℝ} (hκ : 0 < κ) (y : Y.Face → ℝ)
    (w : h.Seam → ℝ) :
    α.integrand b (h.seamChart (y, w)) * ∏ d : h.Seam, stateKernel κ
      (h.seamChart (y, w) (X.face d.1.1 d.1.2))
        (h.seamChart (y, w) (X.face (h.mate d.1).1 (h.mate d.1).2)) =
      (∏ d : h.Seam, ((π / κ * √(π / (κ + 2 * π * √3)) *
        Real.exp (-kernelRate κ * w d ^ 2) : ℝ) : ℂ)) * (kernelIntegrand h b φ w y *
          (Real.exp (-∑ i, h.seamDamping (√(dampingRate κ), 0) i
            (h.seamChart (y, w)) ^ 2) : ℝ)) := by
  have hB : 0 ≤ dampingRate κ := by unfold dampingRate; positivity
  have h1 : ∀ d : h.Seam, h.seamChart (y, w) (X.face d.1.1 d.1.2) =
      (y - h.seamShift w) (Y.face (e d.1.1) d.1.2) + w d :=
    fun d => h.boundaryValues_seamSource _ w d
  have h2 : ∀ d : h.Seam, h.seamChart (y, w) (X.face (h.mate d.1).1 (h.mate d.1).2) =
      (y - h.seamShift w) (Y.face (e d.1.1) d.1.2) :=
    fun d => h.boundaryValues_seamTarget _ w d
  rw [h.sum_sq_seamDamping, Real.sq_sqrt hB, sum_face h hX hY, zero_pow two_ne_zero, zero_mul,
    add_zero, kernelIntegrand, Shape.IsGluing.seamIntegrand, hφ, mul_one, kernelPhase_apply]
  simp only [h1, h2, stateKernel_eq hκ]
  set u : h.Seam → ℝ := fun d => (y - h.seamShift w) (Y.face (e d.1.1) d.1.2)
  have h3 : exp ((-∑ d, π * w d * u d - π / 2 * ∑ d, w d ^ 2 : ℝ) * I) =
      ∏ d, exp (-(π / 2 * (((u d + w d : ℝ) : ℂ) ^ 2 - (u d : ℂ) ^ 2)) * I) := by
    rw [← exp_sum, ← sum_mul, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ofReal_sum]
    congr 2
    refine sum_congr rfl fun d _ => ?_
    push_cast
    ring
  have h4 : ((Real.exp (-(dampingRate κ * ∑ d, ((u d + w d) ^ 2 + u d ^ 2))) : ℝ) : ℂ) =
      ∏ d, ((Real.exp (-dampingRate κ * ((u d + w d) ^ 2 + u d ^ 2)) : ℝ) : ℂ) := by
    rw [← neg_mul, mul_sum, Real.exp_sum, ofReal_prod]
  rw [h3, h4, show ∀ p q r s : ℂ, p * (q * r * s) = q * (p * (r * s)) from fun _ _ _ _ => by ring,
    ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun d _ => ?_
  simp only [u]
  rw [add_sub_cancel_left, kernelRate, dampingRate]
  push_cast
  ring

theorem kernelRate_pos {κ : ℝ} (hκ : 0 < κ) : 0 < kernelRate κ := by
  unfold kernelRate
  positivity

/-- The state integral with coherent states as one over the rescaled differences across the
seams. -/
theorem stateSum_eq_mul (hb : IsParameter b) (hX : ∀ s, X.partner s = s) (hY : Y.IsClosed)
    (hs : Function.Surjective Y.faceForms) {φ : (Y.BoundaryFace → ℝ) → ℂ} (hφ : ∀ x, φ x = 1)
    {κ : ℝ} (hκ : 0 < κ) : stateSum β b κ = (kernelMass κ ^ Fintype.card h.Seam : ℝ) *
      ∫ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
        kernelIntegral h b φ √(dampingRate κ) ((√(kernelRate κ / π))⁻¹ • v) := by
  obtain ⟨h1, h2⟩ := stateSum_eq_integral hb h hX hY hκ
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hs
  have : SFinite Y.constraintMeasure := (hμ.eq_constraintMeasure hs).symm ▸ hμ.sfinite
  have hC : Measurable h.seamChart := h.seamChart.continuous_of_finiteDimensional.measurable
  rw [h.constraintMeasure_eq (exists_constraintMeasure_eq_map hX).1 hs] at h1 h2
  rw [h2, integral_map hC.aemeasurable h1.aestronglyMeasurable]
  refine (integral_prod_symm _ ((integrable_map_measure h1.aestronglyMeasurable hC.aemeasurable).1
    h1)).trans ?_
  simp only [Function.comp_apply, integrand_mul_stateKernel h hX hY hφ hκ, integral_const_mul]
  have hA := kernelRate_pos hκ
  set m := √(kernelRate κ / π) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  set C := π / κ * √(π / (κ + 2 * π * √3)) with hC'
  have e1 := Measure.integral_comp_inv_smul (volume : Measure (h.Seam → ℝ)) (fun w =>
    (∏ d : h.Seam, ((C * Real.exp (-kernelRate κ * w d ^ 2) : ℝ) : ℂ)) *
      kernelIntegral h b φ √(dampingRate κ) w) m
  rw [Module.finrank_pi, abs_of_nonneg (pow_nonneg hm0.le _)] at e1
  have e2 : ∀ t : ℝ, -kernelRate κ * (m⁻¹ * t) ^ 2 = -π * t ^ 2 := fun t => by
    rw [mul_pow, inv_pow, hm, Real.sq_sqrt (by positivity)]
    field_simp
  simp only [Pi.smul_apply, smul_eq_mul, e2, ofReal_mul, ofReal_prod, prod_mul_distrib, prod_const,
    card_univ, mul_assoc, integral_const_mul] at e1 ⊢
  rw [real_smul, ofReal_pow] at e1
  have h3 : (m : ℂ) ^ Fintype.card h.Seam ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hm0.ne')
  rw [kernelMass, ← hm, ← hC', ofReal_pow, ofReal_div, div_pow, div_mul_eq_mul_div, eq_div_iff h3,
    mul_comm]
  exact e1.symm

theorem inv_sqrt_kernelRate_le {κ : ℝ} (hκ : 0 < κ) : (√(kernelRate κ / π))⁻¹ ≤ √κ := by
  rw [← Real.sqrt_inv, inv_div]
  refine Real.sqrt_le_sqrt ((div_le_iff₀ (kernelRate_pos hκ)).2 ?_)
  have h1 : κ * kernelRate κ = 3 * π ^ 2 / 2 + κ * (3 * π ^ 2 / (2 * (κ + 2 * π * √3))) := by
    unfold kernelRate
    field_simp
  have h2 : 0 ≤ κ * (3 * π ^ 2 / (2 * (κ + 2 * π * √3))) := by positivity
  nlinarith [Real.pi_gt_three]

theorem measurable_kernelIntegral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hY : Function.Surjective Y.faceForms) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (p : ℝ) :
    StronglyMeasurable (kernelIntegral h b φ p) := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hY
  have : SFinite Y.constraintMeasure := (hμ.eq_constraintMeasure hY).symm ▸ hμ.sfinite
  have h1 := continuous_kernelIntegrand h hQ hb φ
  have h2 : Continuous fun q : (h.Seam → ℝ) × (Y.Face → ℝ) => h.seamChart (q.2, q.1) :=
    h.seamChart.continuous_of_finiteDimensional.comp (continuous_snd.prodMk continuous_fst)
  have h3 : ∀ i, Continuous (h.seamDamping (p, 0) i) := fun i =>
    (h.seamDamping (p, 0) i).continuous_of_finiteDimensional
  have h4 : Continuous fun q : (h.Seam → ℝ) × (Y.Face → ℝ) => kernelIntegrand h b φ q.1 q.2 *
      (Real.exp (-∑ i, h.seamDamping (p, 0) i (h.seamChart (q.2, q.1)) ^ 2) : ℝ) := by fun_prop
  exact h4.stronglyMeasurable.integral_prod_right'

include h in
/-- The limit for a triangulation that is glued from separate tetrahedra. -/
theorem tendsto_stateSum_of_isGluing (hb : IsParameter b) (hX : ∀ s, X.partner s = s)
    (hc : Y.IsClosed) (hY : Y.IsNondegenerate) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (hφ : ∀ x, φ x = 1) :
    Tendsto (fun n : ℕ => stateSum β b (1 / (n + 1)) /
      (kernelMass (1 / (n + 1)) ^ Fintype.card Y.Face : ℝ)) atTop
        (𝓝 (β.partitionFunction b φ)) := by
  rw [← Fintype.card_congr (seamFace h hX hc)]
  have hQ : 0 < 2 * QuantisationTheory.FiveTwo.halfWidth b := mul_pos two_pos hb.halfWidth_pos
  have hκ : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have h1 : ∀ n : ℕ, stateSum β b (1 / (n + 1)) /
      (kernelMass (1 / (n + 1)) ^ Fintype.card h.Seam : ℝ) =
        ∫ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
          kernelIntegral h b φ √(dampingRate (1 / (n + 1)))
            ((√(kernelRate (1 / (n + 1)) / π))⁻¹ • v) := fun n => by
    have h2 : 0 < kernelMass (1 / (n + 1)) := by
      have := kernelRate_pos (hκ n)
      unfold kernelMass
      positivity
    rw [stateSum_eq_mul h hb hX hc hY.1 hφ (hκ n), mul_div_cancel_left₀]
    exact ofReal_ne_zero.2 (pow_ne_zero _ h2.ne')
  simp only [h1]
  have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr' : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hr.sqrt
  have hm0 : ∀ n : ℕ, 0 ≤ (√(kernelRate (1 / ((n : ℝ) + 1)) / π))⁻¹ := fun n => by positivity
  have hm := squeeze_zero hm0 (fun n => inv_sqrt_kernelRate_le (hκ n)) hr'
  have hB0 : ∀ n : ℕ, 0 < √(dampingRate (1 / ((n : ℝ) + 1))) := fun n => by
    have := hκ n
    unfold dampingRate
    positivity
  have hB : Tendsto (fun n : ℕ => √(dampingRate (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h2 : Tendsto dampingRate (𝓝 0) (𝓝 0) := by
      have h3 : ContinuousAt dampingRate 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        positivity
      simpa [dampingRate] using h3.tendsto
    simpa using (h2.comp hr).sqrt
  obtain ⟨K, a, ha0, hK⟩ := exists_norm_kernelIntegral_le h hQ hb.add_inv_eq hY φ
  obtain ⟨K', hK'⟩ := exists_exp_prod_gaussian_le (ι := h.Seam) a
  have h4 : ∫ v : h.Seam → ℝ, ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) *
      β.partitionFunction b φ = β.partitionFunction b φ := by
    simp only [ofReal_prod]
    rw [integral_mul_const, integral_fintype_prod_volume_eq_prod
      (fun (_ : h.Seam) (t : ℝ) => ((Real.exp (-π * t ^ 2) : ℝ) : ℂ)),
      integral_complex_ofReal, integral_gaussian π, div_self Real.pi_ne_zero, Real.sqrt_one,
      ofReal_one, prod_const_one, one_mul]
  rw [← h4]
  refine tendsto_integral_of_dominated_convergence
    (fun v => K * (K' * Real.exp (-1 * ‖v‖))) (fun n => ?_)
    (((AndersenKashaev.integrable_exp_neg_mul_norm volume one_pos).const_mul K').const_mul K)
    (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
  · have h5 : Continuous fun v : h.Seam → ℝ => ((∏ d, Real.exp (-π * v d ^ 2) : ℝ) : ℂ) := by
      fun_prop
    exact h5.aestronglyMeasurable.mul ((measurable_kernelIntegral h hQ hb.add_inv_eq hY.1 φ
      _).comp_measurable (measurable_const_smul _)).aestronglyMeasurable
  · have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 1 0 one_pos)
    have h5 : ‖(√(kernelRate (1 / ((n : ℝ) + 1)) / π))⁻¹ • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hm0 n)]
      refine mul_le_of_le_one_left (norm_nonneg _) ((inv_sqrt_kernelRate_le (hκ n)).trans ?_)
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h6 : 0 ≤ ∏ d, Real.exp (-π * v d ^ 2) := prod_nonneg fun d _ => (Real.exp_pos _).le
    rw [norm_mul, norm_real, Real.norm_of_nonneg h6]
    calc _ ≤ (∏ d, Real.exp (-π * v d ^ 2)) * (K * Real.exp (a * ‖v‖)) := by
          refine mul_le_mul_of_nonneg_left ((hK _ _ (hB0 n)).trans ?_) h6
          gcongr
      _ = K * (Real.exp (a * ‖v‖) * ∏ d, Real.exp (-π * v d ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK' v) hK0
  · refine Tendsto.const_mul _ (tendsto_kernelIntegral h hQ hb.add_inv_eq hY φ hB0 hB ?_)
    simpa using hm.smul_const v

/-- **The state integrals with coherent states tend to the partition function**, up to a factor
that only depends on the number of faces. -/
theorem tendsto_stateSum (hb : IsParameter b) (hc : Y.IsClosed) (hY : Y.IsNondegenerate)
    (β : Y.Shape) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (hφ : ∀ x, φ x = 1) :
    Tendsto (fun n : ℕ => stateSum β b (1 / (n + 1)) /
      (kernelMass (1 / (n + 1)) ^ Fintype.card Y.Face : ℝ)) atTop
        (𝓝 (β.partitionFunction b φ)) := by
  have h : (ungluedShape β Y.Tet id).IsGluing β (Equiv.refl Y.Tet) :=
    ⟨fun t => ⟨rfl, rfl⟩, fun s hs => absurd rfl hs⟩
  exact tendsto_stateSum_of_isGluing h hb (fun _ => rfl) hc hY φ hφ

end RefinedNotions.VertexOrders

end
