/-
Integrals with a linear phase, damped by Gaussians that widen.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals with a linear phase

Let `f (z, τ, k) = F (z, τ) exp (2πi τ·k)`, with `F` continuous and its modulus at most that of an
integrable function of `z` times an exponential of `τ`.  The integral of `f` need not converge, but
its integrals against Gaussians that widen to `1` tend to the integral of `F (z, 0)`, whatever the
Gaussians are: the integral over `k` is a Gaussian of `τ` that shrinks to a delta function.

## Main results

* `StatementNotions.integral_phase_gaussian`
* `StatementNotions.tendsto_integral_linearPhase`
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Real

namespace StatementNotions

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- Coordinates in which an injective linear map of coordinate spaces is isometric. -/
theorem exists_isometric_matrix [DecidableEq κ] (A : (κ → ℝ) →ₗ[ℝ] J → ℝ)
    (hA : ∀ k, A k = 0 → k = 0) :
    ∃ M : Matrix κ κ ℝ, M.det ≠ 0 ∧ ∀ k k', A (M *ᵥ k) ⬝ᵥ A (M *ᵥ k') = k ⬝ᵥ k' := by
  obtain ⟨A', hAA'⟩ : ∃ A' : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J, ∀ k j, A' k j = A k j :=
    ⟨(WithLp.linearEquiv 2 ℝ (J → ℝ)).symm ∘ₗ A, fun _ _ => rfl⟩
  have hA' : Function.Injective A' := (injective_iff_map_eq_zero A').2 fun k hk =>
    hA k (funext fun j => by rw [← hAA', hk]; rfl)
  let e : (κ → ℝ) ≃ₗ[ℝ] LinearMap.range A' := LinearEquiv.ofInjective A' hA'
  have hr : Module.finrank ℝ (LinearMap.range A') = Fintype.card κ := by
    rw [← e.finrank_eq, Module.finrank_pi]
  let b : OrthonormalBasis κ ℝ (LinearMap.range A') :=
    (stdOrthonormalBasis ℝ _).reindex (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hr]))
  let M : Matrix κ κ ℝ := .of fun i j => e.symm (b j) i
  have hM : ∀ k, A' (M *ᵥ k) = ∑ i, k i • (b i : EuclideanSpace ℝ J) := fun k => by
    have h1 : M *ᵥ k = ∑ i, k i • e.symm (b i) := by
      funext i
      simp [M, Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg (k i • ·) (congrArg Subtype.val (e.apply_symm_apply (b i)))
  have hi : ∀ k k', A (M *ᵥ k) ⬝ᵥ A (M *ᵥ k') = k ⬝ᵥ k' := fun k k' => by
    have h1 : A (M *ᵥ k) ⬝ᵥ A (M *ᵥ k') = inner ℝ (A' (M *ᵥ k)) (A' (M *ᵥ k')) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hAA', hAA', RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ∀ k, A' (M *ᵥ k) = ((∑ i, k i • b i : LinearMap.range A') : EuclideanSpace ℝ J) :=
      fun k => by rw [hM]; simp
    rw [h1, h2, h2, ← Submodule.coe_inner, b.orthonormal.inner_sum]
    simp [dotProduct]
  refine ⟨M, fun h0 => ?_, hi⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have := hi v v
  rw [hv0, map_zero, zero_dotProduct] at this
  exact hv (dotProduct_self_eq_zero.1 this.symm)

/-- **The inner integral**: a phase against a Gaussian with a complex centre. -/
theorem integral_phase_gaussian [DecidableEq κ] (U : (κ → ℝ) →ₗ[ℝ] J → ℝ)
    (hU : ∀ k k', U k ⬝ᵥ U k' = k ⬝ᵥ k') (τ : κ → ℝ) (c : J → ℂ) :
    ∫ k : κ → ℝ, Complex.exp (2 * π * Complex.I * (τ ⬝ᵥ k : ℝ)) *
        Complex.exp (-π * ∑ j, ((U k j : ℂ) + c j) ^ 2) =
      Complex.exp (-π * ∑ j, c j ^ 2 +
        π * ∑ i, (Complex.I * τ i - ∑ j, (U (Pi.single i 1) j : ℂ) * c j) ^ 2) := by
  set a : κ → ℂ := fun i => ∑ j, (U (Pi.single i 1) j : ℂ) * c j with ha
  have hUk : ∀ k j, U k j = ∑ i, k i * U (Pi.single i 1) j := fun k j => by
    conv_lhs => rw [← Finset.univ_sum_single k]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (k i) : κ → ℝ) = k i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ k : κ → ℝ, Complex.exp (2 * π * Complex.I * (τ ⬝ᵥ k : ℝ)) *
        Complex.exp (-π * ∑ j, ((U k j : ℂ) + c j) ^ 2) =
      Complex.exp (-π * ∑ j, c j ^ 2) * Complex.exp (-π * ∑ i, (k i : ℂ) ^ 2 +
        ∑ i, (2 * π * (Complex.I * τ i - a i)) * k i) := fun k => by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h2 : ∑ j, (U k j : ℂ) ^ 2 = ∑ i, (k i : ℂ) ^ 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (hU k k)
      simpa [dotProduct, pow_two] using this
    have h3 : ∑ j, (U k j : ℂ) * c j = ∑ i, a i * k i := by
      simp only [ha, Finset.sum_mul, hUk k, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∑ j, ((U k j : ℂ) + c j) ^ 2 =
        ∑ i, (k i : ℂ) ^ 2 + 2 * ∑ i, a i * k i + ∑ j, c j ^ 2 := by
      rw [← h2, ← h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h5 : ∑ i, (2 * π * (Complex.I * τ i - a i)) * (k i : ℂ) =
        2 * π * Complex.I * ∑ i, (τ i : ℂ) * k i - 2 * π * ∑ i, a i * k i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, h5]
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    ring
  simp only [h1]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using Real.pi_pos),
    div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero), Complex.one_cpow, one_mul,
    ← Complex.exp_add]
  congr 2
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- The change of the two dual variables by a matrix and its inverse transpose. -/
theorem measurePreserving_mulVec_prod [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : M.det ≠ 0)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] :
    MeasurePreserving (fun p : (α × (κ → ℝ)) × (κ → ℝ) => ((p.1.1, M⁻¹ᵀ *ᵥ p.1.2), M *ᵥ p.2))
      ((μ.prod volume).prod volume) ((μ.prod volume).prod volume) := by
  have hd : (M⁻¹ᵀ).det = M.det⁻¹ := by rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  have hN : (M⁻¹ᵀ).det ≠ 0 := hd ▸ inv_ne_zero hM
  have hm : ∀ A : Matrix κ κ ℝ, Measurable fun v : κ → ℝ => A *ᵥ v := fun A =>
    (A.mulVecLin.continuous_of_finiteDimensional).measurable
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have h2 := Real.map_matrix_volume_pi_eq_smul_volume_pi hN
  refine ⟨((measurable_fst.comp measurable_fst).prodMk
    ((hm _).comp (measurable_snd.comp measurable_fst))).prodMk ((hm _).comp measurable_snd), ?_⟩
  have h3 := Measure.map_prod_map μ (volume : Measure (κ → ℝ)) measurable_id (hm M⁻¹ᵀ)
  have h4 := Measure.map_prod_map (μ.prod volume) (volume : Measure (κ → ℝ))
    (measurable_id.prodMap (hm M⁻¹ᵀ)) (hm M)
  refine h4.symm.trans ?_
  rw [← h3, Measure.map_id]
  change (μ.prod (Measure.map (toLin' M⁻¹ᵀ) volume)).prod (Measure.map (toLin' M) volume) = _
  rw [h1, h2, Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_left, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, hd, inv_inv, inv_mul_cancel₀ hM, abs_one,
    ENNReal.ofReal_one, one_smul]

/-- The modulus of the inner integral. -/
theorem norm_exp_gaussian_le [DecidableEq κ] (U : (κ → ℝ) →ₗ[ℝ] J → ℝ)
    (hU : ∀ k k', U k ⬝ᵥ U k' = k ⬝ᵥ k') (τ : κ → ℝ) (β δ : J → ℝ) :
    ‖Complex.exp (-π * ∑ j, ((β j : ℂ) + Complex.I * δ j) ^ 2 + π * ∑ i, (Complex.I * τ i -
      ∑ j, (U (Pi.single i 1) j : ℂ) * ((β j : ℂ) + Complex.I * δ j)) ^ 2)‖ ≤
      Real.exp (2 * π * (δ ⬝ᵥ δ) - π / 2 * (τ ⬝ᵥ τ)) := by
  set V : (J → ℝ) → κ → ℝ := fun v i => U (Pi.single i 1) ⬝ᵥ v with hV
  have hUV : ∀ k v, U k ⬝ᵥ v = k ⬝ᵥ V v := fun k v => by
    conv_lhs => rw [← Finset.univ_sum_single k]
    rw [map_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (k i) : κ → ℝ) = k i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_dotProduct, smul_eq_mul]
  have hb : ∀ v : J → ℝ, V v ⬝ᵥ V v ≤ v ⬝ᵥ v := fun v => by
    have h1 : 0 ≤ (v - U (V v)) ⬝ᵥ (v - U (V v)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hU, dotProduct_comm v (U (V v)), hUV] at h1
    linarith
  have h1 : (∑ j, ((β j : ℂ) + Complex.I * δ j) ^ 2).re = β ⬝ᵥ β - δ ⬝ᵥ δ := by
    rw [Complex.re_sum, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [pow_two]
  have h2 : ∀ i, ∑ j, (U (Pi.single i 1) j : ℂ) * ((β j : ℂ) + Complex.I * δ j) =
      (V β i : ℂ) + Complex.I * V δ i := fun i => by
    simp only [hV, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ i, (Complex.I * τ i - ((V β i : ℂ) + Complex.I * V δ i)) ^ 2).re =
      V β ⬝ᵥ V β - (τ - V δ) ⬝ᵥ (τ - V δ) := by
    rw [Complex.re_sum, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [pow_two]
  simp only [h2]
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.add_re, neg_mul, Complex.neg_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h3]
  have h4 : τ ⬝ᵥ τ ≤ 2 * ((τ - V δ) ⬝ᵥ (τ - V δ)) + 2 * (V δ ⬝ᵥ V δ) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (τ i - 2 * V δ i)]
  nlinarith [hb β, hb δ, Real.pi_pos, mul_le_mul_of_nonneg_left (hb β) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (hb δ) Real.pi_pos.le, mul_le_mul_of_nonneg_left h4 Real.pi_pos.le]

/-- The maximum norm is at most the Euclidean one. -/
theorem sq_norm_le_dotProduct (τ : κ → ℝ) : ‖τ‖ ^ 2 ≤ τ ⬝ᵥ τ := by
  have h0 : 0 ≤ τ ⬝ᵥ τ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) h0).1
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_)
  rw [pow_two]
  exact Finset.single_le_sum (f := fun i => τ i * τ i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- A Gaussian is integrable. -/
theorem integrable_exp_neg_dotProduct {a : ℝ} (ha : 0 < a) :
    Integrable fun τ : κ → ℝ => Real.exp (-a * (τ ⬝ᵥ τ)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sum_add (b := a) (by simpa using ha)
    (0 : κ → ℂ)).norm
  refine h.congr (Eventually.of_forall fun τ => ?_)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.norm_exp]
  congr 1
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_sum, dotProduct, neg_mul]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by simp [pow_two]

/-- The standard Gaussian has integral one. -/
theorem integral_exp_neg_pi_dotProduct :
    ∫ τ : κ → ℝ, Complex.exp (-π * ((τ ⬝ᵥ τ : ℝ) : ℂ)) = 1 := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (b := π)
    (by simpa using Real.pi_pos) (0 : κ → ℂ)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Complex.exp_zero, mul_one,
    div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero), Complex.one_cpow] at h
  rw [← h]
  simp [dotProduct, pow_two]

/-- **Integrals with a linear phase**, damped by Gaussians that widen, tend to the integral over
the zero set of the phase, whatever the Gaussians are. -/
theorem tendsto_integral_linearPhase {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    [DecidableEq κ] {F : (ι → ℝ) × (κ → ℝ) → ℂ} (hF : Continuous F) {B : (ι → ℝ) → ℝ}
    (hB : Integrable B) {c : ℝ} (hFB : ∀ z τ, ‖F (z, τ)‖ ≤ B z * Real.exp (c * ‖τ‖))
    {P : α → (((ι → ℝ) × (κ → ℝ)) × (κ → ℝ)) →ₗ[ℝ] J → ℝ}
    (hP : ∀ p, Tendsto (fun n => P n p) l (𝓝 0)) (hPk : ∀ᶠ n in l, ∀ k, P n (0, k) = 0 → k = 0)
    {d : α → J → ℝ} (hd : Tendsto d l (𝓝 0))
    (hint : ∀ᶠ n in l, Integrable fun p : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ) =>
      F p.1 * (Complex.exp (2 * π * Complex.I * (p.1.2 ⬝ᵥ p.2 : ℝ)) *
        Complex.exp (-π * ∑ j, ((P n p j : ℂ) + Complex.I * d n j) ^ 2))) :
    Tendsto (fun n => ∫ p : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ),
      F p.1 * (Complex.exp (2 * π * Complex.I * (p.1.2 ⬝ᵥ p.2 : ℝ)) *
        Complex.exp (-π * ∑ j, ((P n p j : ℂ) + Complex.I * d n j) ^ 2))) l
      (𝓝 (∫ z, F (z, 0))) := by
  have hex : ∀ n, ∃ M : Matrix κ κ ℝ, (∀ k, P n (0, k) = 0 → k = 0) →
      M.det ≠ 0 ∧ ∀ k k', P n (0, M *ᵥ k) ⬝ᵥ P n (0, M *ᵥ k') = k ⬝ᵥ k' := fun n => by
    by_cases h : ∀ k, P n (0, k) = 0 → k = 0
    · obtain ⟨M, h1, h2⟩ := exists_isometric_matrix (P n ∘ₗ LinearMap.inr ℝ _ _) h
      exact ⟨M, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose M hM using hex
  set N : α → Matrix κ κ ℝ := fun n => (M n)⁻¹ᵀ with hN
  set U : α → (κ → ℝ) →ₗ[ℝ] J → ℝ := fun n => P n ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ (M n).mulVecLin with hU
  have hUi : ∀ᶠ n in l, ∀ k k', U n k ⬝ᵥ U n k' = k ⬝ᵥ k' := hPk.mono fun n h => (hM n h).2
  set β : α → (ι → ℝ) × (κ → ℝ) → J → ℝ := fun n x => P n ((x.1, N n *ᵥ x.2), 0) with hβ
  set E : α → (ι → ℝ) × (κ → ℝ) → ℂ := fun n x =>
    Complex.exp (-π * ∑ j, ((β n x j : ℂ) + Complex.I * d n j) ^ 2 + π * ∑ i, (Complex.I * x.2 i -
      ∑ j, (U n (Pi.single i 1) j : ℂ) * ((β n x j : ℂ) + Complex.I * d n j)) ^ 2) with hE
  -- the integral over the dual variable
  have hval : ∀ᶠ n in l, ∫ x, F (x.1, N n *ᵥ x.2) * E n x =
      ∫ p : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ),
        F p.1 * (Complex.exp (2 * π * Complex.I * (p.1.2 ⬝ᵥ p.2 : ℝ)) *
          Complex.exp (-π * ∑ j, ((P n p j : ℂ) + Complex.I * d n j) ^ 2)) := by
    filter_upwards [hPk, hint] with n hn hi
    set g : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ) → ℂ := fun p =>
        F p.1 * (Complex.exp (2 * π * Complex.I * (p.1.2 ⬝ᵥ p.2 : ℝ)) *
          Complex.exp (-π * ∑ j, ((P n p j : ℂ) + Complex.I * d n j) ^ 2)) with hg
    have hT : MeasurePreserving (fun p : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ) =>
        ((p.1.1, (M n)⁻¹ᵀ *ᵥ p.1.2), M n *ᵥ p.2)) volume volume :=
      measurePreserving_mulVec_prod (hM n hn).1 (volume : Measure (ι → ℝ))
    have hi' := (hT.integrable_comp hi.aestronglyMeasurable).2 hi
    have h0 : ∫ p, g p = ∫ p : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ),
        g ((p.1.1, (M n)⁻¹ᵀ *ᵥ p.1.2), M n *ᵥ p.2) := by
      conv_lhs => rw [← hT.map_eq]
      exact integral_map hT.aemeasurable (hT.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [h0]
    refine Eq.trans ?_ (integral_prod _ hi').symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨z, τ⟩ := x
    have h1 := integral_phase_gaussian (U n) (hM n hn).2 τ
      fun j => (β n (z, τ) j : ℂ) + Complex.I * d n j
    simp only [hE]
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have h2 : τ ⬝ᵥ k = ((M n)⁻¹ᵀ *ᵥ τ) ⬝ᵥ (M n *ᵥ k) := by
      rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM n hn).1), one_mulVec]
    have h3 : ∀ j, (U n k j : ℂ) + ((β n (z, τ) j : ℂ) + Complex.I * d n j) =
        (P n ((z, (M n)⁻¹ᵀ *ᵥ τ), M n *ᵥ k) j : ℂ) + Complex.I * d n j := fun j => by
      rw [← add_assoc, ← Complex.ofReal_add, ← Pi.add_apply]
      congr 3
      simp only [hU, hβ, LinearMap.comp_apply, LinearMap.inr_apply, mulVecLin_apply, ← map_add,
        Prod.mk_add_mk, zero_add, add_zero, hN]
    simp only [h3, h2, hg, hN]
    rfl
  -- the entries of the matrices tend to zero
  have hN0 : ∀ i j, Tendsto (fun n => N n i j) l (𝓝 0) := fun i j => by
    have h1 : Tendsto (fun n => P n (0, Pi.single i 1) ⬝ᵥ P n (0, Pi.single i 1)) l (𝓝 0) := by
      have h2 : ∀ j, Tendsto (fun n => P n (0, Pi.single i 1) j) l (𝓝 0) := fun j => by
        simpa using (tendsto_pi_nhds.1 (hP (0, Pi.single i 1))) j
      simpa [dotProduct] using tendsto_finsetSum Finset.univ fun j _ => (h2 j).mul (h2 j)
    have h2 : Tendsto (fun n => N n i j * N n i j) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => mul_self_nonneg _) ?_ h1
      filter_upwards [hPk] with n hn
      have h3 := (hM n hn).2 ((M n)⁻¹ *ᵥ Pi.single i 1) ((M n)⁻¹ *ᵥ Pi.single i 1)
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hM n hn).1), one_mulVec] at h3
      rw [h3]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
        ((M n)⁻¹ *ᵥ Pi.single i 1) j * ((M n)⁻¹ *ᵥ Pi.single i 1) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ j))
      simp [hN]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_mul_self_eq_abs] using h3
  have hNτ : ∀ τ : κ → ℝ, Tendsto (fun n => N n *ᵥ τ) l (𝓝 0) := fun τ =>
    tendsto_pi_nhds.2 fun i => by
      simpa [mulVec, dotProduct] using tendsto_finsetSum Finset.univ fun j _ =>
        (hN0 i j).mul_const (τ j)
  have hlim : Tendsto (fun n => ∫ x, F (x.1, N n *ᵥ x.2) * E n x) l
      (𝓝 (∫ x : (ι → ℝ) × (κ → ℝ), F (x.1, 0) * Complex.exp (-π * ((x.2 ⬝ᵥ x.2 : ℝ) : ℂ)))) := by
    have hgi : Integrable fun x : (ι → ℝ) × (κ → ℝ) =>
        B x.1 * (Real.exp (c ^ 2 / π + 2 * π) * Real.exp (-(π / 4) * (x.2 ⬝ᵥ x.2))) :=
      hB.mul_prod ((integrable_exp_neg_dotProduct (by positivity)).const_mul _)
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n => ?_)
      ?_ hgi (Eventually.of_forall fun x => ?_)
    · have h1 : Continuous fun x : (ι → ℝ) × (κ → ℝ) => N n *ᵥ x.2 :=
        (mulVecLin (N n)).continuous_of_finiteDimensional.comp continuous_snd
      have h2 : ∀ j, Continuous fun x : (ι → ℝ) × (κ → ℝ) => β n x j := fun j =>
        (continuous_apply j).comp ((P n).continuous_of_finiteDimensional.comp
          ((continuous_fst.prodMk h1).prodMk continuous_const))
      refine ((hF.comp (continuous_fst.prodMk h1)).mul ?_).aestronglyMeasurable
      simp only [hE]
      fun_prop
    · have h1 : ∀ᶠ n in l, ∀ i, ∑ j, |N n i j| < 1 := eventually_all.2 fun i => by
        have := tendsto_finsetSum Finset.univ fun j _ => (hN0 i j).abs
        simp only [abs_zero, Finset.sum_const_zero] at this
        exact this.eventually_lt_const one_pos
      have h2 : ∀ᶠ n in l, d n ⬝ᵥ d n < 1 := by
        have : Tendsto (fun n => d n ⬝ᵥ d n) l (𝓝 0) := by
          simpa [dotProduct] using tendsto_finsetSum Finset.univ fun j _ =>
            (tendsto_pi_nhds.1 hd j).mul (tendsto_pi_nhds.1 hd j)
        exact this.eventually_lt_const one_pos
      filter_upwards [h1, h2, hUi] with n h1 h2 h3
      refine Eventually.of_forall fun x => ?_
      obtain ⟨z, τ⟩ := x
      have h4 : ‖N n *ᵥ τ‖ ≤ ‖τ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        calc ‖(N n *ᵥ τ) i‖ ≤ ∑ j, |N n i j| * ‖τ‖ := (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left (norm_le_pi_norm τ j) (abs_nonneg _))
          _ ≤ 1 * ‖τ‖ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (h1 i).le (norm_nonneg _)
          _ = ‖τ‖ := one_mul _
      have h5 := sq_norm_le_dotProduct τ
      have h6 := norm_exp_gaussian_le (U n) h3 τ (β n (z, τ)) (d n)
      have h7 := hFB z (N n *ᵥ τ)
      have hB0 : 0 ≤ B z := by
        have := (norm_nonneg _).trans h7
        exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
      rw [norm_mul]
      calc _ ≤ B z * Real.exp (c * ‖N n *ᵥ τ‖) *
            Real.exp (2 * π * (d n ⬝ᵥ d n) - π / 2 * (τ ⬝ᵥ τ)) :=
            mul_le_mul h7 h6 (norm_nonneg _) (mul_nonneg hB0 (Real.exp_pos _).le)
        _ ≤ _ := by
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB0
            have h8 : c * ‖N n *ᵥ τ‖ ≤ c ^ 2 / π + π / 4 * ‖τ‖ ^ 2 := by
              have h9 : c * ‖N n *ᵥ τ‖ ≤ |c| * ‖τ‖ :=
                mul_le_mul (le_abs_self c) h4 (norm_nonneg _) (abs_nonneg _)
              have h10 : c ^ 2 / π + π / 4 * ‖τ‖ ^ 2 - |c| * ‖τ‖ =
                  (2 * |c| - π * ‖τ‖) ^ 2 / (4 * π) := by
                field_simp
                rw [← sq_abs c]
                ring
              have h11 : 0 ≤ (2 * |c| - π * ‖τ‖) ^ 2 / (4 * π) := by positivity
              linarith
            nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h5 Real.pi_pos.le,
              mul_le_mul_of_nonneg_left h2.le Real.pi_pos.le]
    · obtain ⟨z, τ⟩ := x
      have h1 : Tendsto (fun n => F (z, N n *ᵥ τ)) l (𝓝 (F (z, 0))) :=
        (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hNτ τ))
      have h2 : ∀ j, Tendsto (fun n => (β n (z, τ) j : ℂ) + Complex.I * d n j) l (𝓝 0) :=
        fun j => by
        have h3 : ∀ n, β n (z, τ) j = P n ((z, 0), 0) j +
            ∑ i, (N n *ᵥ τ) i * P n ((0, Pi.single i 1), 0) j := fun n => by
          have h4 : (((z, N n *ᵥ τ), 0) : ((ι → ℝ) × (κ → ℝ)) × (κ → ℝ)) = ((z, 0), 0) +
              ∑ i, (N n *ᵥ τ) i • ((0, Pi.single i 1), 0) := by
            refine Prod.ext (Prod.ext ?_ ?_) ?_
            · simp [Prod.fst_sum]
            · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
                Prod.smul_snd, zero_add]
              exact (pi_eq_sum_univ' _).trans (Finset.sum_congr rfl fun i _ => by
                congr 1)
            · simp [Prod.snd_sum]
          simp only [hβ]
          rw [h4, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        have h4 : Tendsto (fun n => β n (z, τ) j) l (𝓝 0) := by
          simp only [h3]
          simpa using (tendsto_pi_nhds.1 (hP ((z, 0), 0)) j).add (tendsto_finsetSum Finset.univ
            fun i _ => (tendsto_pi_nhds.1 (hNτ τ) i).mul
              (tendsto_pi_nhds.1 (hP ((0, Pi.single i 1), 0)) j))
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp h4).add (tendsto_const_nhds.mul
          ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_pi_nhds.1 hd j)))
      have h3 : ∀ i j, Tendsto (fun n => (U n (Pi.single i 1) j : ℂ) *
          ((β n (z, τ) j : ℂ) + Complex.I * d n j)) l (𝓝 0) := fun i j => by
        refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 (h2 j))
        filter_upwards [hUi] with n hn
        rw [norm_mul, Complex.norm_real]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        have h4 := hn (Pi.single i 1) (Pi.single i 1)
        rw [single_dotProduct, Pi.single_eq_same, one_mul] at h4
        refine (sq_le_one_iff_abs_le_one _).1 (le_of_le_of_eq ?_ h4)
        rw [pow_two]
        exact Finset.single_le_sum (f := fun j => U n (Pi.single i 1) j * U n (Pi.single i 1) j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
      refine h1.mul ?_
      have h4 : Complex.exp (-π * ((τ ⬝ᵥ τ : ℝ) : ℂ)) = Complex.exp (-π * ∑ j : J, (0 : ℂ) ^ 2 +
          π * ∑ i, (Complex.I * τ i - ∑ j : J, (0 : ℂ)) ^ 2) := by
        have h5 : ∑ i, (Complex.I * τ i - ∑ j : J, (0 : ℂ)) ^ 2 = -((τ ⬝ᵥ τ : ℝ) : ℂ) := by
          rw [dotProduct, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_const_zero, sub_zero, mul_pow, Complex.I_sq, Complex.ofReal_mul]
            ring
        rw [h5]
        simp
      simp only [hE]
      rw [h4]
      exact (Complex.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (h2 j).pow 2)).add (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun i _ => (tendsto_const_nhds.sub
          (tendsto_finsetSum _ fun j _ => h3 i j)).pow 2)))
  refine (hlim.congr' hval).trans_eq ?_
  rw [Measure.volume_eq_prod, integral_prod_mul (fun z => F (z, 0))
    (fun τ : κ → ℝ => Complex.exp (-π * ((τ ⬝ᵥ τ : ℝ) : ℂ))), integral_exp_neg_pi_dotProduct,
    mul_one]

end StatementNotions

end
