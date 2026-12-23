/-
The Gaussian integral of the square of the product of the positive roots.
-/
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.RealForm
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.WeylDenominatorEval
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Gaussian integral of the square of the product of the roots

For a Cartan datum of finite type with Weyl group `W`, the integral of `∏ (β, z) ^ 2` over the
positive roots against `exp (-(z, z) / 2)` is `|W| ∏ (β, ρ)` times the Gaussian integral.  The
alternant of `ρ` at `z` is `∏ 2 sinh ((β, z) / 2)`, and completing the square turns the integral of
its square at `s z` into its value at `s ^ 2 ρ`; the limit `s → 0` gives the identity.

## Main results

* `LowDimensionalTopology.Witten.integral_sq_prod_realForm_mul_gaussian`
-/

open QuantumGroup Matrix MeasureTheory Filter Finset
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Witten

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- A weight in the real coordinates on the simple roots. -/
def weightVector (μ : I → ℤ) : I → ℝ :=
  (C.cartan.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun i => (μ i : ℝ)

/-- A weight as a vector is additive. -/
theorem weightVector_add (μ ν : I → ℤ) :
    weightVector C (μ + ν) = weightVector C μ + weightVector C ν := by
  rw [weightVector, weightVector, weightVector, ← mulVec_add]
  congr 1
  funext i
  simp

variable {C}

/-- The real Cartan matrix of a datum of finite type is invertible. -/
theorem isUnit_det_cartan_map (hC : C.IsFiniteType) :
    IsUnit (C.cartan.map (Int.cast : ℤ → ℝ)).det := by
  rw [show (C.cartan.map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix C.cartan from rfl,
    ← RingHom.map_det, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.2 (C.index_pos hC).ne'

/-- The values of a weight vector on the coroots are the coordinates of the weight. -/
theorem mulVec_weightVector (hC : C.IsFiniteType) (μ : I → ℤ) :
    C.cartan.map (Int.cast : ℤ → ℝ) *ᵥ weightVector C μ = fun i => (μ i : ℝ) := by
  rw [weightVector, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_cartan_map hC), one_mulVec]

/-- The pairing with a weight vector. -/
theorem realForm_weightVector (hC : C.IsFiniteType) (β : I → ℝ) (μ : I → ℤ) :
    C.realForm β (weightVector C μ) = ∑ i, β i * (C.d i : ℝ) * (μ i : ℝ) := by
  rw [CartanDatum.realForm_eq_sum_coroot]
  exact sum_congr rfl fun i _ => congrArg _ (congrFun (mulVec_weightVector hC μ) i)

/-- The vector of the weight of an element of the root lattice is the element. -/
theorem weightVector_toWeight (hC : C.IsFiniteType) (β : I → ℤ) :
    weightVector C (C.toWeight β) = fun i => (β i : ℝ) := by
  have h : (fun i => (C.toWeight β i : ℝ)) =
      C.cartan.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (β i : ℝ) := by
    funext i
    rw [CartanDatum.toWeight_apply]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [weightVector, h, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_cartan_map hC), one_mulVec]

/-- The Weyl group preserves the pairing of the weight vectors. -/
theorem realForm_weightVector_apply_apply (hC : C.IsFiniteType) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (μ ν : I → ℤ) :
    C.realForm (weightVector C (w μ)) (weightVector C (w ν)) =
      C.realForm (weightVector C μ) (weightVector C ν) := by
  have key : ∀ a b : I → ℤ, (C.index : ℝ) * C.realForm (weightVector C a) (weightVector C b) =
      (C.scaledWeightForm b a : ℝ) := by
    intro a b
    have ha : (C.index : ℝ) • weightVector C a =
        C.cartan.adjugate.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (a i : ℝ) := by
      have hdet : (C.cartan.map (Int.cast : ℤ → ℝ)).det = (C.index : ℝ) :=
        ((Int.castRingHom ℝ).map_det C.cartan).symm
      rw [weightVector, ← smul_mulVec, Matrix.inv_def, smul_smul, hdet, Ring.inverse_eq_inv',
        mul_inv_cancel₀ (Int.cast_ne_zero.2 (C.index_pos hC).ne'), one_smul]
      congr 1
      exact ((Int.castRingHom ℝ).map_adjugate C.cartan).symm
    rw [realForm_weightVector hC, mul_sum, CartanDatum.scaledWeightForm_eq_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    have hai := congrFun ha i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hai
    calc (C.index : ℝ) * (weightVector C a i * (C.d i : ℝ) * (b i : ℝ))
        = ((C.index : ℝ) * weightVector C a i) * ((C.d i : ℝ) * (b i : ℝ)) := by ring
      _ = _ := by
        rw [hai, sum_mul]
        exact sum_congr rfl fun j _ => by ring
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (C.index_pos hC).ne' : (C.index : ℝ) ≠ 0) ?_
  rw [key, key, C.scaledWeightForm_apply_apply hw]

/-- The denominator identity at an additive function of the weights. -/
theorem sum_sign_mul_cexp_eq_prod (hC : C.IsFiniteType) [Fintype C.weylGroup]
    (e : (I → ℤ) →+ ℂ) :
    ∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℂ) *
        Complex.exp (e ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)) =
      ∏ β ∈ hC.finite_positiveRoots.toFinset,
        (Complex.exp (e (C.toWeight β) / 2) - Complex.exp (-(e (C.toWeight β) / 2))) := by
  let F : Multiplicative (I → ℤ) →* ℂ :=
    { toFun := fun μ => Complex.exp (e (Multiplicative.toAdd μ))
      map_one' := by simp
      map_mul' := fun μ ν => by simp [Complex.exp_add] }
  let Φ := AddMonoidAlgebra.lift ℤ ℂ (I → ℤ) F
  have hΦ : ∀ (μ : I → ℤ) (n : ℤ),
      Φ (AddMonoidAlgebra.single μ n) = (n : ℂ) * Complex.exp (e μ) := by
    intro μ n
    rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    rfl
  have key := congrArg Φ hC.weylAlternant_rho_eq_prod
  rw [CartanDatum.weylAlternant_eq_sum, map_sum, map_mul, map_prod, hΦ, Int.cast_one, one_mul]
    at key
  have hsum : e C.rho = ∑ β ∈ hC.finite_positiveRoots.toFinset, e (C.toWeight β) / 2 := by
    have h2 : C.toWeight C.twoRho = C.rho + C.rho := by
      rw [hC.toWeight_twoRho]
      funext i
      simp [two_mul]
    have h3 : (⇑C.twoRho : I → ℤ) = ∑ β ∈ hC.finite_positiveRoots.toFinset, β := by
      funext i
      rw [C.twoRho_apply_of_finite hC.finite_positiveRoots i, Finset.sum_apply]
    have h4 : e (AddMonoidHom.mk' C.toWeight C.toWeight_add ⇑C.twoRho) = e C.rho + e C.rho := by
      rw [AddMonoidHom.mk'_apply, h2, map_add]
    rw [h3, map_sum, map_sum] at h4
    simp only [AddMonoidHom.mk'_apply] at h4
    rw [← sum_div, h4]
    ring
  rw [hsum, Complex.exp_sum, ← prod_mul_distrib] at key
  refine (sum_congr rfl fun w _ => (hΦ _ _).symm).trans (key.trans (prod_congr rfl fun β _ => ?_))
  rw [map_sub, map_one, hΦ, map_neg, Int.cast_one, one_mul, mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  ring

/-- The alternant of `ρ` at a vector is the product over the positive roots. -/
theorem sum_sign_mul_exp_eq_prod (hC : C.IsFiniteType) [Fintype C.weylGroup] (z : I → ℝ) :
    ∑ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℝ) *
        Real.exp (C.realForm (weightVector C ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)) z) =
      ∏ β ∈ hC.finite_positiveRoots.toFinset,
        (Real.exp (C.realForm (fun i => (β i : ℝ)) z / 2) -
          Real.exp (-(C.realForm (fun i => (β i : ℝ)) z / 2))) := by
  let e : (I → ℤ) →+ ℂ := AddMonoidHom.mk'
    (fun μ => (C.realForm (weightVector C μ) z : ℂ)) fun μ ν => by
      rw [weightVector_add, CartanDatum.realForm_add_left, Complex.ofReal_add]
  have h := sum_sign_mul_cexp_eq_prod hC e
  simp only [e, AddMonoidHom.mk'_apply, weightVector_toWeight hC] at h
  exact_mod_cast h

omit [DecidableEq I] in
/-- The form is bounded below by a multiple of the square of the norm. -/
theorem exists_mul_sq_norm_le_realForm (hC : C.IsFiniteType) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : I → ℝ, ε * ‖z‖ ^ 2 ≤ C.realForm z z := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun z => by simp [Subsingleton.elim z 0, CartanDatum.realForm]⟩
  have hc : Continuous fun z : I → ℝ => C.realForm z z := by
    unfold CartanDatum.realForm
    fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : I → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hc.continuousOn
  refine ⟨C.realForm z₀ z₀, hC.realForm_pos C (fun h => by simp [h] at hz₀), fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [CartanDatum.realForm]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h : C.realForm z₀ z₀ ≤ C.realForm (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) :=
    isMinOn_iff.1 hmin (‖z‖⁻¹ • z) (by simp [norm_smul, hn])
  rw [C.realForm_smul_left, C.realForm_smul_right] at h
  calc C.realForm z₀ z₀ * ‖z‖ ^ 2 ≤ ‖z‖⁻¹ * (‖z‖⁻¹ * C.realForm z z) * ‖z‖ ^ 2 := by gcongr
    _ = C.realForm z z := by field_simp

omit [DecidableEq I] in
/-- A Gaussian in the norm, with any linear term, is integrable. -/
theorem integrable_exp_mul_norm_sub_sq {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Integrable fun z : I → ℝ => Real.exp (c * ‖z‖ - ε * ‖z‖ ^ 2) := by
  set δ := ε / (2 * ((Fintype.card I : ℝ) + 1)) with hδ
  have hint : Integrable fun z : I → ℝ =>
      Real.exp (c ^ 2 / (2 * ε)) * ∏ i, Real.exp (-δ * z i ^ 2) :=
    (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp,
    ← mul_sum, neg_mul]
  have h1 : ∑ i, z i ^ 2 ≤ (Fintype.card I : ℝ) * ‖z‖ ^ 2 := by
    refine (sum_le_card_nsmul univ _ (‖z‖ ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2
    · simp
  have h2 : δ * ∑ i, z i ^ 2 ≤ ε / 2 * ‖z‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [hδ, ← mul_assoc]
    gcongr
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h3 : c * ‖z‖ - ε / 2 * ‖z‖ ^ 2 ≤ c ^ 2 / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c - ε * ‖z‖)]
  linarith

/-- A hyperbolic sine is at most `|t| e^|t|`. -/
theorem abs_exp_sub_exp_neg_le (t : ℝ) :
    |Real.exp t - Real.exp (-t)| ≤ 2 * |t| * Real.exp |t| := by
  wlog ht : 0 ≤ t generalizing t
  · have := this (-t) (by linarith)
    rwa [neg_neg, abs_neg, abs_sub_comm] at this
  rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
  have h1 : Real.exp (2 * t) * (-(2 * t) + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2 * t))) (Real.exp_pos (2 * t)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have h2 : Real.exp t = Real.exp (-t) * Real.exp (2 * t) := by rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  nlinarith [Real.exp_pos (-t), Real.exp_pos (2 * t)]

omit [DecidableEq I] in
/-- A linear term integrates against the Gaussian by completing the square. -/
theorem integral_exp_realForm_sub (a : I → ℝ) :
    ∫ z : I → ℝ, Real.exp (C.realForm a z - C.realForm z z / 2) =
      Real.exp (C.realForm a a / 2) * ∫ z : I → ℝ, Real.exp (-(C.realForm z z / 2)) := by
  rw [← integral_const_mul,
    ← integral_sub_right_eq_self (fun z : I → ℝ => Real.exp (C.realForm a a / 2) *
      Real.exp (-(C.realForm z z / 2))) a]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  rw [C.realForm_sub_left, C.realForm_sub_right, C.realForm_sub_right, C.realForm_comm z a]
  ring

/-- **The Gaussian integral of the square of the product of the positive roots.** -/
theorem integral_sq_prod_realForm_mul_gaussian (hC : C.IsFiniteType) :
    ∫ z : I → ℝ, (∏ β ∈ hC.finite_positiveRoots.toFinset,
        C.realForm (fun i => (β i : ℝ)) z) ^ 2 * Real.exp (-(C.realForm z z / 2)) =
      (Nat.card C.weylGroup : ℝ) *
        (∏ β ∈ hC.finite_positiveRoots.toFinset, (C.form β C.rho : ℝ)) *
        ∫ z : I → ℝ, Real.exp (-(C.realForm z z / 2)) := by
  have := hC.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  set S := hC.finite_positiveRoots.toFinset
  let b : (I → ℤ) → (I → ℝ) → ℝ := fun β z => C.realForm (fun i => (β i : ℝ)) z
  let g : (I → ℝ) → ℝ := fun z => Real.exp (-(C.realForm z z / 2))
  let A : (I → ℝ) → ℝ := fun z => ∏ β ∈ S, (Real.exp (b β z / 2) - Real.exp (-(b β z / 2)))
  let ε : C.weylGroup → ℝ := fun w =>
    (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : ℝ)
  let v : C.weylGroup → I → ℝ := fun w => weightVector C ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho)
  let Z := ∫ z : I → ℝ, g z
  let ρv := weightVector C C.rho
  have hbρ : ∀ β, b β ρv = (C.form β C.rho : ℝ) := fun β => by
    simp only [b, ρv, realForm_weightVector hC, CartanDatum.form]
    push_cast
    exact sum_congr rfl fun i _ => by ring
  obtain ⟨δ, hδ, hlow⟩ := exists_mul_sq_norm_le_realForm hC
  -- a linear form is bounded by a multiple of the norm
  have hlin : ∀ a : I → ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |C.realForm a z| ≤ K * ‖z‖ := fun a => by
    refine ⟨∑ i, ∑ j, |a i * ((C.d i : ℝ) * (C.cartan i j : ℝ))|, by positivity, fun z => ?_⟩
    simp only [CartanDatum.realForm, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
  have hint : ∀ a : I → ℝ, Integrable fun z => Real.exp (C.realForm a z - C.realForm z z / 2) := by
    intro a
    obtain ⟨K, -, hK⟩ := hlin a
    refine (integrable_exp_mul_norm_sub_sq (half_pos hδ) K).mono' ?_
      (Eventually.of_forall fun z => ?_)
    · unfold CartanDatum.realForm
      fun_prop
    · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      have := (le_abs_self _).trans (hK z)
      have := hlow z
      linarith
  -- completing the square
  have hkey : ∀ s : ℝ, ∫ z, A (s • z) ^ 2 * g z =
      Real.exp (s ^ 2 * C.realForm ρv ρv) * Z *
        ((Nat.card C.weylGroup : ℝ) * A ((s ^ 2) • ρv)) := by
    intro s
    have hA : ∀ z, A z = ∑ w, ε w * Real.exp (C.realForm (v w) z) := fun z =>
      (sum_sign_mul_exp_eq_prod hC z).symm
    have hexp : ∀ z, A (s • z) ^ 2 * g z = ∑ w, ∑ u, ε w * ε u *
        Real.exp (C.realForm (s • (v w + v u)) z - C.realForm z z / 2) := by
      intro z
      rw [hA, sq, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [C.realForm_smul_left, C.realForm_add_left, C.realForm_smul_right, C.realForm_smul_right,
        mul_mul_mul_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp only [hexp]
    rw [integral_finsetSum _ fun w _ => integrable_finsetSum _ fun u _ => (hint _).const_mul _]
    have hnorm : ∀ w, C.realForm (v w) (v w) = C.realForm ρv ρv := fun w =>
      realForm_weightVector_apply_apply hC w.2 _ _
    have hterm : ∀ w, ∫ z, ∑ u, ε w * ε u *
        Real.exp (C.realForm (s • (v w + v u)) z - C.realForm z z / 2) =
          Real.exp (s ^ 2 * C.realForm ρv ρv) * Z * A ((s ^ 2) • ρv) := by
      intro w
      rw [integral_finsetSum _ fun u _ => (hint _).const_mul _, hA, mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft w⁻¹) _ _ fun u => ?_)
      rw [integral_const_mul, integral_exp_realForm_sub]
      have hv : C.realForm (v w) (v u) = C.realForm ρv (v (w⁻¹ * u)) := by
        conv_lhs => rw [show u = w * (w⁻¹ * u) by group]
        exact realForm_weightVector_apply_apply hC w.2 _ _
      have hε : ε w * ε u = ε (w⁻¹ * u) := by
        simp only [ε, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Int.units_inv_eq_self,
          Units.val_mul, Int.cast_mul]
      rw [C.realForm_smul_left, C.realForm_smul_right, C.realForm_add_left,
        C.realForm_comm _ (v w + v u), C.realForm_comm _ (v w + v u), C.realForm_add_left,
        C.realForm_add_left, hnorm, hnorm, C.realForm_comm (v u) (v w), hv, hε,
        Equiv.coe_mulLeft, C.realForm_smul_right, C.realForm_comm (v (w⁻¹ * u)) ρv]
      rw [show s * (s * (C.realForm ρv ρv + C.realForm ρv (v (w⁻¹ * u)) +
          (C.realForm ρv (v (w⁻¹ * u)) + C.realForm ρv ρv))) / 2 =
          s ^ 2 * C.realForm ρv ρv + s ^ 2 * C.realForm ρv (v (w⁻¹ * u)) by ring, Real.exp_add]
      ring
    rw [sum_congr rfl fun w _ => hterm w, sum_const, card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul]
    ring
  -- the limit
  have hsinh : ∀ x : ℝ, Tendsto (fun s : ℝ => (Real.exp (s * x / 2) - Real.exp (-(s * x / 2))) / s)
      (𝓝[>] 0) (𝓝 x) := fun x => by
    have h : HasDerivAt (fun s : ℝ => Real.exp (s * x / 2) - Real.exp (-(s * x / 2))) x 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const x).div_const 2)
      exact (h1.exp.sub h1.neg.exp).congr_deriv (by simp)
    refine (h.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).congr fun s => ?_
    simp [slope_def_field]
  have hA0 : ∀ z (s : ℝ), A (s • z) / s ^ S.card =
      ∏ β ∈ S, (Real.exp (s * b β z / 2) - Real.exp (-(s * b β z / 2))) / s := fun z s => by
    simp only [A, b, C.realForm_smul_right, prod_div_distrib, prod_const]
  have hL : Tendsto (fun s : ℝ => ∫ z, (A (s • z) / s ^ S.card) ^ 2 * g z) (𝓝[>] 0)
      (𝓝 (∫ z, (∏ β ∈ S, b β z) ^ 2 * g z)) := by
    choose K hK0 hK using fun β : I → ℤ => hlin fun i => (β i : ℝ)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => Real.exp ((2 * ∑ β ∈ S, 2 * K β) * ‖z‖ - δ / 2 * ‖z‖ ^ 2)) ?_ ?_
      (integrable_exp_mul_norm_sub_sq (half_pos hδ) _) ?_
    · refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
      simp only [A, b, g]
      unfold CartanDatum.realForm
      fun_prop
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, hA0, abs_prod]
      have hfac : ∀ β ∈ S, |(Real.exp (s * b β z / 2) - Real.exp (-(s * b β z / 2))) / s| ≤
          Real.exp (2 * K β * ‖z‖) := by
        intro β _
        rw [abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]
        refine (abs_exp_sub_exp_neg_le _).trans ?_
        have hb : |b β z| ≤ K β * ‖z‖ := hK β z
        have h1 : |s * b β z / 2| = s * (|b β z| / 2) := by
          rw [abs_div, abs_mul, abs_of_pos hs.1, abs_two]; ring
        rw [h1]
        calc 2 * (s * (|b β z| / 2)) * Real.exp (s * (|b β z| / 2))
            = |b β z| * Real.exp (s * (|b β z| / 2)) * s := by ring
          _ ≤ Real.exp (|b β z|) * Real.exp (|b β z|) * s := by
              gcongr
              · exact hs.1.le
              · linarith [Real.add_one_le_exp |b β z|]
              · nlinarith [abs_nonneg (b β z), hs.2]
          _ ≤ Real.exp (2 * K β * ‖z‖) * s := by
              rw [← Real.exp_add]
              gcongr
              · exact hs.1.le
              · linarith
      refine (mul_le_mul (pow_le_pow_left₀ (prod_nonneg fun β _ => abs_nonneg _)
        (prod_le_prod (fun β _ => abs_nonneg _) hfac) 2) (le_of_eq (Real.abs_exp _))
        (abs_nonneg _) (by positivity)).trans ?_
      rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, ← sum_mul]
      have := hlow z
      push_cast
      linarith
    · refine Eventually.of_forall fun z => ?_
      simp only [hA0]
      exact ((tendsto_finsetProd _ fun β _ => hsinh (b β z)).pow 2).mul_const _
  have hR : Tendsto (fun s : ℝ => Real.exp (s ^ 2 * C.realForm ρv ρv) * Z *
      ((Nat.card C.weylGroup : ℝ) * (A ((s ^ 2) • ρv) / (s ^ 2) ^ S.card))) (𝓝[>] 0)
      (𝓝 (1 * Z * ((Nat.card C.weylGroup : ℝ) * ∏ β ∈ S, (C.form β C.rho : ℝ)))) := by
    have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact pow_pos (Set.mem_Ioi.1 hs) 2
    refine (Tendsto.mul_const _ ?_).mul (Tendsto.const_mul _ ?_)
    · have hc : Continuous fun s : ℝ => Real.exp (s ^ 2 * C.realForm ρv ρv) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · simp only [hA0, ← hbρ]
      exact (tendsto_finsetProd _ fun β _ => hsinh (b β ρv)).comp hsq
  have huniq := tendsto_nhds_unique hL (hR.congr fun s => ?_)
  · exact huniq.trans (by ring)
  · have h1 : (fun z => (A (s • z) / s ^ S.card) ^ 2 * g z) =
        fun z => ((s ^ S.card) ^ 2)⁻¹ * (A (s • z) ^ 2 * g z) := funext fun z => by
      rw [div_pow]; ring
    simp only [h1, integral_const_mul, hkey]
    rw [← pow_mul, mul_comm 2 S.card, pow_mul]
    ring

end LowDimensionalTopology.Witten

end
