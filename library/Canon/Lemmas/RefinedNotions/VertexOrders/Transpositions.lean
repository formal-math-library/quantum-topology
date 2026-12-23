import Canon.Lemmas.FurtherTheory.FigureEightPartition.HTriangulation
import Canon.Lemmas.RefinedNotions.VertexOrders.StateKernel

/-!
# Exchanging neighbouring vertices of a tetrahedron

The weight of a tetrahedron is paired with coherent states at its four sides.  Exchanging two
neighbouring vertices, and with them the angles and the numbers at the edges of the sides, gives the
complex conjugate.

## Main results

* `RefinedNotions.VertexOrders.amplitude_swap_zero_one`
* `RefinedNotions.VertexOrders.amplitude_swap_one_two`
* `RefinedNotions.VertexOrders.amplitude_swap_two_three`
-/

noncomputable section

open Complex MeasureTheory Equiv QuantumTeichmuller QuantisationTheory.FiveTwo
open FurtherTheory.FigureEight (exists_norm_positiveWeight_le)
open scoped Real ComplexConjugate

namespace RefinedNotions.VertexOrders

variable {b : ℂ} {a a' c : ℝ}

/-- The inversion formula for the weight of a tetrahedron. -/
theorem conj_positiveWeight_neg (hb : IsParameter b) (ha : 0 < a) (ha1 : a < 1) (h : a + a' + c = 1)
    (u x₀ x₂ : ℝ) : conj (positiveWeight b a a' (-u) (x₀ + x₂)) =
      exp (π * I * (u ^ 2 + 2 * u * x₂)) * positiveWeight b a c u x₀ := by
  have hs : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have key := hb.dilogAt_mul_neg (r := u) hs
  rw [positiveWeight, positiveWeight, map_div₀, hb.conj_dilogAt hs, div_inv_eq_mul, ← exp_conj,
    mul_div_assoc', eq_div_iff (hb.dilogAt_ne_zero hs), mul_assoc, mul_comm (dilogAt b (-u) _), key,
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  obtain rfl : c = 1 - a - a' := by linarith
  simp only [map_add, map_mul, conj_ofReal, conj_I, map_ofNat, weightPhase, originPhase]
  push_cast
  ring

/-- The Fourier transform of the weight of a tetrahedron. -/
theorem integral_positiveWeight (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (k : ℝ) : ∫ u : ℝ, positiveWeight b a c u k =
      exp (π * I * k ^ 2 - 2 * π * halfWidth b * k * (1 - a - c) +
        (fourierPhase b a c + weightPhase (2 * halfWidth b) a c) * I) / dilogAt b (-k) (c - 1) := by
  have key := integral_exp_mul_exp_div_dilogAt hb ha hc hac (-k)
  have e : ∀ u : ℝ, positiveWeight b a c u k = exp (weightPhase (2 * halfWidth b) a c * I) *
      (exp (-(2 * π * I * (-k : ℝ) * u)) * exp (2 * π * halfWidth b * c * u) /
        dilogAt b u (a - 1)) := fun u => by
    rw [positiveWeight, mul_div_assoc', ← exp_add, ← exp_add]
    congr 2
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, key, mul_div_assoc', ← exp_add]
  congr 2
  push_cast
  ring

/-- The convolution of the weight of a tetrahedron with a Gaussian of modulus one. -/
theorem integral_positiveWeight_mul_exp (hb : IsParameter b) (ha : 0 < a) (ha' : 0 < a')
    (hc : 0 < c) (h : a + a' + c = 1) (x₀ w : ℝ) :
    ∫ u : ℝ, positiveWeight b a c u x₀ * exp (π * I * (u - w) ^ 2) =
      exp (π / 12 * I + π * I * x₀ ^ 2) * conj (positiveWeight b a' c (w - x₀) (-x₀)) := by
  have e : ∀ u : ℝ, positiveWeight b a c u x₀ * exp (π * I * (u - w) ^ 2) =
      exp (π * I * w ^ 2) * conj (positiveWeight b a a' (-u) (x₀ - w)) := fun u => by
    rw [sub_eq_add_neg x₀, conj_positiveWeight_neg hb ha (by linarith) h, ← mul_assoc, ← exp_add,
      mul_comm]
    congr 2
    push_cast
    ring
  have hs : |a' - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  simp only [e]
  rw [integral_const_mul, integral_neg_eq_self
    (fun u : ℝ => conj (positiveWeight b a a' u (x₀ - w))) volume, integral_conj,
    integral_positiveWeight hb ha ha' (by linarith), positiveWeight, map_div₀, map_div₀,
    hb.conj_dilogAt hs, hb.conj_dilogAt hs, neg_sub, mul_div_assoc', mul_div_assoc', ← exp_conj,
    ← exp_conj, ← exp_add, ← exp_add]
  congr 2
  obtain rfl : a = 1 - a' - c := by linarith
  simp only [map_add, map_sub, map_mul, map_pow, map_one, conj_ofReal, conj_I, map_ofNat,
    weightPhase, fourierPhase]
  push_cast
  ring

/-- The product of coherent states at the four sides of a positive tetrahedron. -/
def sideStates (g : Fin 4 → Fin 3 → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  coherentState (g 0) (x 0) * conj (coherentState (g 1) (x 1)) *
    (coherentState (g 2) (x 2) * conj (coherentState (g 3) (x 3)))

/-- The values of the four sides of a tetrahedron where the delta factor leaves three of them
free. -/
def sideValues (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![y 0, y 0 + y 1, y 1, y 2]

/-- The pairing of the weight of a positive tetrahedron with coherent states. -/
def amplitude (b : ℂ) (a c : ℝ) (g : Fin 4 → Fin 3 → ℝ) : ℂ :=
  ∫ y : Fin 3 → ℝ, positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y)

theorem norm_coherentState_le_one (g : Fin 3 → ℝ) (x : ℝ) : ‖coherentState g x‖ ≤ 1 := by
  rw [norm_coherentState, Real.exp_le_one_iff]
  have : 0 ≤ π * √3 / 2 := by positivity
  nlinarith [sq_nonneg (x - (g 0 - g 1))]

theorem continuous_sideStates (g : Fin 4 → Fin 3 → ℝ) : Continuous (sideStates g) := by
  have h : ∀ i, Continuous fun x : Fin 4 → ℝ => coherentState (g i) (x i) := fun i => by
    unfold coherentState
    fun_prop
  exact ((h 0).mul (continuous_conj.comp (h 1))).mul ((h 2).mul (continuous_conj.comp (h 3)))

theorem continuous_sideValues : Continuous sideValues := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [sideValues] <;> fun_prop

theorem continuous_amplitude (hb : IsParameter b) (ha : 0 < a) (ha1 : a < 1)
    (g : Fin 4 → Fin 3 → ℝ) : Continuous fun y : Fin 3 → ℝ =>
      positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y) :=
  ((continuous_positiveWeight hb ha ha1).comp₂ (by fun_prop) (by fun_prop)).mul
    ((continuous_sideStates g).comp continuous_sideValues)

/-- The integrand of the pairing is bounded by a Gaussian. -/
theorem exists_norm_amplitude_le (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : Fin 4 → Fin 3 → ℝ) (y : Fin 3 → ℝ),
      ‖positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y)‖ ≤
        K * ∏ i, Real.exp (-(π * √3 / 2) *
          (y i - (g (![0, 2, 3] i) 0 - g (![0, 2, 3] i) 1)) ^ 2) := by
  obtain ⟨K, κ, hK, hκ, hle⟩ := exists_norm_positiveWeight_le hb ha hc hac
  refine ⟨K, hK.le, fun g y => ?_⟩
  have h2 : ‖positiveWeight b a c (y 2 - y 1) (y 0)‖ ≤ K := (hle _ _).trans
    (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le) (abs_nonneg _))))
  rw [norm_mul]
  refine mul_le_mul h2 ?_ (norm_nonneg _) hK.le
  simp only [sideStates, norm_mul, RCLike.norm_conj, Fin.prod_univ_three, ← norm_coherentState]
  have h4 := mul_le_mul_of_nonneg_left (norm_coherentState_le_one (g 1) (sideValues y 1))
    (norm_nonneg (coherentState (g 0) (y 0)))
  rw [mul_one] at h4
  rw [mul_assoc ‖coherentState (g (![0, 2, 3] 0)) (y 0)‖]
  exact mul_le_mul h4 le_rfl (by positivity) (norm_nonneg _)

theorem integrable_prod_exp (r : Fin 3 → ℝ) :
    Integrable fun y : Fin 3 → ℝ => ∏ i, Real.exp (-(π * √3 / 2) * (y i - r i) ^ 2) :=
  Integrable.fintype_prod (f := fun (i : Fin 3) (t : ℝ) => Real.exp (-(π * √3 / 2) *
    (t - r i) ^ 2)) fun i => (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right _

/-- The integrand of the pairing is integrable. -/
theorem integrable_amplitude (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (g : Fin 4 → Fin 3 → ℝ) : Integrable fun y : Fin 3 → ℝ =>
      positiveWeight b a c (y 2 - y 1) (y 0) * sideStates g (sideValues y) := by
  obtain ⟨K, -, hK⟩ := exists_norm_amplitude_le hb ha hc hac
  exact ((integrable_prod_exp _).const_mul K).mono'
    (continuous_amplitude hb ha (by linarith) g).aestronglyMeasurable (.of_forall (hK g))

/-- Exchanging the vertices `0` and `1`. -/
theorem amplitude_swap_zero_one (hb : IsParameter b) (ha : 0 < a) (ha1 : a < 1)
    (h : a + a' + c = 1) (g : Fin 4 → Fin 3 → ℝ) :
    amplitude b a a' ![g 1, g 0, g 2 ∘ swap 0 1, g 3 ∘ swap 0 1] = conj (amplitude b a c g) := by
  have hM : |(!![1, 1, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := by
    simp [Matrix.det_fin_three]
  obtain ⟨hp, hm⟩ := measurePreserving_mulVec hM
  rw [amplitude, ← hp.integral_comp hm, amplitude, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : (!![1, 1, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).mulVec y =
      ![y 0 + y 1, -y 1, -y 2] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1 := congrArg conj (conj_positiveWeight_neg hb ha ha1 h (y 2 - y 1) (y 0) (y 1))
  have h2 := congrArg conj (conj_coherentState_swap_zero_one (g 2) (y 1))
  have h3 := conj_coherentState_swap_zero_one (g 3) (y 2)
  rw [conj_conj] at h1 h2
  simp only [e, sideStates, sideValues, Matrix.cons_val]
  rw [show -y 2 - -y 1 = -(y 2 - y 1) by ring, show y 0 + y 1 + -y 1 = y 0 by ring, h1, h2, h3]
  simp only [map_mul, conj_conj]
  have hp : conj (exp (π * I * (((y 2 - y 1 : ℝ) : ℂ) ^ 2 + 2 * (y 2 - y 1 : ℝ) * y 1))) *
      conj (exp (π * I * (y 1 : ℂ) ^ 2)) * exp (π * I * (y 2 : ℂ) ^ 2) = 1 := by
    rw [← exp_conj, ← exp_conj, ← exp_add, ← exp_add, exp_eq_one_iff]
    refine ⟨0, ?_⟩
    simp only [map_add, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat]
    push_cast
    ring
  linear_combination (conj (positiveWeight b a c (y 2 - y 1) (y 0)) *
    (coherentState (g 1) (y 0 + y 1) * conj (coherentState (g 0) (y 0)) *
      (conj (coherentState (g 2) (y 1)) * coherentState (g 3) (y 2)))) * hp

theorem continuous_coherentState_right (g : Fin 3 → ℝ) : Continuous (coherentState g) := by
  unfold coherentState
  fun_prop

theorem integrable_coherentState (g : Fin 3 → ℝ) : Integrable (coherentState g) := by
  refine ((integrable_exp_neg_mul_sq (b := π * √3 / 2) (by positivity)).comp_sub_right
    (g 0 - g 1)).mono' (continuous_coherentState_right g).aestronglyMeasurable
    (.of_forall fun x => (norm_coherentState g x).le)

theorem integrable_positiveWeight (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c) (hac : a + c < 1)
    (x₀ : ℝ) : Integrable fun u : ℝ => positiveWeight b a c u x₀ := by
  obtain ⟨K, κ, hK, hκ, hle⟩ := exists_norm_positiveWeight_le hb ha hc hac
  exact ((StateIntegral.integrable_exp_neg_mul_abs hκ).const_mul K).mono'
    ((continuous_positiveWeight hb ha (by linarith)).comp₂ continuous_id
      continuous_const).aestronglyMeasurable (.of_forall fun u => hle u x₀)

/-- The last side of a tetrahedron when the vertices `1` and `2` are exchanged. -/
theorem integral_conj_positiveWeight_mul_coherentState (hb : IsParameter b) (ha : 0 < a)
    (ha' : 0 < a') (hc : 0 < c) (h : a + a' + c = 1) (g : Fin 3 → ℝ) (x₀ x₂ : ℝ) :
    ∫ x : ℝ, conj (positiveWeight b a c (x - x₂) x₀) * coherentState g x =
      exp (-(π * I * x₀ ^ 2)) * ∫ y : ℝ, positiveWeight b a' c (y - x₂ - x₀) (-x₀) *
        conj (coherentState (g ∘ swap 1 2) y) := by
  have h1 : ∀ x : ℝ, coherentState g x = exp (π / 12 * I) *
      ∫ y : ℝ, conj (exp (π * I * (x - y) ^ 2)) * conj (coherentState (g ∘ swap 1 2) y) :=
    fun x => by
      have := congrArg conj (conj_coherentState_eq_integral g x)
      rw [conj_conj, map_mul, ← exp_conj, ← integral_conj] at this
      simpa [map_ofNat] using this
  have h2 : Integrable fun p : ℝ × ℝ => conj (positiveWeight b a c (p.1 - x₂) x₀) *
      (conj (exp (π * I * (p.1 - p.2) ^ 2)) * conj (coherentState (g ∘ swap 1 2) p.2)) := by
    have i1 := ((integrable_positiveWeight hb ha hc (by linarith) x₀).comp_sub_right x₂).mul_prod
      (integrable_coherentState (g ∘ swap 1 2))
    have c1 : Continuous fun p : ℝ × ℝ => positiveWeight b a c (p.1 - x₂) x₀ :=
      (continuous_positiveWeight hb ha (by linarith)).comp₂ (by fun_prop) (by fun_prop)
    have c2 := continuous_coherentState_right (g ∘ swap 1 2)
    refine i1.mono (Continuous.aestronglyMeasurable ((continuous_conj.comp c1).mul
      ((continuous_conj.comp (by fun_prop)).mul (continuous_conj.comp (c2.comp continuous_snd)))))
      (.of_forall fun p => le_of_eq ?_)
    have e : ‖exp (π * I * (p.1 - p.2) ^ 2)‖ = 1 := by
      rw [show (π * I * (p.1 - p.2) ^ 2 : ℂ) = ((π * (p.1 - p.2) ^ 2 : ℝ) : ℂ) * I by
        push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    simp only [norm_mul, RCLike.norm_conj, e, one_mul]
  calc _ = exp (π / 12 * I) * ∫ x : ℝ, ∫ y : ℝ, conj (positiveWeight b a c (x - x₂) x₀) *
        (conj (exp (π * I * (x - y) ^ 2)) * conj (coherentState (g ∘ swap 1 2) y)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [integral_const_mul]
        rw [h1 x]
        ring
    _ = exp (π / 12 * I) * ∫ y : ℝ, ∫ x : ℝ, conj (positiveWeight b a c (x - x₂) x₀) *
        (conj (exp (π * I * (x - y) ^ 2)) * conj (coherentState (g ∘ swap 1 2) y)) := by
        rw [integral_integral_swap h2]
    _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y => ?_)
        have h3 := congrArg conj (integral_positiveWeight_mul_exp hb ha ha' hc h x₀ (y - x₂))
        have h4 : ∫ x : ℝ, conj (positiveWeight b a c (x - x₂) x₀) *
            (conj (exp (π * I * (x - y) ^ 2)) * conj (coherentState (g ∘ swap 1 2) y)) =
            conj (∫ u : ℝ, positiveWeight b a c u x₀ * exp (π * I * (u - (y - x₂ : ℝ)) ^ 2)) *
              conj (coherentState (g ∘ swap 1 2) y) := by
          rw [← integral_conj, ← integral_mul_const, ← integral_sub_right_eq_self
            (fun u : ℝ => conj (positiveWeight b a c u x₀ * exp (π * I * (u - (y - x₂ : ℝ)) ^ 2)) *
              conj (coherentState (g ∘ swap 1 2) y)) x₂]
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [map_mul conj]
          rw [← mul_assoc]
          congr 4
          push_cast
          ring
        beta_reduce
        rw [h4, h3, map_mul, conj_conj, ← exp_conj, ← mul_assoc, ← mul_assoc, ← exp_add,
          ← mul_assoc]
        congr 3
        simp only [map_add, map_mul, map_div₀, map_pow, conj_ofReal, conj_I, map_ofNat]
        ring

/-- Exchanging the vertices `1` and `2`. -/
theorem amplitude_swap_one_two (hb : IsParameter b) (ha : 0 < a) (ha' : 0 < a') (hc : 0 < c)
    (h : a + a' + c = 1) (g : Fin 4 → Fin 3 → ℝ) :
    amplitude b a' c ![g 0 ∘ swap 0 1, g 2, g 1, g 3 ∘ swap 1 2] = conj (amplitude b a c g) := by
  have hM : |(!![-1, 0, 0; 1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := by
    simp [Matrix.det_fin_three]
  obtain ⟨hp, hm⟩ := measurePreserving_mulVec hM
  have e : ∀ y, (!![-1, 0, 0; 1, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).mulVec y =
      ![-y 0, y 0 + y 1, y 2] := fun y => by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have i1 := (hp.integrable_comp_emb hm).2 (integrable_amplitude hb ha' hc (by linarith)
    ![g 0 ∘ swap 0 1, g 2, g 1, g 3 ∘ swap 1 2])
  have i2 : Integrable fun y : Fin 3 → ℝ => conj (positiveWeight b a c (y 2 - y 1) (y 0) *
      sideStates g (sideValues y)) := (LinearIsometryEquiv.integrable_comp_iff conjLIE).2
    (integrable_amplitude hb ha hc (by linarith) g)
  rw [amplitude, ← hp.integral_comp hm, amplitude, ← integral_conj]
  refine (integral_fin_three i1).2.trans (Eq.trans ?_ (integral_fin_three i2).2.symm)
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 := congrArg conj (conj_coherentState_swap_zero_one (g 0) y.1)
  rw [conj_conj, map_mul, ← exp_conj] at h1
  have h2 := integral_conj_positiveWeight_mul_coherentState hb ha ha' hc h (g 3) y.1 y.2
  simp only [Function.comp_apply, e, sideStates, sideValues, Matrix.cons_val, map_mul, conj_conj]
  set N := conj (coherentState (g 0) y.1) * coherentState (g 1) (y.1 + y.2) *
    conj (coherentState (g 2) y.2)
  trans N * ∫ x : ℝ, conj (positiveWeight b a c (x - y.2) y.1) * coherentState (g 3) x
  · rw [h2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [h1, show -y.1 + (y.1 + y.2) = y.2 by ring, show z - (y.1 + y.2) = z - y.2 - y.1 by ring,
      show conj (π * I * (y.1 : ℂ) ^ 2) = -(π * I * y.1 ^ 2) by
        simp only [map_mul, map_pow, conj_ofReal, conj_I]; ring]
    ring
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    ring

theorem positiveWeight_eq_exp_mul (b : ℂ) (a c u x₀ : ℝ) :
    positiveWeight b a c u x₀ = exp (2 * π * I * u * x₀) * positiveWeight b a c u 0 := by
  rw [positiveWeight, positiveWeight, mul_div_assoc', ← exp_add]
  congr 2
  push_cast
  ring

/-- Exchanging the vertices `2` and `3`. -/
theorem amplitude_swap_two_three (hb : IsParameter b) (ha : 0 < a) (ha' : 0 < a') (hc : 0 < c)
    (h : a + a' + c = 1) (g : Fin 4 → Fin 3 → ℝ) :
    amplitude b a a' ![g 0 ∘ swap 1 2, g 1 ∘ swap 1 2, g 3, g 2] = conj (amplitude b a c g) := by
  have hM : |(!![0, 0, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := by
    simp [Matrix.det_fin_three]
  have hN : |(!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det| = 1 := by
    simp [Matrix.det_fin_three]
  obtain ⟨hp, hm⟩ := measurePreserving_mulVec hM
  obtain ⟨hp', hm'⟩ := measurePreserving_mulVec hN
  have e : ∀ y, (!![0, 0, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec y =
      ![y 2, y 1, y 0] := fun y => by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e' : ∀ y, (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec y =
      ![y 2, y 0, y 1] := fun y => by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have i1 := (hp.integrable_comp_emb hm).2 (integrable_amplitude hb ha ha' (by linarith)
    ![g 0 ∘ swap 1 2, g 1 ∘ swap 1 2, g 3, g 2])
  have i2 : Integrable ((fun y : Fin 3 → ℝ => conj (positiveWeight b a c (y 2 - y 1) (y 0) *
      sideStates g (sideValues y))) ∘ Matrix.mulVec !![0, 0, 1; 1, 0, 0; 0, 1, 0]) :=
    (hp'.integrable_comp_emb hm').2 ((LinearIsometryEquiv.integrable_comp_iff conjLIE).2
      (integrable_amplitude hb ha hc (by linarith) g))
  rw [amplitude, ← hp.integral_comp hm, amplitude, ← integral_conj,
    ← hp'.integral_comp hm' fun y => conj _]
  refine (integral_fin_three i1).2.trans (Eq.trans ?_ (integral_fin_three i2).2.symm)
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 := congrArg conj (conj_positiveWeight_neg hb ha (by linarith) h (y.2 - y.1) 0 0)
  rw [conj_conj, add_zero, map_mul, ← exp_conj] at h1
  have h2 := overlap_swap_one_two (g 0) (g 1) y.1 (y.2 - y.1)
  rw [add_sub_cancel, neg_sub] at h2
  simp only [Function.comp_apply, e, e', sideStates, sideValues, Matrix.cons_val, map_mul,
    conj_conj]
  set N := coherentState (g 3) y.2 * conj (coherentState (g 2) y.1)
  trans N * (positiveWeight b a a' (y.1 - y.2) 0 *
    overlap (g 0 ∘ swap 1 2) (g 1 ∘ swap 1 2) y.2 (y.1 - y.2))
  · rw [overlap, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [positiveWeight_eq_exp_mul b a a']
    ring
  · have hp : exp (conj (π * I * (((y.2 - y.1 : ℝ) : ℂ) ^ 2 + 2 * (y.2 - y.1 : ℝ) * (0 : ℝ)))) *
        exp (π * I * ((y.2 - y.1 : ℝ) : ℂ) ^ 2) = 1 := by
      rw [← exp_add, exp_eq_one_iff]
      refine ⟨0, ?_⟩
      simp only [map_add, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat]
      push_cast
      ring
    rw [h2, ← neg_sub y.2 y.1, h1, overlap, ← integral_conj]
    trans (N * conj (positiveWeight b a c (y.2 - y.1) 0)) * ∫ z : ℝ, conj (exp (2 * π * I *
      (y.2 - y.1 : ℝ) * z) * (coherentState (g 0) z * conj (coherentState (g 1) (z + y.1))))
    · linear_combination (N * conj (positiveWeight b a c (y.2 - y.1) 0) * ∫ z : ℝ, conj (exp (2 *
        π * I * (y.2 - y.1 : ℝ) * z) * (coherentState (g 0) z *
          conj (coherentState (g 1) (z + y.1))))) * hp
    · rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      beta_reduce
      rw [positiveWeight_eq_exp_mul b a c _ z]
      simp only [map_mul conj, conj_conj, N]
      ring

end RefinedNotions.VertexOrders

end
