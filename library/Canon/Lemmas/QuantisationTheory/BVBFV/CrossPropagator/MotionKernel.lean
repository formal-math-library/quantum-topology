/-
Integrals of two kernels with parameters, and linear changes of variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.KernelComposition

/-!
# Kernels with parameters

A product of two kernels on a space, the second read at a point which moves with a parameter at
least as fast as the parameter, is jointly integrable against a function of linear growth in the
point and of degree `n` in the parameter, when the dimension of the parameters plus `n` is at
most that of the space.  A linear change of variables costs a constant.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_integral_comp_linearEquiv`
* `QuantisationTheory.BVBFV.CrossPropagator.integrable_kernelProduct`,
  `integrable_kernelProduct_affine`
-/

open MeasureTheory Module Set Real

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

/-- **A linear change of variables** keeps integrability and costs a constant. -/
theorem exists_integral_comp_linearEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure E)
    [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure] (T : E ≃L[ℝ] F) :
    ∃ c : ℝ, (∀ f : F → ℝ, Integrable f ν → Integrable (fun x => f (T x)) μ) ∧
      ∀ f : F → ℝ, ∫ x, f (T x) ∂μ = c * ∫ y, f y ∂ν := by
  have : (μ.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map μ
  have hT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hc := Measure.isAddLeftInvariant_eq_smul (μ.map T) ν
  refine ⟨(μ.map T).addHaarScalarFactor ν, fun f hf => ?_, fun f => ?_⟩
  · refine hT.integrable_map_iff.1 ?_
    rw [hc]
    exact hf.smul_measure_nnreal
  · rw [← hT.integral_map]
    conv_lhs => rw [hc]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

/-- A height and a length dominate one more than the length. -/
theorem exists_mul_one_add_le {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → (c * (1 + x)) ^ 2 ≤ x ^ 2 + t ^ 2 := by
  refine ⟨t / (1 + t), by positivity, fun x hx => ?_⟩
  have h : t / (1 + t) * (1 + x) ≤ max x t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rcases le_total t x with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have h0 : 0 ≤ t / (1 + t) * (1 + x) := by positivity
  rcases max_choice x t with h' | h' <;> rw [h'] at h <;>
    nlinarith [pow_le_pow_left₀ h0 h 2, sq_nonneg x, sq_nonneg t]

section Bound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The kernel falls off with the power of the dimension plus one. -/
theorem exists_seamKernel_le {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ a : V, seamKernel t a ≤ K * (1 + ‖a‖) ^ (-((finrank ℝ V : ℝ) + 1)) := by
  obtain ⟨c, hc, hle⟩ := exists_mul_one_add_le ht
  refine ⟨c ^ (-((finrank ℝ V : ℝ) + 1)), by positivity, fun a => ?_⟩
  have he : (0 : ℝ) < 1 + ‖a‖ := by positivity
  rw [seamKernel, ← mul_rpow hc.le he.le]
  calc (‖a‖ ^ 2 + t ^ 2) ^ (-halfDegree V) ≤ ((c * (1 + ‖a‖)) ^ 2) ^ (-halfDegree V) :=
        rpow_le_rpow_of_nonpos (by positivity) (hle _ (norm_nonneg a))
          (neg_nonpos.2 (halfDegree_pos V).le)
    _ = _ := by
        rw [← rpow_natCast_mul (by positivity), halfDegree]
        congr 1
        push_cast
        ring

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

/-- Two powers of lengths which together dominate a third. -/
theorem rpow_mul_rpow_mul_le {e₁ e₂ e₃ d : ℝ} (h₁ : 1 ≤ e₁) (h₁₂ : e₁ ≤ e₂) (h₃ : 0 < e₃)
    (h : e₃ ≤ e₁ + e₂) (hd : 1 ≤ d) :
    e₁ ^ (-d) * e₂ ^ (-d) * e₁ ≤
      2 ^ (d - 1 / 2) * e₁ ^ (-(d - 1 / 2)) * e₃ ^ (-(d - 1 / 2)) := by
  have he₁ : 0 < e₁ := one_pos.trans_le h₁
  have he₂ : 0 < e₂ := he₁.trans_le h₁₂
  have h2 : e₁ ^ (1 / 2 : ℝ) * e₂ ^ (-d) ≤ 2 ^ (d - 1 / 2) * e₃ ^ (-(d - 1 / 2)) := by
    calc e₁ ^ (1 / 2 : ℝ) * e₂ ^ (-d) ≤ e₂ ^ (1 / 2 : ℝ) * e₂ ^ (-d) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow he₁.le h₁₂ (by norm_num)) (by positivity)
      _ = e₂ ^ (-(d - 1 / 2)) := by rw [← rpow_add he₂]; ring_nf
      _ ≤ (e₃ / 2) ^ (-(d - 1 / 2)) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by
          rw [div_rpow h₃.le zero_le_two, rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  calc e₁ ^ (-d) * e₂ ^ (-d) * e₁ = e₁ ^ (-(d - 1 / 2)) * (e₁ ^ (1 / 2 : ℝ) * e₂ ^ (-d)) := by
        rw [← mul_assoc, ← rpow_add he₁, show -(d - 1 / 2) + 1 / 2 = -d + 1 by ring,
          rpow_add he₁, rpow_one]
        ring
    _ ≤ e₁ ^ (-(d - 1 / 2)) * (2 ^ (d - 1 / 2) * e₃ ^ (-(d - 1 / 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **A product of two kernels with a parameter** is integrable against a function of linear
growth in the point and of degree `n` in the parameter. -/
theorem integrable_kernelProduct {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {ψ : U → V}
    (hψ : Continuous ψ) (hψn : ∀ Z, ‖Z‖ ≤ ‖ψ Z‖) {f : V × U → ℝ} (hf : Continuous f) {n : ℕ}
    (hdim : finrank ℝ U + n ≤ finrank ℝ V) {K : ℝ}
    (hK : ∀ a Z, |f (a, Z)| ≤ K * (1 + ‖Z‖) ^ n * (1 + ‖a‖))
    (hK' : ∀ a Z, |f (a, Z)| ≤ K * (1 + ‖Z‖) ^ n * (1 + ‖ψ Z - a‖)) :
    Integrable (fun p : V × U => seamKernel t p.1 * seamKernel s (ψ p.2 - p.1) * f p)
      ((volume : Measure V).prod volume) := by
  set d := (finrank ℝ V : ℝ) + 1
  set r := d - 1 / 2
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hdimR : (finrank ℝ U : ℝ) + n ≤ finrank ℝ V := by exact_mod_cast hdim
  have hrV : (finrank ℝ V : ℝ) < r := by simp only [r, d]; linarith
  have hrU : (finrank ℝ U : ℝ) < r - n := by simp only [r, d]; linarith
  obtain ⟨K₁, hK₁, hk₁⟩ := exists_seamKernel_le (V := V) ht
  obtain ⟨K₂, hK₂, hk₂⟩ := exists_seamKernel_le (V := V) hs
  have hK0 : 0 ≤ K := by
    have h := (abs_nonneg _).trans (hK 0 0)
    simpa using h
  set φ : U → ℝ := fun Z => K₁ * K₂ * K * 2 ^ r * (1 + ‖Z‖) ^ (-(r - n))
  set ω : V → ℝ := fun a => (1 + ‖a‖) ^ (-r)
  have hφ : Integrable φ := (integrable_one_add_norm hrU).const_mul _
  have hω : Integrable ω := integrable_one_add_norm hrV
  have h1 : Integrable (fun p : V × U => ω p.1 * φ p.2) ((volume : Measure V).prod volume) :=
    hω.mul_prod hφ
  have h2 : Integrable (fun p : V × U => ω (ψ p.2 - p.1) * φ p.2)
      ((volume : Measure V).prod volume) := by
    have hc : Continuous fun p : V × U => ω (ψ p.2 - p.1) * φ p.2 := by
      refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun p => Or.inl (by positivity))
        (continuous_const.mul (Continuous.rpow_const (by fun_prop) fun p => Or.inl
          (by positivity)))
    refine (integrable_prod_iff' hc.aestronglyMeasurable).2
      ⟨ae_of_all _ fun Z => (hω.comp_sub_left (ψ Z)).mul_const (φ Z), ?_⟩
    have he : ∀ Z, ∫ a, ‖ω (ψ Z - a) * φ Z‖ = (∫ a, ω a) * φ Z := fun Z => by
      have h0 : ∀ a, ‖ω (ψ Z - a) * φ Z‖ = ω (ψ Z - a) * φ Z := fun a =>
        norm_of_nonneg (by positivity)
      simp only [h0]
      rw [integral_mul_const, integral_sub_left_eq_self ω]
    simp only [he]
    exact hφ.const_mul _
  refine (h1.add h2).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (((continuous_seamKernel ht).comp continuous_fst).mul ((continuous_seamKernel hs).comp
      ((hψ.comp continuous_snd).sub continuous_fst))).mul hf |>.aestronglyMeasurable
  obtain ⟨a, Z⟩ := p
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs,
    abs_of_pos (seamKernel_pos ht _), abs_of_pos (seamKernel_pos hs _)]
  set e₁ := 1 + ‖a‖
  set e₂ := 1 + ‖ψ Z - a‖
  set e₃ := 1 + ‖Z‖
  have he₁ : 1 ≤ e₁ := le_add_of_nonneg_right (norm_nonneg _)
  have he₂ : 1 ≤ e₂ := le_add_of_nonneg_right (norm_nonneg _)
  have he₃ : 0 < e₃ := by positivity
  have hsum : e₃ ≤ e₁ + e₂ := by
    have h := norm_add_le (ψ Z - a) a
    rw [sub_add_cancel] at h
    simp only [e₁, e₂, e₃]
    linarith [hψn Z]
  have hpow : e₃ ^ n * e₃ ^ (-r) = e₃ ^ (-(r - n)) := by
    rw [← rpow_natCast, ← rpow_add he₃]
    ring_nf
  have hprod : seamKernel t a * seamKernel s (ψ Z - a) ≤ K₁ * K₂ * (e₁ ^ (-d) * e₂ ^ (-d)) :=
    (mul_le_mul (hk₁ a) (hk₂ _) (seamKernel_pos hs _).le (by positivity)).trans_eq (by ring)
  have hω₁ : 0 ≤ ω a * φ Z := by positivity
  have hω₂ : 0 ≤ ω (ψ Z - a) * φ Z := by positivity
  have key : ∀ {x y : ℝ}, 1 ≤ x → x ≤ y → e₃ ≤ x + y → |f (a, Z)| ≤ K * e₃ ^ n * x →
      x ^ (-d) * y ^ (-d) = e₁ ^ (-d) * e₂ ^ (-d) →
      seamKernel t a * seamKernel s (ψ Z - a) * |f (a, Z)| ≤ x ^ (-r) * φ Z := by
    intro x y hx hxy hxy3 hfx hsym
    calc seamKernel t a * seamKernel s (ψ Z - a) * |f (a, Z)|
        ≤ K₁ * K₂ * (x ^ (-d) * y ^ (-d)) * (K * e₃ ^ n * x) :=
          hsym ▸ mul_le_mul hprod hfx (abs_nonneg _) (by positivity)
      _ = K₁ * K₂ * K * e₃ ^ n * (x ^ (-d) * y ^ (-d) * x) := by ring
      _ ≤ K₁ * K₂ * K * e₃ ^ n * (2 ^ r * x ^ (-r) * e₃ ^ (-r)) :=
          mul_le_mul_of_nonneg_left (rpow_mul_rpow_mul_le hx hxy he₃ hxy3 hd) (by positivity)
      _ = x ^ (-r) * φ Z := by
          simp only [φ, e₃] at hpow ⊢
          rw [← hpow]
          ring
  rcases le_total e₁ e₂ with h | h
  · exact (key he₁ h hsum (hK a Z) rfl).trans (le_add_of_nonneg_right hω₂)
  · exact (key he₂ h (hsum.trans_eq (add_comm _ _)) (hK' a Z) (mul_comm _ _)).trans
      (le_add_of_nonneg_left hω₁)

/-- **A product of two kernels with a parameter** is integrable against the values of an affine
family of forms on vectors which grow linearly with the parameter. -/
theorem integrable_kernelProduct_affine {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {ψ : U → V}
    (hψ : Continuous ψ) (hψn : ∀ Z, ‖Z‖ ≤ ‖ψ Z‖) {n : ℕ}
    (hdim : finrank ℝ U + n ≤ finrank ℝ V) (Φ : E →ᴬ[ℝ] X [⋀^Fin n]→L[ℝ] ℝ) (L : V →L[ℝ] E)
    {c : E} (hψL : ∀ Z, L (ψ Z) = c) {η : U → Fin n → X} (hη : Continuous η) {C : Fin n → ℝ}
    (hC : ∀ Z i, ‖η Z i‖ ≤ C i * (1 + ‖Z‖)) :
    Integrable (fun p : V × U =>
        seamKernel t p.1 * seamKernel s (ψ p.2 - p.1) * Φ (L p.1) (η p.2))
      ((volume : Measure V).prod volume) := by
  have hC0 : ∀ i, 0 ≤ C i := fun i => by
    have h := (norm_nonneg _).trans (hC 0 i)
    simpa using h
  have hB : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => hC0 i
  set M := (‖Φ 0‖ + ‖Φ.contLinear‖) * (∏ i, C i) with hM
  set Lc := 1 + ‖L‖ + ‖c‖ with hLc
  have hbound : ∀ a Z, |Φ (L a) (η Z)| ≤ M * (1 + ‖Z‖) ^ n * (1 + ‖L a‖) := fun a Z => by
    have h1 : ‖Φ (L a)‖ ≤ (‖Φ 0‖ + ‖Φ.contLinear‖) * (1 + ‖L a‖) := by
      rw [show Φ (L a) = Φ.contLinear (L a) + Φ 0 by simpa using congrFun Φ.decomp (L a)]
      refine (norm_add_le _ _).trans ((add_le_add (Φ.contLinear.le_opNorm _) le_rfl).trans ?_)
      nlinarith [norm_nonneg (Φ 0), norm_nonneg Φ.contLinear, norm_nonneg (L a)]
    refine ((Φ (L a)).le_opNorm (η Z)).trans ((mul_le_mul h1
      (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hC Z i)
      (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hM]
    ring
  have hM0 : 0 ≤ M := by positivity
  refine integrable_kernelProduct ht hs hψ hψn (f := fun p : V × U => Φ (L p.1) (η p.2))
    ((Φ.continuous.comp (L.continuous.comp continuous_fst)).eval (hη.comp continuous_snd)) hdim
    (K := M * Lc) (fun a Z => ?_) fun a Z => ?_
  · calc _ ≤ _ := hbound a Z
      _ ≤ M * (1 + ‖Z‖) ^ n * (Lc * (1 + ‖a‖)) := mul_le_mul_of_nonneg_left (by
          simp only [hLc]
          nlinarith [L.le_opNorm a, norm_nonneg a, norm_nonneg c, norm_nonneg L,
            mul_nonneg (norm_nonneg c) (norm_nonneg a)]) (by positivity)
      _ = _ := by ring
  · have h : ‖L a‖ ≤ ‖c‖ + ‖L‖ * ‖ψ Z - a‖ :=
      calc ‖L a‖ = ‖c - L (ψ Z - a)‖ := by rw [map_sub, hψL, sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (L.le_opNorm _))
    calc _ ≤ _ := hbound a Z
      _ ≤ M * (1 + ‖Z‖) ^ n * (Lc * (1 + ‖ψ Z - a‖)) := mul_le_mul_of_nonneg_left (by
          simp only [hLc]
          nlinarith [norm_nonneg (ψ Z - a), norm_nonneg c, norm_nonneg L,
            mul_nonneg (norm_nonneg c) (norm_nonneg (ψ Z - a))]) (by positivity)
      _ = _ := by ring

end Bound

end QuantisationTheory.BVBFV.CrossPropagator

end
