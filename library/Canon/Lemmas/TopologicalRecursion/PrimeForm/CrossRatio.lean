/-
The Bergman kernel and theta functions along two curves.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Curves

/-!
# The Bergman kernel along two disjoint curves

Along two curves the Bergman kernel is the mixed second derivative of the logarithm of an odd theta
function.  So the exponential of its integral is the cross ratio of the values at the end points.

## Main results

* `TopologicalRecursion.IsAbelMap.hasDerivAt_kernel`: the second derivative.
* `TopologicalRecursion.IsAbelMap.exp_integral_kernel`: the cross ratio.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open RiemannSurface (thetaWithCharacteristic)
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real ComplexConjugate

namespace TopologicalRecursion

/-- A function is determined by its logarithmic derivative and one value. -/
theorem eq_mul_exp_integral {G f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hG : ContinuousOn G (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt G (f s * G s) s) :
    G b = G a * Complex.exp (∫ s in a..b, f s) := by
  have hf := hfc.intervalIntegrable_of_Icc hab (μ := MeasureTheory.volume)
  have h1 : ContinuousOn (fun s => ∫ r in a..s, f r) (Icc a b) :=
    (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc).mono Icc_subset_uIcc
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := 0)
    (f := fun s => G s * Complex.exp (-∫ r in a..s, f r)) hab (hG.mul h1.neg.cexp) (fun s hs => by
      have h3 := intervalIntegral.integral_hasDerivAt_right (hf.mono_set (uIcc_subset_uIcc
        left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hs))))
        ((hfc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hfc.continuousAt (Icc_mem_nhds hs.1 hs.2))
      refine ((hd s hs).mul h3.neg.cexp).congr_deriv ?_
      change _ = (0 : ℂ)
      ring) (intervalIntegrable_const (c := (0 : ℂ)))
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, intervalIntegral.integral_same,
    neg_zero, Complex.exp_zero, mul_one] at h2
  rw [← sub_eq_zero.1 h2.symm, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one]

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {μ ν : Fin g → ℂ}

/-- The derivative of an odd theta function is even. -/
theorem fderiv_theta_neg (hτ' : (τ.map Complex.im).PosDef)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w)
    (w : Fin g → ℂ) : fderiv ℂ (thetaWithCharacteristic τ μ ν) (-w) =
      fderiv ℂ (thetaWithCharacteristic τ μ ν) w := by
  have hd := differentiable_thetaWithCharacteristic hτ' μ ν
  have h1 := ((hd (-w)).hasFDerivAt.comp w (hasFDerivAt_id w).neg).neg
  have h2 := (h1.congr_of_eventuallyEq (f₁ := thetaWithCharacteristic τ μ ν) (.of_forall fun w => by
    simp [hodd])).unique (hd w).hasFDerivAt
  rw [← h2]
  ext
  simp

/-- The derivative of a theta function depends continuously on the point and the vector. -/
theorem continuous_fderiv_theta (hτ' : (τ.map Complex.im).PosDef) (μ ν : Fin g → ℂ) :
    Continuous fun x : (Fin g → ℂ) × (Fin g → ℂ) =>
      fderiv ℂ (thetaWithCharacteristic τ μ ν) x.1 x.2 := by
  simp only [fun x : (Fin g → ℂ) × (Fin g → ℂ) => fderiv_apply_eq_sum
    (thetaWithCharacteristic τ μ ν) x.1 x.2]
  exact continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_snd).mul
    ((differentiable_fderiv_theta hτ' μ ν _).continuous.comp continuous_fst)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {A B : Fin g → ℝ → X}
  {η : Fin g → X → ℂ} {a : X → Fin g → ℂ}
  {γ δ : ℝ → X}

/-- **The Bergman kernel along two curves** is the mixed second derivative of the logarithm of an
odd theta function. -/
theorem IsAbelMap.hasDerivAt_kernel (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) {s t : ℝ}
    (hs : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ s)) ≠ 0)
    (ht : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (δ t)) ≠ 0) (hst : γ s ≠ δ t) :
    thetaWithCharacteristic τ μ ν (abelLift η a γ s - abelLift η a δ t) ≠ 0 ∧
    HasDerivAt (fun t => fderiv ℂ (thetaWithCharacteristic τ μ ν)
      (abelLift η a γ s - abelLift η a δ t) (fun k => formAlong (η k) γ s) /
        thetaWithCharacteristic τ μ ν (abelLift η a γ s - abelLift η a δ t))
      (formAlong (fun p => formAlong (K p) δ t) γ s) t := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  have h0 : thetaWithCharacteristic τ μ ν 0 = 0 := by
    have h1 := hodd 0
    rw [neg_zero] at h1
    exact self_eq_neg.1 h1
  have hs' := ha.sub_abelLift_mem h.holomorphic hγ s
  have ht' := ha.sub_abelLift_mem h.holomorphic hδ t
  have hne : thetaWithCharacteristic τ μ ν (abelLift η a γ s - abelLift η a δ t) ≠ 0 := fun h1 =>
    ha.thetaWithCharacteristic_ne_zero h hodd hst (ha.exists_ne_zero h hs) (ha.exists_ne_zero h ht)
      ((theta_sub_eq_zero_iff hτ hs' ht').2 h1)
  refine ⟨hne, ?_⟩
  have h1 := (ha.hasDerivAt_logDeriv h hK h0 hδ hs hs' hst.symm (by
    rw [← neg_sub, hodd]
    exact neg_ne_zero.2 hne)).mul_const (-velocity γ s)
  refine (h1.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (neg_mul_neg _ _)
  have h2 : (fun k => formAlong (η k) γ s) = velocity γ s • fun k => η k (γ s) :=
    funext fun k => mul_comm _ _
  have h3 := hodd (abelLift η a γ s - abelLift η a δ t)
  have h4 := fderiv_theta_neg hτ' hodd (abelLift η a γ s - abelLift η a δ t)
  rw [neg_sub] at h3 h4
  beta_reduce
  rw [h2, map_smul, h3, h4, smul_eq_mul]
  ring

/-- The logarithmic derivative of a theta function at the difference of the lifts is continuous. -/
theorem continuousOn_logDeriv (h : IsPeriodData A B η τ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    {w : Fin g → ℂ} {S : Set ℝ}
    (hS : ∀ s ∈ S, thetaWithCharacteristic τ μ ν (abelLift η a γ s - w) ≠ 0) :
    ContinuousOn (fun s => fderiv ℂ (thetaWithCharacteristic τ μ ν) (abelLift η a γ s - w)
      (fun k => formAlong (η k) γ s) / thetaWithCharacteristic τ μ ν (abelLift η a γ s - w)) S := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  have h1 : Continuous fun s => abelLift η a γ s - w := (continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_abelLift h.holomorphic a hγ s).continuousAt).sub continuous_const
  have h2 : Continuous fun s k => formAlong (η k) γ s := continuous_pi fun k =>
    continuous_iff_continuousAt.2 fun t => continuousAt_formAlong hγ (h.holomorphic k (γ t))
  exact ((continuous_fderiv_theta hτ' μ ν).comp (h1.prodMk h2)).continuousOn.div
    ((differentiable_thetaWithCharacteristic hτ' μ ν).continuous.comp h1).continuousOn hS

/-- **The integral of the Bergman kernel over two disjoint curves** is the logarithm of the cross
ratio of the values of an odd theta function. -/
theorem IsAbelMap.exp_integral_kernel (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ)
    (hγ' : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ s)) ≠ 0)
    (hδ' : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (δ t)) ≠ 0)
    (hγδ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ≠ δ t) :
    Complex.exp (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      formAlong (fun p => formAlong (K p) δ t) γ s) =
        thetaWithCharacteristic τ μ ν (abelLift η a γ 1 - abelLift η a δ 1) *
          thetaWithCharacteristic τ μ ν (abelLift η a γ 0 - abelLift η a δ 0) /
            (thetaWithCharacteristic τ μ ν (abelLift η a γ 1 - abelLift η a δ 0) *
              thetaWithCharacteristic τ μ ν (abelLift η a γ 0 - abelLift η a δ 1)) := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  set T := thetaWithCharacteristic τ μ ν
  set L : ℝ → ℝ → ℂ := fun t s => fderiv ℂ T (abelLift η a γ s - abelLift η a δ t)
    (fun k => formAlong (η k) γ s) / T (abelLift η a γ s - abelLift η a δ t)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T (abelLift η a γ s - abelLift η a δ t) ≠ 0 ∧
        HasDerivAt (fun t => L t s) (formAlong (fun p => formAlong (K p) δ t) γ s) t :=
    fun s hs t ht => ha.hasDerivAt_kernel h hK hodd hγ hδ (hγ' s hs) (hδ' t ht) (hγδ s hs t ht)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, formAlong (fun p => formAlong (K p) δ t) γ s =
      L 1 s - L 0 s := fun s hs => by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => L t s) (fun t ht => ?_) ?_
    · exact (key s hs t (by rwa [uIcc_of_le zero_le_one] at ht)).2
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
      exact (ContinuousAt.comp (f := fun t : ℝ => (s, t)) (continuousAt_formAlong_formAlong hK hγ hδ
        (hγδ s hs t ht)) (by fun_prop)).continuousWithinAt
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (L t) (Icc 0 1) := fun t ht =>
    continuousOn_logDeriv h hγ fun s hs => (key s hs t ht).1
  have h4 : ∀ t s, HasDerivAt (fun s => T (abelLift η a γ s - abelLift η a δ t))
      (fderiv ℂ T (abelLift η a γ s - abelLift η a δ t) fun k => formAlong (η k) γ s) s :=
    fun t s => ((differentiable_thetaWithCharacteristic hτ' μ ν _).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt s ((hasDerivAt_abelLift h.holomorphic a hγ s).sub_const _)
  have h5 := eq_mul_exp_integral (f := fun s => L 1 s - L 0 s) (G := fun s =>
    T (abelLift η a γ s - abelLift η a δ 1) / T (abelLift η a γ s - abelLift η a δ 0)) zero_le_one
      (fun s hs => ((h4 1 s).continuousAt.div (h4 0 s).continuousAt
        (key s hs 0 h0).1).continuousWithinAt)
      ((h3 1 h1).sub (h3 0 h0)) fun s hs => by
        have h6 := (key s (Ioo_subset_Icc_self hs) 1 h1).1
        have h7 := (key s (Ioo_subset_Icc_self hs) 0 h0).1
        refine ((h4 1 s).div (h4 0 s) h7).congr_deriv ?_
        simp only [L]
        field_simp
  rw [intervalIntegral.integral_congr fun s hs => h2 s (by rwa [uIcc_of_le zero_le_one] at hs)]
  have h6 := (key 1 h1 0 h0).1
  have h7 := (key 0 h0 1 h1).1
  have h8 := (key 0 h0 0 h0).1
  rw [eq_div_iff (mul_ne_zero h6 h7)]
  rw [div_eq_iff h6] at h5
  rw [h5]
  field_simp

end TopologicalRecursion

end
