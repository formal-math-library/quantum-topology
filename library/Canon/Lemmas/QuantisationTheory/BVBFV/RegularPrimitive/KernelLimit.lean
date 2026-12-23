/-
Limits of pairings through kernels with logarithmic corners.
-/
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.SmoothKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Renumbering

/-!
# Limits under the operator

The pairing through a kernel with logarithmic corners is, up to a non-zero constant, an
absolutely convergent integral over pairs of distinct points.  So multiplying the kernel by
bounded functions that converge at distinct points passes to the limit.  A function of one of
the two points moves to the form there.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.tendsto_pairValue`: **the limit of the pairings.**
* `QuantisationTheory.BVBFV.RegularPrimitive.pairValue_fun_smul_left`,
  `QuantisationTheory.BVBFV.RegularPrimitive.pairValue_fun_smul_right`
-/

open Module Set Function MeasureTheory Filter Manifold
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm PowerVector wedgeForm wedgeValue ConfigurationVector
  configurationIntegral IsConfigurationIntegrable configurationIntegrand configurationTarget)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n d p q r : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oN : Manifold.Orientation (𝓡 n) N)

/-- The product with one form at the only point, as an integral. -/
theorem configurationIntegral_tupleIntegrand_one (h : p + r = n)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β)
    {f : (Fin 1 → N) → PowerVector n 1 [⋀^Fin r]→L[ℝ] ℝ}
    (hf : IsSmoothForm (𝓡 n) fun y : N => show TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ from
      (f fun _ => y).compContinuousLinearMap
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _)) :
    configurationIntegral (emptyOrientation n) oN
        (tupleIntegrand (q := fun _ => p) (fun _ => β) f : (Fin 0 → Empty) → _) =
      (formPairing oN β (fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
        (f fun _ => y).compContinuousLinearMap
          (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _)) : ℂ) := by
  set g : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ := fun y =>
    show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from (f fun _ => y).compContinuousLinearMap
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _) with hg
  refine Eq.trans ?_ (configurationIntegral_onlyPoint (emptyOrientation n) oN (0 : Fin 1) rfl h
    (WedgeAlgebra.isSmoothForm_wedgeForms hβ hf).continuousInCharts)
  refine congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal ?_)
  have hy : f y = (show EuclideanSpace ℝ (Fin n) [⋀^Fin r]→L[ℝ] ℝ from
      g (y 0)).compContinuousLinearMap
      (ContinuousLinearMap.proj (φ := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n)) 0) := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hy' : (fun _ => y 0) = y := funext fun i => congrArg y (Subsingleton.elim _ _)
    show f y v = f (fun _ => y 0) fun i _ => v i 0
    rw [hy']
    exact congrArg (f y) (funext fun i => funext fun j => congrArg (v i) (Subsingleton.elim _ _))
  simp only [tupleFactors, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  rw [hy]
  erw [_root_.BVBFV.wedgeValue_oneEntry _ _ (show p + r = 0 * (n + 1) + 1 * n by omega)]
  rfl

/-- The integrand of the pairing through a kernel. -/
def pairIntegrand (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ) (r : ℕ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    (Fin 0 → Empty) → (Fin (1 + 1) → N) →
      (Fin (0 * (n + 1) + (1 + 1) * n) → ConfigurationVector n 0 (1 + 1)) → ℂ :=
  frontIntegrand (lastPointList (kernelProduct γ α r)) fun _ : Fin 1 => β

variable {γ δ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}

/-- The integrand of the pairing converges absolutely. -/
theorem isConfigurationIntegrable_frontIntegrand_kernelProduct (hγ : IsLogForm γ)
    (hα : IsSmoothForm (𝓡 n) α) (r : ℕ) {p' : Fin 1 → ℕ}
    {φ : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (p' a)]→L[ℝ] ℝ}
    (hφ : ∀ a, IsSmoothForm (𝓡 n) (φ a)) :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (frontIntegrand (lastPointList (kernelProduct γ α r)) φ) := by
  convert isConfigurationIntegrable_wedgeValue oN ((List.ofFn fun a =>
    (⟨p' a, pointForm (Fin.castAdd 1 a) (φ a)⟩ : Σ e, (Fin (1 + 1) → N) →
      PowerVector n (1 + 1) [⋀^Fin e]→L[ℝ] ℝ)) ++ [⟨r + n, kernelProduct γ α r⟩]) (fun a ha => ?_)
    using 1
  · funext x y w
    refine congrArg Complex.ofReal ?_
    show _ = wedgeValue _ (⇑(ContinuousLinearMap.snd ℝ _ _) ∘ w)
    rw [← _root_.BVBFV.wedgeValue_map_comp, List.map_append, List.map_append, List.map_ofFn,
      List.map_ofFn]
    rfl
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
      exact isLogForm_pointForm _ (hφ b)
    · obtain rfl := List.mem_singleton.1 ha
      exact isLogForm_kernelProduct hγ hα r

/-- **The pairing through a kernel as an integral over pairs.** -/
theorem configurationIntegral_pairIntegrand (hγ : IsLogForm γ) (hβ : IsSmoothForm (𝓡 n) β)
    (hα : IsSmoothForm (𝓡 n) α) (h : p + r = n) :
    configurationIntegral (emptyOrientation n) oN (pairIntegrand γ r β α) =
      (frameConstant n 1 0 1 : ℂ) * (formPairing oN β (kernelValue oN γ r α) : ℂ) := by
  have hR : ∀ (p' : Fin 1 → ℕ)
      (φ : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (p' a)]→L[ℝ] ℝ),
      (∀ a, IsSmoothForm (𝓡 n) (φ a)) → IsConfigurationIntegrable (emptyOrientation n) oN
        (frontIntegrand (lastPointList (kernelProduct γ α r)) φ) := fun _ _ hφ =>
    isConfigurationIntegrable_frontIntegrand_kernelProduct oN hγ hα r hφ
  rw [pairIntegrand, (configurationIntegral_frontIntegrand (M' := Empty) (D := r)
    (emptyOrientation n) hR (fun _ => hβ) (by simp; omega)).2]
  refine congrArg (_ * ·) ?_
  refine ((_root_.BVBFV.configurationIntegral_congr (F' := tupleIntegrand (q := fun _ => p)
    (fun _ => β) (lastPointIntegral oN (kernelProduct γ α r)))
    fun x y _ hy _ w => ?_).2).trans (configurationIntegral_tupleIntegrand_one oN h hβ
      (isSmoothForm_kernelValue oN hγ hα r))
  simp only [tupleIntegrand]
  rw [fibreForm_eq_lastPointIntegral oN _ hy]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A function of the two points times the kernel multiplies the product. -/
theorem kernelProduct_fun_smul (a : (Fin 2 → N) → ℝ) (y : Fin 2 → N) (r : ℕ) :
    kernelProduct (fun z => a z • γ z) α r y = a y • kernelProduct γ α r y := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [kernelProduct, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    _root_.BVBFV.wedgeForm_apply]
  exact _root_.BVBFV.wedgeValue_smul [] [⟨q, pointForm (1 : Fin 2) α y⟩] (a y) (γ y) v

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The same, for the integrand of the pairing. -/
theorem pairIntegrand_fun_smul (a : (Fin 2 → N) → ℝ) (r : ℕ) :
    pairIntegrand (fun z => a z • γ z) r β α =
      fun x y w => (a y : ℂ) * pairIntegrand γ r β α x y w := by
  funext x y w
  simp only [pairIntegrand, frontIntegrand, lastPointList, ← Complex.ofReal_mul,
    kernelProduct_fun_smul]
  refine congrArg Complex.ofReal ?_
  exact _root_.BVBFV.wedgeValue_smul _ [] (a y)
    ((kernelProduct γ α r y).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)) w

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- Outside the matching degree the product vanishes. -/
theorem kernelProduct_of_degree_ne (h : d + q ≠ r + n) :
    kernelProduct γ α r = fun _ => 0 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [kernelProduct, _root_.BVBFV.wedgeForm_apply, _root_.BVBFV.wedgeValue_of_degreeSum_ne]
  · rfl
  · simpa [_root_.BVBFV.degreeSum] using h

/-- **Bounded convergence of kernels.** -/
theorem tendsto_pairValue (hγ : IsLogForm γ) (hβ : IsSmoothForm (𝓡 n) β)
    (hα : IsSmoothForm (𝓡 n) α) (a : ℕ → N × N → ℝ) (a' : N × N → ℝ)
    (ha : ∀ k, ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (a k))
    (ha' : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ a') (C : ℝ) (hC : ∀ k x, |a k x| ≤ C)
    (hlim : ∀ x : N × N, x.1 ≠ x.2 → Tendsto (fun k => a k x) atTop (𝓝 (a' x))) :
    Tendsto (fun k => pairValue oN (fun y => a k (y 0, y 1) • γ y) β α) atTop
      (𝓝 (pairValue oN (fun y => a' (y 0, y 1) • γ y) β α)) := by
  by_cases hp : p + (d + q - n) = n
  swap
  · simp only [pairValue, formPairing_of_degree_ne oN hp]
    exact tendsto_const_nhds
  by_cases hd : d + q = d + q - n + n
  swap
  · have hz : ∀ γ' : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ,
        kernelProduct γ' α (d + q - n) = fun _ => 0 := fun γ' => kernelProduct_of_degree_ne hd
    have he : ∀ γ' : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ,
        pairValue oN γ' β α = pairValue oN (fun _ => 0) β α := fun γ' => by
      refine congrArg (formPairing oN β) (funext fun x => ?_)
      rw [kernelValue, kernelValue, hz, hz]
    simp only [fun k => he (fun y => a k (y 0, y 1) • γ y),
      he (fun y => a' (y 0, y 1) • γ y)]
    exact tendsto_const_nhds
  set r := d + q - n
  have hlogs : ∀ k, IsLogForm fun y => a k (y 0, y 1) • γ y := fun k =>
    isLogForm_pairFun_smul hγ (ha k)
  have hc : (frameConstant n 1 0 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (frameConstant_ne_zero _ _ _ _)
  have hval : ∀ b : N × N → ℝ, IsLogForm (fun y => b (y 0, y 1) • γ y) →
      (pairValue oN (fun y => b (y 0, y 1) • γ y) β α : ℂ) = (frameConstant n 1 0 1 : ℂ)⁻¹ *
        configurationIntegral (emptyOrientation n) oN
          (fun x y w => (b (y 0, y 1) : ℂ) * pairIntegrand γ r β α x y w) := fun b hb => by
    rw [← pairIntegrand_fun_smul, configurationIntegral_pairIntegrand oN hb hβ hα hp,
      inv_mul_cancel_left₀ hc]
    rfl
  have h : Tendsto (fun k => (pairValue oN (fun y => a k (y 0, y 1) • γ y) β α : ℂ)) atTop
      (𝓝 (pairValue oN (fun y => a' (y 0, y 1) • γ y) β α : ℂ)) := by
    rw [hval a' (isLogForm_pairFun_smul hγ ha')]
    simp only [fun k => hval (a k) (hlogs k)]
    exact (_root_.BVBFV.tendsto_configurationIntegral_mul (l := atTop)
      (isConfigurationIntegrable_frontIntegrand_kernelProduct oN hγ hα r fun _ => hβ)
      (χ := fun k z => a k (z.2 0, z.2 1)) (χ₀ := fun z => a' (z.2 0, z.2 1))
      (.of_forall fun k => (ha k).continuous.comp (by fun_prop)) (.of_forall fun k z => hC k _)
      fun _ y _ hy _ => hlim _ fun he => absurd (hy he) Fin.zero_ne_one).const_mul _
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

/-- The operator is linear in the kernel. -/
theorem kernelValue_add_smul_kernel (hγ : IsLogForm γ) (hδ : IsLogForm δ)
    (hα : IsSmoothForm (𝓡 n) α) (c : ℝ) (r : ℕ) :
    kernelValue oN (γ + c • δ) r α = kernelValue oN γ r α + c • kernelValue oN δ r α := by
  funext y
  set F : Fin 2 → (Fin 2 → N) → PowerVector n 2 [⋀^Fin (r + n)]→L[ℝ] ℝ :=
    ![kernelProduct γ α r, c • kernelProduct δ α r]
  have hF : ∀ i, IsLogForm (F i) := Fin.forall_fin_two.2
    ⟨isLogForm_kernelProduct hγ hα r, (isLogForm_kernelProduct hδ hα r).smul c⟩
  obtain ⟨-, h⟩ := lastPointIntegral_eq_sum oN Finset.univ F
    (γ := kernelProduct (γ + c • δ) α r) (fun z _ => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one,
        ContinuousAlternatingMap.add_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, kernelProduct, _root_.BVBFV.wedgeForm_apply]
      refine (_root_.BVBFV.wedgeValue_add [] [⟨q, pointForm (1 : Fin 2) α z⟩] (γ z) (c • δ z)
        v).trans ?_
      exact congrArg₂ (· + ·) rfl
        (_root_.BVBFV.wedgeValue_smul [] [⟨q, pointForm (1 : Fin 2) α z⟩] c (δ z) v))
    (y := fun _ : Fin 1 => y) (injective_of_subsingleton _)
    fun i _ => integrableOn_lastPointDensity oN (hF i) (injective_of_subsingleton _)
  simp only [Fin.sum_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one,
    lastPointIntegral_smul oN c (kernelProduct δ α r)] at h
  show ((lastPointIntegral oN (kernelProduct (γ + c • δ) α r) fun _ => y).compContinuousLinearMap _)
    = _
  rw [h]
  rfl

/-- The pairing is linear in the kernel. -/
theorem pairValue_add_smul_kernel (hγ : IsLogForm γ) (hδ : IsLogForm δ)
    (hβ : IsSmoothForm (𝓡 n) β) (hα : IsSmoothForm (𝓡 n) α) (c : ℝ) :
    pairValue oN (γ + c • δ) β α = pairValue oN γ β α + c * pairValue oN δ β α := by
  rw [pairValue, kernelValue_add_smul_kernel oN hγ hδ hα c,
    formPairing_add_smul oN hβ (isSmoothForm_kernelValue oN hγ hα _)
      (isSmoothForm_kernelValue oN hδ hα _)]
  rfl

/-- A function of the first point comes out of the operator. -/
theorem kernelValue_fun_fst_smul (f : N → ℝ) (r : ℕ)
    (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    kernelValue oN (fun y => f (y 0) • γ y) r α = fun x => f x • kernelValue oN γ r α x := by
  funext x
  have hden : lastPointDensity oN (kernelProduct (fun y => f (y 0) • γ y) α r)
      (fun _ : Fin 1 => x) =
      lastPointDensity oN (f x • kernelProduct γ α r) (fun _ : Fin 1 => x) := by
    funext z
    simp only [lastPointDensity, kernelProduct_fun_smul, Pi.smul_apply]
    congr
  have h : lastPointIntegral oN (kernelProduct (fun y => f (y 0) • γ y) α r)
      (fun _ : Fin 1 => x) =
      f x • lastPointIntegral oN (kernelProduct γ α r) (fun _ : Fin 1 => x) := by
    rw [← lastPointIntegral_smul]
    simp only [lastPointIntegral, hden]
  show ((lastPointIntegral oN (kernelProduct (fun y => f (y 0) • γ y) α r)
    fun _ : Fin 1 => x).compContinuousLinearMap _) = _
  rw [h]
  rfl

/-- A function of the second point goes to the form there. -/
theorem kernelValue_fun_snd_smul (f : N → ℝ) (r : ℕ)
    (γ : (Fin 2 → N) → PowerVector n 2 [⋀^Fin d]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    kernelValue oN (fun y => f (y 1) • γ y) r α = kernelValue oN γ r fun x => f x • α x := by
  have h : kernelProduct (fun y => f (y 1) • γ y) α r =
      kernelProduct γ (fun x => f x • α x) r := by
    funext y
    rw [kernelProduct_fun_smul (fun y => f (y 1))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [kernelProduct, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      _root_.BVBFV.wedgeForm_apply]
    exact (_root_.BVBFV.wedgeValue_smul [⟨d, γ y⟩] [] (f (y 1))
      (pointForm (1 : Fin 2) α y) v).symm
  funext x
  rw [kernelValue, kernelValue, h]

/-- **A function times the first form**, moved to the kernel. -/
theorem pairValue_fun_smul_left (f : N → ℝ) :
    pairValue oN γ (fun x => f x • β x) α = pairValue oN (fun y => f (y 0) • γ y) β α := by
  rw [pairValue, pairValue, kernelValue_fun_fst_smul]
  refine congrArg (Manifold.integral (𝓡 n) oN) (funext fun x => ?_)
  exact (WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) _ _ _).trans
    (WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) _ _ _).symm

/-- **A function times the second form**, moved to the kernel. -/
theorem pairValue_fun_smul_right (f : N → ℝ) :
    pairValue oN γ β (fun x => f x • α x) = pairValue oN (fun y => f (y 1) • γ y) β α := by
  rw [pairValue, pairValue, kernelValue_fun_snd_smul]

end QuantisationTheory.BVBFV.RegularPrimitive

end
