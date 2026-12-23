/-
The Bergman kernel as a form in two points, and its pull-back along a flow.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.Supplements.RamifiedRoot.PolarForm
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The pull-back of the Bergman kernel

Off the diagonal the Bergman kernel is holomorphic in both points together.  If the two points move,
its pull-back changes by the sum of two Lie derivatives, one for each point.

## Main results

* `RefinedNotions.TopologicalRecursion.analyticAt_bergmanCoeff`: the kernel is holomorphic.
* `RefinedNotions.TopologicalRecursion.hasDerivAt_pullBack`: the derivative of the pull-back.
-/

noncomputable section

open Filter Supplements Supplements.RamifiedRoot StableMappingClass.Moduli TopologicalRecursion
open FurtherTheory.RiemannRelations
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ × ℂ → F} {f' : ℂ × ℂ →L[ℂ] F}
  {a b : ℂ}

/-- The derivative in the first variable. -/
theorem hasDerivAt_fst (h : HasFDerivAt f f' (a, b)) :
    HasDerivAt (fun z => f (z, b)) (f' (1, 0)) a :=
  h.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))

/-- The derivative in the second variable. -/
theorem hasDerivAt_snd (h : HasFDerivAt f f' (a, b)) :
    HasDerivAt (fun z => f (a, z)) (f' (0, 1)) b :=
  h.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))

/-- The mixed derivatives of a holomorphic function of two variables. -/
theorem hasDerivAt_deriv {φ : ℂ × ℂ → ℂ} (hφ : AnalyticAt ℂ φ (0, a)) :
    HasDerivAt (fun t => deriv (fun z => φ (t, z)) a)
        (deriv (fun z => deriv (fun t => φ (t, z)) 0) a) 0 ∧
      DifferentiableAt ℂ (fun z => deriv (fun t => φ (t, z)) 0) a := by
  have h1 := hφ.eventually_analyticAt
  have h2 : (fun t => deriv (fun z => φ (t, z)) a) =ᶠ[𝓝 0] fun t => fderiv ℂ φ (t, a) (0, 1) :=
    ((show ContinuousAt (fun t : ℂ => (t, a)) 0 by fun_prop).eventually h1).mono fun t ht =>
      (hasDerivAt_snd ht.differentiableAt.hasFDerivAt).deriv
  have h3 : (fun z => deriv (fun t => φ (t, z)) 0) =ᶠ[𝓝 a] fun z => fderiv ℂ φ (0, z) (1, 0) :=
    ((show ContinuousAt (fun z : ℂ => ((0 : ℂ), z)) a by fun_prop).eventually h1).mono fun z hz =>
      (hasDerivAt_fst hz.differentiableAt.hasFDerivAt).deriv
  have h4 := hφ.fderiv.differentiableAt.hasFDerivAt
  have h5 : HasDerivAt (fun t => fderiv ℂ φ (t, a) (0, 1))
      (fderiv ℂ (fderiv ℂ φ) (0, a) (1, 0) (0, 1)) 0 :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hasDerivAt_fst h4)
  have h6 : HasDerivAt (fun z => fderiv ℂ φ (0, z) (1, 0))
      (fderiv ℂ (fderiv ℂ φ) (0, a) (0, 1) (1, 0)) a :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).hasFDerivAt.comp_hasDerivAt a
      (hasDerivAt_snd h4)
  have h7 := (hφ.contDiffAt.isSymmSndFDerivAt (n := ⊤) (by simp)).eq (1, 0) (0, 1)
  rw [h3.deriv_eq, h6.deriv, ← h7]
  exact ⟨h5.congr_of_eventuallyEq h2, h6.differentiableAt.congr_of_eventuallyEq h3⟩

/-- **The Lie derivative of a form in two points.**  The points move along `φ` and `ψ`, which are
the identity at the time `0`. -/
theorem hasDerivAt_pullBack {E φ ψ : ℂ × ℂ → ℂ} (hE : AnalyticAt ℂ E (a, b))
    (hφ : AnalyticAt ℂ φ (0, a)) (hφ0 : ∀ᶠ z in 𝓝 a, φ (0, z) = z)
    (hψ : AnalyticAt ℂ ψ (0, b)) (hψ0 : ∀ᶠ z in 𝓝 b, ψ (0, z) = z) :
    HasDerivAt (fun t => E (φ (t, a), ψ (t, b)) * deriv (fun z => φ (t, z)) a *
        deriv (fun z => ψ (t, z)) b)
      (deriv (fun z => deriv (fun t => φ (t, z)) 0 * E (z, b)) a +
        deriv (fun z => deriv (fun t => ψ (t, z)) 0 * E (a, z)) b) 0 := by
  obtain ⟨h1, h1'⟩ := hasDerivAt_deriv hφ
  obtain ⟨h2, h2'⟩ := hasDerivAt_deriv hψ
  have ha : φ (0, a) = a := hφ0.self_of_nhds
  have hb : ψ (0, b) = b := hψ0.self_of_nhds
  have h3 : deriv (fun z => φ (0, z)) a = 1 := (EventuallyEq.deriv_eq hφ0).trans (deriv_id a)
  have h4 : deriv (fun z => ψ (0, z)) b = 1 := (EventuallyEq.deriv_eq hψ0).trans (deriv_id b)
  have h5 := (hasDerivAt_fst hφ.differentiableAt.hasFDerivAt).differentiableAt.hasDerivAt
  have h6 := (hasDerivAt_fst hψ.differentiableAt.hasFDerivAt).differentiableAt.hasDerivAt
  have h7 : HasFDerivAt E (fderiv ℂ E (a, b)) (φ (0, a), ψ (0, b)) := by
    rw [ha, hb]
    exact hE.differentiableAt.hasFDerivAt
  have h8 := hasDerivAt_fst hE.differentiableAt.hasFDerivAt
  have h9 := hasDerivAt_snd hE.differentiableAt.hasFDerivAt
  refine (((h7.comp_hasDerivAt (0 : ℂ) (HasDerivAt.prodMk h5 h6)).fun_mul h1).fun_mul
    h2).congr_deriv ?_
  rw [(h1'.hasDerivAt.fun_mul h8).deriv, (h2'.hasDerivAt.fun_mul h9).deriv]
  have h10 : ∀ u v : ℂ, fderiv ℂ E (a, b) (u, v) =
      u * fderiv ℂ E (a, b) (1, 0) + v * fderiv ℂ E (a, b) (0, 1) := fun u v => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  simp only [h3, h4, ha, hb]
  rw [h10 (deriv _ 0)]
  ring

end Derivatives

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}

/-- **Off the diagonal the Bergman kernel is holomorphic** in both points together. -/
theorem analyticAt_bergmanCoeff (S : EynardOrantin.SpectralCurve x ℓ A B d) {p q : X} (h : p ≠ q) :
    AnalyticAt ℂ (fun y : ℂ × ℂ => chartCoeff (fun r => chartCoeff (S.bergman r) q y.2) p y.1)
      (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) := by
  have hK := S.isNormalised
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation h
  have hU' := (chartAt ℂ p).isOpen_inter_preimage_symm hU
  have hV' := (chartAt ℂ q).isOpen_inter_preimage_symm hV
  have hp : chartAt ℂ p p ∈ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' U :=
    ⟨mem_chart_target ℂ p, by rwa [Set.mem_preimage, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]⟩
  have hq : chartAt ℂ q q ∈ (chartAt ℂ q).target ∩ (chartAt ℂ q).symm ⁻¹' V :=
    ⟨mem_chart_target ℂ q, by rwa [Set.mem_preimage, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]⟩
  have h1 := SeveralVariables.differentiableOn_uncurry
    (f := kernelCoeff S.bergman (chartMem p) (chartMem q)) hU' hV'
    (fun w hw z hz => (differentiableAt_kernelCoeff hK hz.1 hw.1
      (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt) fun z hz w hw => by
        rw [funext fun w => kernelCoeff_comm hK.symm (chartMem p) (chartMem q) z w]
        exact (differentiableAt_kernelCoeff hK hw.1 hz.1
          (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt
  refine (analyticOnNhd_of_differentiableOn (hU'.prod hV') h1 _ ⟨hp, hq⟩).congr ?_
  filter_upwards [(hU'.prod hV').mem_nhds ⟨hp, hq⟩] with y hy
  rw [Function.uncurry, kernelCoeff, formOf_eq_chartCoeff _ hy.1.1]
  exact congrArg (fun η => chartCoeff η p y.1) (funext fun r => formOf_eq_chartCoeff _ hy.2.1)

end RefinedNotions.TopologicalRecursion

end
