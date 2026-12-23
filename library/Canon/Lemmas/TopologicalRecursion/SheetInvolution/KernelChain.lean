/-
Chain integrals of the Bergman kernel under an involution that acts as `-1`.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.CutKernel
import Canon.Lemmas.TopologicalRecursion.PrimeForm.KernelPrimitive
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Pullback

/-!
# Chain integrals of the Bergman kernel

An involution that acts as `-1` on the holomorphic forms acts so on the homology.  So the integral
of the Bergman kernel over a path and the image of the path depends on the end points only.

## Main result

* `TopologicalRecursion.exists_primitive_bergman_chain`.
-/

noncomputable section

open Filter Set
open FurtherTheory.RiemannRelations (formOf_self formOf_eq_chartCoeff contDiffAt_chart)
open scoped Topology Manifold ContDiff ComplexConjugate

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : X → X} {K : X → X → ℂ} {s : X} {v : X → ℂ}

/-- The derivative of the primitive of the Bergman kernel along a path. -/
theorem hasDerivAt_comp_path (h : IsPeriodData A B η τ)
    (hv : ∀ (y : X) (H : Fin g → ℂ → ℂ), ∀ z ∈ (chartAt ℂ y).target, (chartAt ℂ y).symm z ≠ s →
      (∀ k, HasDerivAt (H k) (chartCoeff (η k) y z) z) →
        HasDerivAt (fun w => v ((chartAt ℂ y).symm w) +
          latticeForm τ (fun k => η k s) fun k => H k w) (chartCoeff (K s) y z) z)
    {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) {t : ℝ} (ht : c t ≠ s) :
    HasDerivAt (fun r => v (c r)) (formAlong (K s) c t -
      latticeForm τ (fun k => η k s) fun k => formAlong (η k) c t) t := by
  have h0 : (chartAt ℂ (c t)).symm (chartAt ℂ (c t) (c t)) = c t :=
    (chartAt ℂ (c t)).left_inv (mem_chart_source ℂ (c t))
  have hη : ∀ φ : X → ℂ, chartCoeff φ (c t) (chartAt ℂ (c t) (c t)) = φ (c t) := fun φ => by
    rw [← formOf_eq_chartCoeff φ (mem_chart_target ℂ (c t)), formOf_self]
  have h1 : HasDerivAt (fun r => chartAt ℂ (c t) (c r)) (velocity c t) t :=
    ((contDiffAt_chart hc t).differentiableAt one_ne_zero).hasDerivAt
  have h2 := (hv (c t) (fun k w => η k (c t) * w) _ (mem_chart_target ℂ (c t)) (h0.symm ▸ ht)
    fun k => by simpa [hη] using (hasDerivAt_id _).const_mul (η k (c t))).comp t h1
  have h3 : HasDerivAt (fun r => latticeForm τ (fun k => η k s)
      fun k => η k (c t) * chartAt ℂ (c t) (c r))
      (latticeForm τ (fun k => η k s) fun k => formAlong (η k) c t) t := by
    simp only [latticeForm_eq_sum h]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    exact (h1.const_mul (η k (c t))).sub (h1.const_mul (η k (c t))).star
  rw [hη] at h2
  refine (h2.sub h3).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.eventually
    ((chartAt ℂ (c t)).open_source.mem_nhds (mem_chart_source ℂ (c t)))] with r hr
  simp [(chartAt ℂ (c t)).left_inv hr]

/-- **Chain integrals of the Bergman kernel** with one point fixed: over a path and its image under
an involution that acts as `-1` the integral depends on the end points only. -/
theorem exists_primitive_bergman_chain (hη : IsPeriodData A B η τ)
    (hK : IsNormalised hη.isMarking K) (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ) (hση : ActsAsNeg η σ)
    (s : X) : ∃ V : X → ℂ, ∀ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c →
      (∀ t ∈ Icc (0 : ℝ) 1, c t ≠ s ∧ σ (c t) ≠ s) →
        integralAlong (K s) c + integralAlong (K s) (σ ∘ c) = V (c 1) - V (c 0) := by
  obtain ⟨v, hv, -⟩ := exists_primitive_bergman hη hK s
  refine ⟨fun p => v p + v (σ p), fun c hc h => ?_⟩
  have hσc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ c) :=
    ((Supplements.RamifiedRoot.contMDiff_real hσ).of_le le_top).comp hc
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => v (c r) + v (σ (c r)))
      (formAlong (K s) c t + formAlong (K s) (σ ∘ c) t) t := fun t ht => by
    have h2 := (hasDerivAt_comp_path hη hv hc (h t ht).1).add
      (hasDerivAt_comp_path hη hv hσc (t := t) (h t ht).2)
    have h3 : ∀ k, formAlong (η k) (σ ∘ c) t = -formAlong (η k) c t := fun k => by
      rw [formAlong_comp_map hσ (η k) hc.continuous.continuousAt
        ((contDiffAt_chart hc t).differentiableAt one_ne_zero), hση.pullForm_eq_neg hη hσ k]
      simp [formAlong]
    have h4 : latticeForm τ (fun k => η k s) (fun k => formAlong (η k) (σ ∘ c) t) =
        -latticeForm τ (fun k => η k s) fun k => formAlong (η k) c t := by
      rw [latticeForm_eq_sum hη, latticeForm_eq_sum hη, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h3, map_neg]
      ring
    refine h2.congr_deriv ?_
    rw [h4]
    ring
  have h4 : ∀ {c : ℝ → X}, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c → (∀ t ∈ Icc (0 : ℝ) 1, c t ≠ s) →
      IntervalIntegrable (formAlong (K s) c) MeasureTheory.volume 0 1 := fun hc h =>
    (Supplements.RamifiedRoot.continuousOn_formAlong hc fun t ht =>
      hK.analyticAt _ _ (h t (by simpa using ht))).intervalIntegrable
  have h5 := h4 hc fun t ht => (h t ht).1
  have h6 := h4 hσc fun t ht => (h t ht).2
  exact (intervalIntegral.integral_add h5 h6).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h1 t (by simpa using ht))
      (h5.add h6))

end TopologicalRecursion

end
