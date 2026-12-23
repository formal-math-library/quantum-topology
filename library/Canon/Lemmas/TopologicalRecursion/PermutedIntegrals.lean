/-
Integrals of the forms of the topological recursion over several paths, in any order.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.TopologicalRecursion.FormSymmetry

/-!
# The order of integration

## Main results

* `TopologicalRecursion.iteratedFinitePart_comp_perm`,
  `TopologicalRecursion.iteratedIntegral_comp_perm`: the order of the paths does not matter.
-/

noncomputable section

open Filter Set FurtherTheory MeasureTheory Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {h n : ℕ} {γ : Fin n → ℝ → X}

/-- The order of the paths does not matter for the finite parts of the integrals of a form. -/
theorem iteratedFinitePart_comp_perm (hn : 2 < 2 * h + n) {z : ℝ → ℂ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (h1 : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, γ i s ∉ S.ramification)
    (h2 : ∀ i, ∀ φ ∈ polarForms S, ∃ c, HasFinitePart z (formAlong φ (γ i)) c)
    (π : Equiv.Perm (Fin n)) :
    iteratedFinitePart z n (γ ∘ π) (S.form h n) = iteratedFinitePart z n γ (S.form h n) := by
  obtain ⟨v, hv, h3⟩ := exists_form_eq S hn
  obtain ⟨N, k, φ, hφ, h4⟩ := exists_eq_sum_of_mem_productSpan hv
  choose c hc using fun a i => h2 i (φ a i) (hφ a i)
  have h5 (q : Fin n → X) (hq : ∀ i, q i ∈ γ i '' Ioc 0 1) :
      S.form h n q = ∑ a, k a * ∏ i, φ a i (q i) := by
    rw [h3 q fun i => ?_, h4]
    obtain ⟨t, ht, h5⟩ := hq i
    exact h5 ▸ h1 i t ht
  have h6 (q : Fin n → X) (hq : ∀ i, q i ∈ (γ ∘ π) i '' Ioc 0 1) :
      S.form h n q = ∑ a, k a * ∏ i, φ a (π i) (q i) := by
    have h7 (i) : (q ∘ π.symm) i ∈ γ i '' Ioc 0 1 := by simpa using hq (π.symm i)
    have h8 (i) : (q ∘ π.symm) i ∉ S.ramification := by
      obtain ⟨t, ht, h5⟩ := h7 i
      exact h5 ▸ h1 i t ht
    have h9 := form_comp_perm S hn π h8
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h9
    rw [h9, h5 _ h7]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    simpa using (Equiv.prod_comp π fun i => φ a i ((q ∘ π.symm) i)).symm
  rw [iteratedFinitePart_eq hz h5 hc, iteratedFinitePart_eq hz h6 fun a i => hc a (π i)]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (Equiv.prod_comp π _)

/-- The order of the paths does not matter for the integrals of a form. -/
theorem iteratedIntegral_comp_perm (hn : 2 < 2 * h + n)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ i))
    (h1 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ i s ∉ S.ramification) (π : Equiv.Perm (Fin n)) :
    iteratedIntegral n (γ ∘ π) (S.form h n) = iteratedIntegral n γ (S.form h n) := by
  have hz : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        simpa using hs.ne'⟩
  rw [← iteratedFinitePart_form S hz hn hγ h1,
    ← iteratedFinitePart_form S hz hn (γ := γ ∘ π) (fun i => hγ (π i)) fun i => h1 (π i)]
  exact iteratedFinitePart_comp_perm hn hz (fun i s hs => h1 i s (Ioc_subset_Icc_self hs))
    (fun i φ hφ => ⟨_, hasFinitePart_of_intervalIntegrable hz
      (intervalIntegrable_polarForms S (hγ i) (h1 i) hφ)⟩) π

end TopologicalRecursion

end
