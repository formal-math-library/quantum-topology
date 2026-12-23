/-
The series of the integrals of the topological recursion over a chain.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.EvenForm
import Canon.Lemmas.TopologicalRecursion.Symmetry.FormNumbers

/-!
# Chains and the series of the integrals

The forms of the recursion are sums of products of one-forms, so that the exponential of the series
of their integrals over a chain depends only on the integrals of these one-forms.

## Main results

* `TopologicalRecursion.finitePartSeries_congr`: chains with the same finite parts.
* `TopologicalRecursion.finitePartSeries_eq_chainSeries_half`: the chain from a ramification point
  and half of a chain that meets none.
-/

noncomputable section

open Filter Set FurtherTheory Supplements.RamifiedRoot
open TopologicalRecursion.Symmetry
open scoped Topology Manifold

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B) {z : ℝ → ℂ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The finite parts of the integrals of a form over a chain. -/
theorem sum_iteratedFinitePart_form (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {h n : ℕ}
    (hn : 2 < 2 * h + n) (w : ι → ℂ) {γ : ι → ℝ → X}
    (hγ : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ j t ∉ S.ramification) {c : S.ramification × ℕ → ι → ℂ}
    (hc : ∀ i j, HasFinitePart z (formAlong (evenForm S i) (γ j)) (c i j)) :
    ∑ e : Fin n → ι, (∏ l, w (e l)) * iteratedFinitePart z n (γ ∘ e) (S.form h n) =
      ∑ i : Fin n → S.ramification × Fin (3 * h + n),
        number (kernelSeries S) (regularCoeff S) h n (index ∘ i) *
          ∏ l, ∑ j, w j * c (index (i l)) j := by
  have h1 (e : Fin n → ι) : iteratedFinitePart z n (γ ∘ e) (S.form h n) =
      ∑ i : Fin n → S.ramification × Fin (3 * h + n),
        number (kernelSeries S) (regularCoeff S) h n (index ∘ i) *
          ∏ l, c (index (i l)) (e l) :=
    iteratedFinitePart_eq hz (φ := fun i l => evenForm S (index (i l)))
      (k := fun i => number (kernelSeries S) (regularCoeff S) h n (index ∘ i))
      (c := fun i l => c (index (i l)) (e l)) (fun q hq => by
        refine form_eq_numberSum S hn le_rfl q fun l => ?_
        obtain ⟨t, ht, h2⟩ := hq l
        exact h2 ▸ hγ _ t ht) fun i l => hc _ _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm]

/-- **The series of a chain** depends only on the finite parts of the integrals of the one-forms of
the recursion. -/
theorem finitePartSeries_congr (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) {w : ι → ℂ} {w' : ι' → ℂ}
    {γ : ι → ℝ → X} {γ' : ι' → ℝ → X} (hγ : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ j t ∉ S.ramification)
    (hγ' : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ' j t ∉ S.ramification) {c : S.ramification × ℕ → ι → ℂ}
    {c' : S.ramification × ℕ → ι' → ℂ}
    (hc : ∀ i j, HasFinitePart z (formAlong (evenForm S i) (γ j)) (c i j))
    (hc' : ∀ i j, HasFinitePart z (formAlong (evenForm S i) (γ' j)) (c' i j))
    (h : ∀ i, ∑ j, w j * c i j = ∑ j, w' j * c' i j) :
    finitePartSeries S z w γ = finitePartSeries S z w' γ' := by
  rw [finitePartSeries, finitePartSeries]
  congr 3
  funext χ
  split_ifs with hχ
  · rfl
  · refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    rw [sum_iteratedFinitePart_form S hz (by omega) w hγ hc,
      sum_iteratedFinitePart_form S hz (by omega) w' hγ' hc']
    simp only [h]

/-- **The chain from a ramification point** has the series of half of a chain that meets no
ramification point if the one-forms have the same integrals over both. -/
theorem finitePartSeries_eq_chainSeries_half {σ : X → X} (hσ : IsInversion x ℓ σ) {γ δ : ℝ → X}
    (hB : ∀ i s, B i s ∉ S.ramification) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ)
    (hδS : ∀ s ∈ Icc (0 : ℝ) 1, δ s ∉ S.ramification)
    (hc : ∀ i, ∃ c₁ c₂, HasFinitePart z (formAlong (evenForm S i) γ) c₁ ∧
      HasFinitePart z (formAlong (evenForm S i) (σ ∘ γ)) c₂ ∧
        c₁ + c₂ = (integralAlong (evenForm S i) δ + integralAlong (evenForm S i) (σ ∘ δ)) / 2)
    (p : Fin g → ℂ) :
    finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) =
      chainSeries S (Sum.elim (fun _ => 1 / 2) p) (Sum.elim ![δ, σ ∘ δ] B) := by
  choose c₁ c₂ hc₁ hc₂ hc using hc
  have hz := (hc₁ (⟨γ 0, h0⟩, 0)).1
  have h2 : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (Sum.elim ![δ, σ ∘ δ] B i) := by
    rintro (i | i)
    · fin_cases i
      exacts [hδ, ((contMDiff_real hσ.contMDiff).of_le le_top).comp hδ]
    · exact (S.isMarking.contMDiff i).2
  have h3 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Sum.elim ![δ, σ ∘ δ] B i t ∉ S.ramification := by
    rintro (i | i) t ht
    · fin_cases i
      exacts [hδS t ht, fun h => hδS t ht ((involution_mem_ramification hσ).1 h)]
    · exact hB i t
  have h4 (i : S.ramification × ℕ) (j : Fin 2 ⊕ Fin g) :=
    hasFinitePart_of_intervalIntegrable hz (ContinuousOn.intervalIntegrable
      (continuousOn_evenForm S i (h2 j) (uIcc_of_le (zero_le_one' ℝ) ▸ h3 j)))
  rw [← finitePartSeries_eq_chainSeries S hz _ h2 h3]
  refine finitePartSeries_congr S hz ?_ (fun j t ht => h3 j t (Ioc_subset_Icc_self ht))
    (c := fun i => Sum.elim ![c₁ i, c₂ i] fun j => integralAlong (evenForm S i) (B j)) ?_ h4
      fun i => ?_
  · rintro (i | i) t ht
    · fin_cases i
      exacts [h1 t ht, fun h => h1 t ht ((involution_mem_ramification hσ).1 h)]
    · exact hB i t
  · rintro i (j | j)
    · fin_cases j
      exacts [hc₁ i, hc₂ i]
    · exact h4 i (.inr j)
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine congrArg₂ _ ?_ rfl
    rw [one_mul, one_mul, hc, add_div, div_eq_inv_mul, div_eq_inv_mul, one_div]
    rfl

end TopologicalRecursion

end
