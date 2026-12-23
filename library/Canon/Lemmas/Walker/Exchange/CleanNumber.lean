/-
The intersection number of the irreducible classes is constant while the reducible meetings are
clean.
-/
import Canon.Lemmas.Walker.Exchange.CompactNumber
import Canon.Lemmas.Walker.Stability.Compact

/-!
# The number of irreducible meetings while the reducible ones are clean

Let `f t` and `h t` be smooth families of injective maps from the representations of the free groups
`G₁` and `G₂` of rank `g` to those of a surface group `Γ`, which commute with conjugation.  While
the reducible meetings are clean, the intersection number of the two maps of irreducible classes
does not change.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_of_isCleanPair`
-/

open Matrix Set SU2Rep Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G G₁ G₂ κ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂] [Fintype κ]

/-- A smooth family of maps of representations at other times. -/
theorem smoothFamily_comp
    {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (γ : Γ) : ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧
        ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f (s t) σ γ).1 p q := by
  obtain ⟨k, δ, F, hF, h⟩ := hf γ
  exact ⟨k, δ, fun z => F (s z.1, z.2), hF.comp ((hs.comp contDiff_fst).prodMk contDiff_snd),
    fun t σ => h (s t) σ⟩

variable [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)]
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
  {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}

/-- **The number of irreducible meetings is constant while the reducible ones are clean.** -/
theorem compactIntersectionNumber_eq_of_isCleanPair {y : κ → Γ}
    {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : ℝ × irreducibleLocus G₂ → irreducibleLocus Γ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t τ, F (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h t τ γ).1 p q)
    (hfc : ∀ t g σ, f t (conj g σ) = conj g (f t σ))
    (hhc : ∀ t g τ, h t (conj g τ) = conj g (h t τ))
    (hfi : ∀ t, Injective (f t)) (hhi : ∀ t, Injective (h t))
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
    (hH : ∀ t τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H (t, ⟨RepSpace.mk τ, hτ⟩)).1 = RepSpace.mk (h t τ))
    (hy : Surjective (FreeGroup.lift y)) (b₁ : FreeGroupBasis (Fin g) G₁)
    (b₂ : FreeGroupBasis (Fin g) G₂) {t₀ t₁ : ℝ}
    (hc : ∀ t ∈ uIcc t₀ t₁, ∀ σ τ, f t σ = h t τ → ¬SU2Rep.IsIrreducible σ →
      IsCleanPair (f t) (h t) σ τ) :
    compactIntersectionNumber o₁ o₂ oS (fun a => F (t₀, a)) (fun b => H (t₀, b)) =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (t₁, a)) fun b => H (t₁, b) := by
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := Γ)
  -- it is enough to treat the interval from `0` to `1`
  wlog h01 : t₀ = 0 ∧ t₁ = 1 generalizing t₀ t₁ f h F H
  · let s : ℝ → ℝ := fun u => t₀ + u * (t₁ - t₀)
    have hs : ContDiff ℝ ∞ s := by fun_prop
    have hsm : ∀ u ∈ uIcc (0 : ℝ) 1, s u ∈ uIcc t₀ t₁ := fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      rw [← segment_eq_uIcc]
      exact ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, by ring, by simp only [s, smul_eq_mul]; ring⟩
    have h := this (f := fun t => f (s t)) (h := fun t => h (s t)) (F := fun z => F (s z.1, z.2))
      (H := fun z => H (s z.1, z.2)) (smoothFamily_comp hf hs) (smoothFamily_comp hh hs)
      (fun t => hfc _) (fun t => hhc _) (fun t => hfi _) (fun t => hhi _) (fun t => hF (s t))
      (fun t => hH (s t)) (fun t ht => hc _ (hsm t ht)) ⟨rfl, rfl⟩
    simpa [s] using h
  obtain ⟨rfl, rfl⟩ := h01
  rw [uIcc_of_le zero_le_one] at hc
  obtain ⟨K, hK, hFK⟩ := exists_isCompact_meetings_of_isCleanPair hf hh hfc hhc hfi hhi hF hH hy b₁
    b₂ isCompact_Icc hc
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact compactIntersectionNumber_eq_of_homotopies hdim
    (contMDiff_classes (hasTangentCharts_of_freeGroupBasis b₁) hf hF)
    (contMDiff_classes (hasTangentCharts_of_freeGroupBasis b₂) hh hH)
    (fun S hS => isCompact_setOf_mem_of_family (continuous_of_smoothFamily hf)
      (fun t σ hσ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) (hfc t) injective_id rfl hσ) hF
      isCompact_Icc hS)
    (fun S hS => isCompact_setOf_mem_of_family (continuous_of_smoothFamily hh)
      (fun t σ hσ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) (hhc t) injective_id rfl hσ) hH
      isCompact_Icc hS) hK hFK

end ComparisonTheorems.Walker
