/-
Two maps of representation spaces, both moved by the same isotopy.
-/
import Canon.Lemmas.Walker.Passage.MovedRestriction
import Canon.Lemmas.Walker.WallCrossing.Walls

/-!
# Two maps moved by one isotopy

Let `f` and `h` be maps from `Hom(G₁, SU(2))` and `Hom(G₂, SU(2))` to `Hom(Γ, SU(2))`.  If both are
followed by the same stratified isotopy, their meetings stay the same, and the intersection number of
the maps of irreducible classes does not change.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_isotopy`
-/

open Matrix SU2Rep Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
  {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A smooth family of maps of representations, followed by a smooth family. -/
theorem IsSmoothFamily.comp_smoothFamily {G : Type*} [Group G]
    {φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : IsSmoothFamily φ)
    {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (γ : Γ) : ∃ (k : ℕ) (δ : Fin k → G)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (φ t (f t σ) γ).1 p q := by
  obtain ⟨k, δ, F, hF, hFφ⟩ := hφ γ
  choose l ε E hE hEf using fun i => hf (δ i)
  let e := Fintype.equivFin ((i : Fin k) × Fin (l i))
  let ε' : (i : Fin k) × Fin (l i) → G := fun s => ε s.1 s.2
  refine ⟨_, ε' ∘ e.symm, fun z => F (z.1, fun i => E i (z.1, fun j => z.2 (e ⟨i, j⟩))), ?_,
    fun t σ => ?_⟩
  · exact hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => (hE i).comp
      (contDiff_fst.prodMk (contDiff_pi.2 fun j => (contDiff_apply ℝ _ _).comp contDiff_snd))))
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← hFφ]
    exact congrArg (fun z => F (t, z)) (funext fun i => hEf i t σ)

variable {g : ℕ} [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)]

/-- **The intersection number does not change if both maps are moved by one isotopy.** -/
theorem compactIntersectionNumber_isotopy (hΦ : IsStratifiedIsotopy Φ) (t : ℝ)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t τ, E (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (conj k σ) = conj k (f σ)) (hhc : ∀ k τ, h (conj k τ) = conj k (h τ))
    {F F' : irreducibleLocus G₁ → irreducibleLocus Γ}
    {H H' : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f σ))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    (hF' : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F' ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (Φ t (f σ)))
    (hH' : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H' ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (Φ t (h τ)))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (hc : IsCompact {p : irreducibleLocus G₁ × irreducibleLocus G₂ | F p.1 = H p.2}) :
    compactIntersectionNumber o₁ o₂ oS F' H' = compactIntersectionNumber o₁ o₂ oS F H := by
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := Γ)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hΨ := hΦ.reparam (τ := fun u => u * t) (contDiff_id.mul contDiff_const) (zero_mul t)
  have hfs := hΨ.smooth.comp_smoothFamily hf
  have hhs := hΨ.smooth.comp_smoothFamily hh
  -- the maps of classes during the isotopy
  obtain ⟨R, hR⟩ := exists_classFamily (f := fun u σ => Φ (u * t) (f σ))
    (fun u k σ => by rw [hfc, hΦ.map_conj]) fun u σ hσ => (hΦ.isIrreducible_iff _).2
      (mk_mem_irreducibleLocus_iff.1 (hF σ (mk_mem_irreducibleLocus_iff.2 hσ) ▸ (F _).2))
  obtain ⟨S, hS⟩ := exists_classFamily (f := fun u τ => Φ (u * t) (h τ))
    (fun u k τ => by rw [hhc, hΦ.map_conj]) fun u τ hτ => (hΦ.isIrreducible_iff _).2
      (mk_mem_irreducibleLocus_iff.1 (hH τ (mk_mem_irreducibleLocus_iff.2 hτ) ▸ (H _).2))
  have hR₀ : (fun a => R (0, a)) = F := by
    funext ⟨a, σ, ha, hσ⟩
    subst ha
    exact Subtype.ext ((hR 0 σ _).trans (by rw [zero_mul, hΦ.zero]; exact (hF σ _).symm))
  have hS₀ : (fun b => S (0, b)) = H := by
    funext ⟨b, τ, hb, hτ⟩
    subst hb
    exact Subtype.ext ((hS 0 τ _).trans (by rw [zero_mul, hΦ.zero]; exact (hH τ _).symm))
  have hR₁ : (fun a => R (1, a)) = F' := by
    funext ⟨a, σ, ha, hσ⟩
    subst ha
    exact Subtype.ext ((hR 1 σ _).trans (by rw [one_mul]; exact (hF' σ _).symm))
  have hS₁ : (fun b => S (1, b)) = H' := by
    funext ⟨b, τ, hb, hτ⟩
    subst hb
    exact Subtype.ext ((hS 1 τ _).trans (by rw [one_mul]; exact (hH' τ _).symm))
  rw [← hR₀, ← hS₀, ← hR₁, ← hS₁]
  refine (compactIntersectionNumber_eq_of_homotopies hdim
    (contMDiff_classes (hasTangentCharts_of_freeGroupBasis x₁) hfs hR)
    (contMDiff_classes (hasTangentCharts_of_freeGroupBasis x₂) hhs hS)
    (fun K hK => isCompact_setOf_mem_of_family (continuous_of_smoothFamily hfs)
      (fun u σ hσ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) (ψ := f) hfc injective_id rfl
        ((hΦ.isIrreducible_iff _).1 hσ)) hR isCompact_Icc hK)
    (fun K hK => isCompact_setOf_mem_of_family (continuous_of_smoothFamily hhs)
      (fun u τ hτ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) (ψ := h) hhc injective_id rfl
        ((hΦ.isIrreducible_iff _).1 hτ)) hS isCompact_Icc hK) hc fun u _ a b he => ?_).symm
  obtain ⟨σ, τ, ha, hb, hm⟩ := exists_meeting_of_classes (φ := fun σ => Φ (u * t) (f σ))
    (h := fun τ => Φ (u * t) (h τ)) (F := fun a => R (u, a)) (H := fun b => S (u, b))
    (fun k τ => by rw [hhc, hΦ.map_conj]) (hR u) (hS u) he
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  subst ha hb
  exact Subtype.ext ((hF σ ha').trans (((congrArg RepSpace.mk ((Φ (u * t)).injective hm))).trans
    (hH τ hb').symm))

end ComparisonTheorems.Walker
