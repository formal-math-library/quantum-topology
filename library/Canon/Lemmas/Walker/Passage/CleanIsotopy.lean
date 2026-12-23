/-
The intersection number does not change while the common abelian representations are clean.
-/
import Canon.Lemmas.Walker.Exchange.TwoFamilies
import Canon.Lemmas.Walker.Passage.Characters
import Canon.Lemmas.Walker.Passage.Compact
import Canon.Lemmas.Walker.Perturbation.CentralMoved

/-!
# Isotopies with clean meetings

A stratified isotopy moves the representations of the group of a Heegaard surface that come from the
first handlebody.  If they meet those from the second handlebody cleanly at all common abelian
representations and at all times, then the intersection number of the irreducible ones is the same
at the end as at the beginning.  This holds for every isotopy if the common characters have trivial
square.

## Main results

* `ComparisonTheorems.Walker.intersectionNumber_eq_of_meetCleanly`
* `ComparisonTheorems.Walker.meetCleanly_movedRestrictions_of_sq_eq_one`
-/

open Matrix SU2Rep Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂] {p : F →* Γ}
  {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- **Independence of the isotopy**, if all common abelian representations are clean at all
times. -/
theorem intersectionNumber_eq_of_meetCleanly {κ : Type*} [Fintype κ]
    [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    (hΦ : IsStratifiedIsotopy Φ) (c : FreeGroupBasis κ F) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) (hp : Surjective p) (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    {r₀ r₁ : irreducibleLocus G₁ → irreducibleLocus Γ}
    {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₀ : IsMovedRestriction j₁ id r₀) (hr₁ : IsMovedRestriction j₁ (Φ 1) r₁)
    (hr₂ : IsMovedRestriction j₂ id r₂)
    (h₀ : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₀ r₂)
    (h₁ : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ = Manifold.intersectionNumber o₁ o₂ oS r₀ r₂ := by
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := Γ)
  obtain ⟨R, hR, hRs, -⟩ := hΦ.exists_isMovedRestriction (n := 6 * g - 6) hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  obtain rfl := hr₁.eq (hR 1)
  obtain rfl := hr₀.eq (hΦ.zero ▸ hR 0)
  obtain ⟨K, hK, hRK⟩ := exists_isCompact_meetings_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂ hj
    isCompact_Icc hA hR hr₂
  have h2 := (hr₂.contMDiff_and_isProperMap (s := 0) .one hj₂
    (hasTangentCharts_of_freeGroupBasis x₂) (n := 6 * g - 6)).1
  exact (intersectionNumber_eq_of_homotopies (by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega) hRs (h2.comp contMDiff_snd) hK hRK h₀ h₁).symm

/-- At a common character with trivial square the two sets are clean during every isotopy. -/
theorem meetCleanly_movedRestrictions_of_sq_eq_one (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂) (hp : Surjective p)
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    {χ : F →* Circle} (hχ : χ ^ 2 = 1)
    (h : abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id) :
    MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ := by
  have h1 : abelianRep χ ∈ movedRestrictions p j₁ id := by
    have := h.1
    rwa [← mul_one (Φ s), abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΦ.map_reducible s]
      at this
  have hc := meetCleanly_of_sq_eq_one (j₁ := j₁.comp p) (j₂ := j₂.comp p) x₁ x₂ (hj₁.comp hp)
    (hj₂.comp hp) (fun f₁ f₂ hf => hj f₁ f₂ (hp.forall.2 hf))
    (fun γ => congrArg ((↑) : Circle → ℂ) (DFunLike.congr_fun hχ γ)) h1 h.2
  -- the isotopy does not move the normal vectors
  obtain ⟨ψ, rfl⟩ := exists_comp_eq_of_abelianRep_mem hp hj₂ h.2
  have h2 (φ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : movedRestrictions p j₁ φ =
      (fun ρ => ρ.comp p) '' (φ '' range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ =>
        σ.comp j₁) := by
    rw [← range_comp, ← range_comp]
    rfl
  have h3 : ∀ γ, ((ψ.comp j₂) γ : ℂ) ^ 2 = 1 := hp.forall.2 fun γ =>
    congrArg ((↑) : Circle → ℂ) (DFunLike.congr_fun hχ γ)
  have h4 (s : ℝ) : normalVectors (movedRestrictions p j₁ (Φ s)) (ψ.comp (j₂.comp p)) =
      (fun z => z ∘ p) '' normalVectors (range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ =>
        σ.comp j₁) (ψ.comp j₂) := by
    rw [h2, ← MonoidHom.comp_assoc, normalVectors_image_comp hp,
      normalVectors_image_of_sq_eq_one hΦ s h3]
  have h5 := h4 0
  rw [hΦ.zero, Equiv.Perm.coe_one] at h5
  exact (congrArg (· ∩ _) ((h4 s).trans h5.symm)).trans hc

end ComparisonTheorems.Walker
