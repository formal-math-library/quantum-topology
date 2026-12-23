import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The gluing map of a surgery is unique up to a diffeomorphism

Two surgeries on the same tubes differ by an orientation-preserving diffeomorphism of the results
which turns one gluing map into the other.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_diffeomorph`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}
  {o₂ : ManifoldOrientation (𝓡 3) N'} {ι : Type*} {τ : ι → Circle × ℂ → M}

/-- The gluing maps of two surgeries on the same tubes differ by a diffeomorphism that preserves
orientation. -/
theorem IsFramedSurgeryGluing.exists_diffeomorph {σ : ι → Circle × ℂ → N}
    {σ' : ι → Circle × ℂ → N'} {ψ : M → N} {ψ' : M → N'}
    (g : IsFramedSurgeryGluing o o₁ τ σ ψ) (g' : IsFramedSurgeryGluing o o₂ τ σ' ψ') :
    ∃ h : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', IsOrientationPreserving o₁ o₂ h ∧
      ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ, h (ψ p) = ψ' p := by
  let e : ι ⊕ PEmpty.{1} ≃ ι := Equiv.sumEmpty ι PEmpty
  have he : τ ∘ e = Sum.elim τ PEmpty.elim := funext fun x => by
    cases x with
    | inl i => rfl
    | inr x => exact x.elim
  obtain ⟨φ, hφ, hψ⟩ := g.exists_sublink_map (τ' := PEmpty.elim) (he ▸ g'.reindex e)
  have hU : (⋃ b : PEmpty.{1}, coreCircle (ψ ∘ PEmpty.elim b))ᶜ = univ := by simp
  have hV : (⋃ c, coreCircle (Sum.elim τ PEmpty.elim c))ᶜ = (⋃ i, coreCircle (τ i))ᶜ := by
    rw [← he]
    exact congrArg _ (e.surjective.iUnion_comp fun i => coreCircle (τ i))
  rw [hV] at hψ
  have hmem : ∀ p : N, p ∈ (⋃ b : PEmpty.{1}, coreCircle (ψ ∘ PEmpty.elim b))ᶜ := fun p => by
    rw [hU]; trivial
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun p => hφ.isLocalDiffeomorphAt (hmem p)
  have hbij : Bijective φ := by
    refine ⟨fun p q h => hφ.injOn (hmem p) (hmem q) h, fun y => ?_⟩
    obtain ⟨p, -, hp⟩ := hφ.image_compl.ge (show y ∈ (⋃ b : PEmpty.{1},
      coreCircle ((σ' ∘ e ∘ Sum.inr) b))ᶜ by simp)
    exact ⟨p, hp⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun p => hφ.preservesOrientationAt (hmem p), hψ⟩

end Canon
