/-
Families of operators whose spectral subspaces agree have the same spectral flow.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Families with the same eigenvalues

The spectral flow of a family sees only the dimensions of its spectral subspaces.  So it is the same
for a family of operators on a large space of sections and for the family of its closures, whose
eigenvectors are the classes of the same sections.

## Main results

* `SpectralFlow.isSpectralFlow_iff_of_linearEquiv`: spectral subspaces of the same dimensions.
* `SpectralFlow.isSpectralFlow_iff_of_map`: eigenspaces that correspond under a linear map.
-/

open Module Set Topology

noncomputable section

namespace SpectralFlow

variable {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W]
  [Module 𝕜 W] {D : ℝ → (V →ₗ.[𝕜] V)} {T : ℝ → (W →ₗ.[𝕜] W)} {α β : ℝ} {n : ℤ}

/-- Families whose spectral subspaces are isomorphic have the same spectral flow. -/
theorem isSpectralFlow_iff_of_linearEquiv
    (h : ∀ t s, Nonempty (spectralSubspace (D t) s ≃ₗ[𝕜] spectralSubspace (T t) s)) :
    IsSpectralFlow D α β n ↔ IsSpectralFlow T α β n := by
  have hc : ∀ t s, eigenCount (D t) s = eigenCount (T t) s := fun t s => (h t s).some.finrank_eq
  have hf : ∀ t s, FiniteDimensional 𝕜 (spectralSubspace (D t) s) ↔
      FiniteDimensional 𝕜 (spectralSubspace (T t) s) := fun t s =>
    ⟨fun _ => (h t s).some.finiteDimensional, fun _ => (h t s).some.symm.finiteDimensional⟩
  have hb : ∀ t μ, eigenspace (D t) μ = ⊥ ↔ eigenspace (T t) μ = ⊥ := fun t μ => by
    rw [← spectralSubspace_Icc_self (D t) μ, ← spectralSubspace_Icc_self (T t) μ,
      ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
    exact (h t _).some.toEquiv.subsingleton_congr
  simp only [isSpectralFlow_iff_isPartitionCount, IsPartitionCount, IsGapLevel, hc, hf, hb]

/-- **The eigenvectors decide the spectral flow.**  A linear map that carries the eigenspaces of `T`
onto those of `D`, and is injective on the domains of the operators `T t`, preserves the spectral
flow. -/
theorem isSpectralFlow_iff_of_map (c : W →ₗ[𝕜] V) (hc : ∀ t, ∀ w ∈ (T t).domain, c w = 0 → w = 0)
    (h : ∀ t μ, eigenspace (D t) μ = (eigenspace (T t) μ).map c) :
    IsSpectralFlow D α β n ↔ IsSpectralFlow T α β n := by
  refine isSpectralFlow_iff_of_linearEquiv fun t s => ⟨?_⟩
  have hle : spectralSubspace (T t) s ≤ (T t).domain :=
    iSup₂_le fun μ _ => eigenspace_le (T t) μ
  rw [spectralSubspace_eq_map_of_forall_eigenspace c fun μ _ => h t μ]
  have hker : LinearMap.ker (c.domRestrict (spectralSubspace (T t) s)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext (hc t w (hle w.2) hw)
  refine (LinearEquiv.ofEq _ _ ?_).trans
    (LinearEquiv.ofInjective (c.domRestrict (spectralSubspace (T t) s))
      (LinearMap.ker_eq_bot.1 hker)).symm
  rw [LinearMap.range_domRestrict]

end SpectralFlow

end
