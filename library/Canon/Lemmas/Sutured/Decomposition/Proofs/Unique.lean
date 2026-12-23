/-
The decomposition of a sutured manifold along a surface is unique up to diffeomorphism.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness

/-!
# Uniqueness of decompositions up to diffeomorphism

The decomposition of a sutured manifold along a surface is fixed by a homeomorphism with the cut
manifold and by a band about some of the corners.  Neither choice matters: any two decompositions
are diffeomorphic as sutured manifolds.

## Main results

* `Sutured.DecomposingSurface.exists_diffeomorph_of_isDecomposition`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Sutured.DecomposingSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
  [IsManifold (𝓡∂ 3) ∞ M₁] [CompactSpace M₁] [T2Space M₁] {o₁ : Manifold.Orientation (𝓡∂ 3) M₁}
  {γ₁ : SuturedManifold o₁}
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
  [IsManifold (𝓡∂ 3) ∞ M₂] [CompactSpace M₂] [T2Space M₂] {o₂ : Manifold.Orientation (𝓡∂ 3) M₂}
  {γ₂ : SuturedManifold o₂}

/-- **Uniqueness of decompositions.**  Let `(M, γ)` have no tori.  Two decompositions of it along
one surface are diffeomorphic, if the first has a suture in every component of its boundary, as
balanced ones do: some orientation preserving diffeomorphism carries `R₊`, `R₋`, the annuli and the
sutures onto those of the second. -/
theorem exists_diffeomorph_of_isDecomposition (S : DecomposingSurface γ) (hT : γ.tori = ∅)
    (h₁ : S.IsDecomposition γ₁) (h₂ : S.IsDecomposition γ₂)
    (hB : ∀ x ∈ (𝓡∂ 3).boundary M₁,
      (connectedComponentIn ((𝓡∂ 3).boundary M₁) x ∩ γ₁.annuli).Nonempty) :
    ∃ (Φ : M₁ ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M₂) (π : Fin γ₁.numAnnuli ≃ Fin γ₂.numAnnuli),
      o₁.Preserves o₂ Φ ∧ Φ '' γ₁.rPlus = γ₂.rPlus ∧ Φ '' γ₁.rMinus = γ₂.rMinus ∧
        Φ '' γ₁.annuli = γ₂.annuli ∧
        ∀ i, Φ '' range (γ₁.suture i) = range (γ₂.suture (π i)) := by
  obtain ⟨F, hA, hP, hM, hF⟩ := S.exists_homeomorph_of_isDecomposition hT h₁ h₂
  obtain ⟨p₁, -, -⟩ := BandUniqueness.exists_picture h₁
  obtain ⟨p₂, -, -⟩ := BandUniqueness.exists_picture h₂
  obtain ⟨Φ, π, ρ, hπ, ho, hP', hM', hA', hstd⟩ := SuturedManifold.exists_diffeomorph_of_homeomorph
    (p₁.tori_eq_empty hT) (p₂.tori_eq_empty hT) hB F hA hP hM hF
  refine ⟨Φ, .ofBijective π hπ, ho, hP', hM', hA', fun i => ?_⟩
  have h : Φ ∘ γ₁.suture i = γ₂.suture (π i) ∘ ρ i := funext fun z => hstd i z 0 (by norm_num)
  rw [← range_comp, h]
  exact (ρ i).surjective.range_comp _

end Sutured.DecomposingSurface

end
