/-
The connected components of a sutured manifold are sutured manifolds.
-/
import Canon.Lemmas.FloerApplications.Sutured.Components
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Components of sutured manifolds

Every connected component of a sutured manifold is a sutured manifold, with the annuli, tori and
parts `R₊` and `R₋` that lie in it.

## Main results

* `Links5.SuturedCut.exists_component`
-/

open scoped Manifold ContDiff
open Set Sutured FarFloer.Sutured

universe u

noncomputable section

namespace Links5.SuturedCut

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **Components of sutured manifolds.**  The component of a point is a sutured manifold, with the
collars, the tori and the halves of the boundary that lie in it. -/
theorem exists_component (γ : SuturedManifold o) (x : M) :
    ∃ (M' : Type u) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (_ : CompactSpace M') (_ : T2Space M')
      (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o') (h : M' → M)
      (a : Fin γ'.numAnnuli → Fin γ.numAnnuli),
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ h ∧ Function.Injective h ∧ o'.Preserves o h ∧
        range h = connectedComponent x ∧ (∀ i p, h (γ'.collar i p) = γ.collar (a i) p) ∧
        h ⁻¹' γ.annuli = γ'.annuli ∧ h ⁻¹' γ.tori = γ'.tori ∧
        h ⁻¹' γ.rPlus = γ'.rPlus ∧ h ⁻¹' γ.rMinus = γ'.rMinus := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set M) := isClosed_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  refine ⟨U, inferInstance, inferInstance, inferInstance, this, inferInstance, o.restrictOpens U,
    restrictPart γ U hU, Subtype.val, partIndex γ U, Manifold.isLocalDiffeomorph_subtype_val U,
    Subtype.val_injective, o.restrictOpens_preserves U, Subtype.range_coe, fun _ _ => rfl, ?_, rfl,
    rfl, rfl⟩
  ext y
  simp only [SuturedManifold.annuli, mem_preimage, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, p, hp, hy⟩
    obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (hy ▸ y.2)
    exact ⟨k, p, hp, Subtype.ext hy⟩
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨partIndex γ U k, p, hp, rfl⟩

end Links5.SuturedCut

end
