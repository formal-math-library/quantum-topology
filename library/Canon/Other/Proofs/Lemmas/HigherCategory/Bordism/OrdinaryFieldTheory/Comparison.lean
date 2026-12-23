import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EdgeInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Functor
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Tensor

/-!
# The comparison of `nCob` with bordisms in one direction

The functor which takes a closed manifold to its chosen thickening and a bordism to the class of
its embeddings with product ends is an equivalence of `nCob` with `h₁` of bordisms in one
direction, symmetric monoidal by disjoint union.

## Main results

* `Canon.Bordism.exists_isBordismCompatible`.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Canon.Bordism

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ}

/-- `nCob` is equivalent, symmetric monoidally and as the identity on manifolds and bordisms, to
`h₁` of bordisms in one direction. -/
theorem exists_isBordismCompatible
    (h : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace) :
    ∃ G : UnorientedBord d ⥤ (PBordOfDim (d + 1) 1).HomotopyCategory h,
      G.IsEquivalence ∧
        ∃ _ : G.Braided, IsBordismCompatible (𝟙 (PBordOfDim (d + 1) 1)) G := by
  refine ⟨bordismFunctor h, ?_, isBordismCompatible_of_imageEdge (bordismFunctorIso h)
    (fun M _ _ _ _ t t' ↦ (congrArg Iso.hom (bordismFunctorIso_trans h M t t')).symm)
    (bordismFunctor_map_comp_iso h)⟩
  exact
    { faithful := faithful_of_isEdgeIn (G := bordismFunctor h) (bordismFunctorIso h)
        (bordismFunctor_map_comp_iso h) fun _ _ _ _ _ _ _ _ ↦ isEquivalent_of_isEdgeIn
      full := full_of_thickeningObjIso (G := bordismFunctor h) (bordismFunctorIso h)
        (bordismFunctor_map_comp_iso h)
        fun M _ _ _ tx ty ↦ congrArg Iso.hom (bordismFunctorIso_trans h M tx ty)
      essSurj := essSurj_of_isThickening (G := bordismFunctor h) (bordismFunctorIso h) }

end Canon.Bordism
