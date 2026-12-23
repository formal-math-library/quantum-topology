import Canon.Lemmas.Links3.Proofs.HigherCat.SegalHomotopy
import Canon.Lemmas.Links3.Proofs.SegalSpace.MappingSpace
import Canon.Other.Proofs.HigherCategory.SegalSpace.ImageEdge
import Canon.Published3.SegalSpace.Composition

/-!
# The class of the image of an edge

A map `F` from a simplicial space to a Segal space `Y` carries every edge `σ` to an arrow of `Y`.
The morphism `Canon.SimplicialSpace.HomotopyCategory.imageEdge` of the homotopy category of `Y` is
the official class of this arrow.
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Published3.Links.ImageEdge

variable {X Y : Canon.SimplicialSpace.{0}} (hY : Y.IsSegalSpace) (F : X ⟶ Y) (σ : (X _⦋1⦌) _⦋0⦌)

/-- The morphism given by the image of an edge is the class of this image, as an arrow of the Segal
space from the image of the source to the image of the target. -/
theorem exists_homClassEquiv_imageEdge :
    ∃ f : (SegalSpace.mappingSpace (ofSimplicial.obj Y)
        ((F.app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ 0).app _ σ))
        ((F.app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ 1).app _ σ))).Obj,
      f.1 = (F.app (op ⦋1⦌)).app _ σ ∧
        SegalHomotopy.homClassEquiv hY _ _
          (Canon.SimplicialSpace.HomotopyCategory.imageEdge hY F σ) = SegalSpace.arrowClass f := by
  have h (i : Fin 2) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (op ⦋0⦌)) σ
  refine ⟨⟨(F.app (op ⦋1⦌)).app _ σ, (SegalSpace.mem_level_zero_iff _ _ _).2
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩, rfl,
      SegalHomotopy.homClassEquiv_ofSimplex hY _ (h 0).symm (h 1).symm _⟩
  · exact (h 0).symm.trans (MappingSpace.objectImage_ofSimplicial Y _ _).symm
  · exact (h 1).symm.trans (MappingSpace.objectImage_ofSimplicial Y _ _).symm

end Published3.Links.ImageEdge
