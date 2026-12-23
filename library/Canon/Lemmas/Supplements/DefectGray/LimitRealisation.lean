/-
The operations on the spaces of 3-morphisms obey the laws of a Gray category.
-/
import Canon.DefectTQFT.Gray.Category
import Canon.Lemmas.DefectTQFT.Gray.LiftModules
import Canon.Lemmas.DefectTQFT.Gray.Copy
import Canon.Lemmas.FurtherTheory.Gray.Identifications

/-!
# The Gray category of the compatible families of a defect theory

The 3-morphisms of a defect theory are compatible families of vectors, and a family is determined by
its member on the sphere of a presentation. So the Gray category that the theory gives to a
presentation is the one of these families. They lie in a larger universe than the vectors, to which
the theory is lifted first.

## Main definitions

* `DefectTQFT.limitCopy`: the families as a copy of the vectors on the spheres of a presentation.

## Main results

* `DefectTQFT.isLinearGrayCategory_diagramOperations`: the compatible families form a linear Gray
  category.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheory

namespace DefectTQFT

universe v u

open TensorValue SphereValues

variable {D : DefectData.{u} 3} {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
  [Z.Braided] {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold)

/-- The compatible families of vectors are a copy of the lifted vectors on the spheres of a
presentation. -/
def limitCopy (P : Presentation glyph) :
    (P.cellOperations (k := ULift.{u} k) (Z ⋙ liftModules.{u} k)).Copy
      (ULift.ringEquiv.symm : k ≃+* ULift.{u} k).toRingHom where
  Hom₃ := (diagramOperations hglyph Z).Hom₃
  addCommGroup := (diagramOperations hglyph Z).addCommGroup
  module := (diagramOperations hglyph Z).module
  id₃ := (diagramOperations hglyph Z).id₃
  comp₃ := (diagramOperations hglyph Z).comp₃
  hcomp₃ := (diagramOperations hglyph Z).hcomp₃
  box₃ := (diagramOperations hglyph Z).box₃
  tensorator := (diagramOperations hglyph Z).tensorator
  equiv := (limitEquiv hglyph P Z _ _).toAddEquiv.trans AddEquiv.ulift.symm
  map_smul c φ := congrArg ULift.up ((limitEquiv hglyph P Z _ _).map_smul c φ)
  map_id₃ X := congrArg ULift.up ((existsUnique_identity hglyph Z X).choose_spec.1
    (sphere P hglyph _ _) _ (P.idBall_isBall X))
  map_comp₃ {_ _ _ _ X Y W} φ ψ := congrArg ULift.up
    ((existsUnique_vcomp hglyph Z X Y W).choose_spec.1 φ ψ (sphere P hglyph _ _)
      (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.vcomp_isBall X Y W))
  map_hcomp₃ {_ _ _ _ _ X X' Y Y'} φ ψ := congrArg ULift.up
    ((existsUnique_hcomp hglyph Z X X' Y Y').choose_spec.1 φ ψ (sphere P hglyph _ _)
      (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.hcomp_isBall X X' Y Y'))
  map_box₃ {_ _ _ _ _ _ _ X X' Y Y'} φ ψ := congrArg ULift.up
    ((existsUnique_box hglyph Z X X' Y Y').choose_spec.1 φ ψ (sphere P hglyph _ _)
      (sphere P hglyph _ _) (sphere P hglyph _ _) _ (P.box_isBall X X' Y Y'))
  map_tensorator X Y := congrArg ULift.up ((existsUnique_crossing hglyph Z X Y).choose_spec.1
    (sphere P hglyph _ _) _ (P.crossing_isBall X Y))

/-- The compatible families of vectors of a theory form a linear Gray category. -/
theorem isLinearGrayCategory_diagramOperations :
    (diagramOperations hglyph Z).IsLinearGrayCategory := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact (limitCopy Z hglyph P).isLinearGrayCategory
    (Presentation.isLinearGrayCategory_operations (P.isCoherent hglyph) (k := ULift.{u} k)
      (Z ⋙ liftModules.{u} k))

end DefectTQFT

end
