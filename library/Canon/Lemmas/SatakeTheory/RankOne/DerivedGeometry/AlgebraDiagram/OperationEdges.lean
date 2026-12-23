import Canon.DerivedGeometry.AlgebrasAgree
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.VectRigid.FreeOperators
import Canon.Lemmas.DerivedGeometry.VectRigid.StrictOperators
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AlgebraDiagram.InertMaps
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Universal multilinear maps of modules give coCartesian edges

When over every position the multilinear map of a map of tuples of modules makes its target the
tensor product of the inputs, the map gives a coCartesian edge of connective complexes.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat DerivedGeometry.Koszul

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k]

section CoCartesian

variable [CharZero k]

/-- The modules over the ground algebra are an inner fibration over pointed finite sets. -/
theorem innerFibration_modProj_ground :
    SSet.InnerFibration (modProj (algebraVertex (groundSemifree k))) :=
  (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1

/-- An invertible map of tuples gives a coCartesian edge. -/
theorem isCoCartesianEdge_of_isIso {X Y : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    [IsIso F] : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  have := innerFibration_modProj_ground (k := k)
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk F
  have : SSet.Quasicategory NFin.{u + 1} := inferInstanceAs
    (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  exact isCoCartesianEdge_of_invStruct _ ⟨(I.map (constantForms (groundSemifree k))).ofEq rfl⟩

/-- A composite with an invertible map of tuples of a coCartesian map is coCartesian. -/
theorem isCoCartesianEdge_comp_isIso {X Y Z : SemifreeOperators (groundAlgebra k)} (F : X ⟶ Y)
    (G : Y ⟶ Z) [IsIso G] (hF : IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ F))) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (F ≫ G))) := by
  have hp := innerFibration_modProj_ground (k := k)
  have : SSet.Quasicategory NFin.{u + 1} := inferInstanceAs
    (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff F G (F ≫ G)).2 rfl
  let t := s.map (constantForms (groundSemifree k))
  have h := IsCoCartesianEdge.long_of_triangle (p := modProj (algebraVertex (groundSemifree k))) hp
    t.simplex (t.d₂.symm ▸ hF) (t.d₀.symm ▸ isCoCartesianEdge_of_isIso G)
  exact (congrArg (IsCoCartesianEdge _) t.d₁).mp h

end CoCartesian

end SatakeTheory.RankOne.DerivedGeometry
