/-
Nets, defects and sectors read in the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.SectorAdjunction
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory

/-!
# Nets, defects and sectors in the homotopy 2-category of a dicategory object

In the homotopy 2-category of a dicategory object of conformal nets the nets are objects, defects
1-morphisms and sectors 2-morphisms, and the two fusions are the two compositions, with their
constraints.

## Main definitions

* `StatementNotions.ConformalNets.defectReading`: the reading.
-/

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open HomBicategory HomotopyOneCategory HomotopyTwoCategory

variable {O : FieldTheoryResults.ConformalNets.Operations} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations) {A B B' N : FiniteNet}

/-- The comparison of the composite of two defects with any fusion, as an isomorphism of 1-cells. -/
def compCellIso {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    (hcomp (defectMor h D) (defectMor h E)).1 ≅ (defectMor h F).1 :=
  eqToIso (compH_defectCell h.operations D E _) ≪≫ isoOf h (fusionIso O φ)

/-- It is the comparison of fusions. -/
theorem isEqUpTo_compCellIso {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsEqUpTo (compCellIso h φ).hom (isoOf h (fusionIso O φ)).hom :=
  isEqUpTo_comp_left _ (isEqToHom_eqToHom (compH_defectCell h.operations D E _))

/-- It lies over the identity of the source. -/
theorem isEqToHom_source_compCellIso {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsEqToHom (C.s₀.toFunctor.map (compCellIso h φ).hom) :=
  ((isEqUpTo_compCellIso h φ).map _).isEqToHom (isEqToHom_source h _)

/-- It lies over the identity of the target. -/
theorem isEqToHom_target_compCellIso {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsEqToHom (C.t₀.toFunctor.map (compCellIso h φ).hom) :=
  ((isEqUpTo_compCellIso h φ).map _).isEqToHom (isEqToHom_target h _)

/-- The comparison of the composite of two defects with any fusion, as a 2-morphism. -/
abbrev compMor {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    hcomp (defectMor h D) (defectMor h E) ⟶ defectMor h F :=
  companion (compCellIso h φ) (isEqToHom_source_compCellIso h φ) (isEqToHom_target_compCellIso h φ)

/-- It is a companion of the comparison of fusions. -/
theorem isCompanion_compMor {D : Defect A B} {E : Defect B B'} {F : Defect A B'}
    (φ : BicolouredNet.Fusion D.net E.net F.net) :
    IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom (compMor h φ).1 :=
  isCompanion_congr (isCompanion_companion _ _ _) (isEqUpTo_compCellIso h φ)

/-- The identity of a net and its identity defect, as an isomorphism of 1-cells. -/
def unitCellIso (A : FiniteNet) : (idOne C ((netCell h.operations.cells).obj A)).1 ≅
    (defectMor h (Defect.identity A)).1 :=
  eqToIso (idCell₁_netCell h.operations A)

/-- It is an identity of equal 1-cells. -/
theorem isEqToHom_unitCellIso (A : FiniteNet) : IsEqToHom (unitCellIso h A).hom :=
  isEqToHom_eqToHom (idCell₁_netCell h.operations A)

/-- The comparison of the identity of a net with its identity defect, as a 2-morphism. -/
abbrev unitMor (A : FiniteNet) :
    idOne C ((netCell h.operations.cells).obj A) ⟶ defectMor h (Defect.identity A) :=
  companion (unitCellIso h A) (IsEqToHom.map _ (h := isEqToHom_unitCellIso h A))
    (IsEqToHom.map _ (h := isEqToHom_unitCellIso h A))

/-- The comparison of a composite with an identity defect, read from the identity of the net. -/
theorem isCompanion_left {D F : Defect A B}
    (φ : BicolouredNet.Fusion (Defect.identity A).net D.net F.net) :
    IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom
      (whiskerR (unitMor h A) (defectMor h D) ≫ compMor h φ).1 := by
  have e := isEqToHom_unitCellIso h A
  have w : IsEqUpTo (C.t₀.toFunctor.map (unitCellIso h A).hom)
      (C.s₀.toFunctor.map (𝟙 (defectMor h D).1)) :=
    isEqUpTo_of_isEqToHom (IsEqToHom.map _ (h := e)) (IsEqToHom.map _ (h := IsEqToHom.refl _))
      (composable (idOne C _) (defectMor h D))
  exact isCompanion_congr (((isCompanion_companion (unitCellIso h A) _ _).whR w
    (composableR (unitMor h A) (defectMor h D))).compV
      (isCompanion_companion (compCellIso h φ) _ _) _)
    ((isEqUpTo_comp_left _ (isEqToHom_mapH e (IsEqToHom.refl _) w)).trans
      (isEqUpTo_compCellIso h φ))

/-- The comparison of a composite with an identity defect, read from the identity of the net. -/
theorem isCompanion_right {D F : Defect A B}
    (φ : BicolouredNet.Fusion D.net (Defect.identity B).net F.net) :
    IsCompanion C.toOperations (isoOf h (fusionIso O φ)).hom
      (whiskerL (defectMor h D) (unitMor h B) ≫ compMor h φ).1 := by
  have e := isEqToHom_unitCellIso h B
  have w : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (defectMor h D).1))
      (C.s₀.toFunctor.map (unitCellIso h B).hom) :=
    isEqUpTo_of_isEqToHom (IsEqToHom.map _ (h := IsEqToHom.refl _)) (IsEqToHom.map _ (h := e))
      (composable (defectMor h D) (idOne C _))
  exact isCompanion_congr (((isCompanion_companion (unitCellIso h B) _ _).whL w
    (composableL (defectMor h D) (unitMor h B))).compV
      (isCompanion_companion (compCellIso h φ) _ _) _)
    ((isEqUpTo_comp_left _ (isEqToHom_mapH (IsEqToHom.refl _) e w)).trans
      (isEqUpTo_compCellIso h φ))

/-- **Nets, defects and sectors read in the homotopy 2-category.** -/
def defectReading : DefectReading (HomotopyTwoCategory C) where
  obj A := ⟨(netCell h.operations.cells).obj A⟩
  one D := ⟨defectMor h D⟩
  two H := homMk (sectorMor h H)
  two_vacuum _ hH := homMk_eq_of_sameClass (sameClass_idCell₂ h.operations hH)
  two_vertical _ _ _ w := homMk_eq_of_sameClass (sameClass_compV h.operations w _)
  unit A := companionIso (unitCellIso h A) (IsEqToHom.map _ (h := isEqToHom_unitCellIso h A))
    (IsEqToHom.map _ (h := isEqToHom_unitCellIso h A))
  comp φ := companionIso (compCellIso h φ) (isEqToHom_source_compCellIso h φ)
    (isEqToHom_target_compCellIso h φ)
  comp_natural {_ _ _ _ _ D₂ _ _ _} φ ψ H L P w := homMk_eq_of_sameClass
    (sameClass_horizontal h φ ψ H L P w (isCompanion_compMor h φ) (isCompanion_compMor h ψ)
      (composableR (sectorMor h H) (defectMor h D₂)) _ _ _ _)
  comp_assoc {_ _ _ _ D E G _ _ _ _} φ a ψ b α V hα hV :=
    homMk_eq_of_sameClass (sameClass_associator h φ a ψ b α V hα hV
      (isCompanion_compMor h φ) (isCompanion_compMor h a) (isCompanion_compMor h ψ)
      (isCompanion_compMor h b) (composable (defectMor h D) (defectMor h E))
      (composable (defectMor h E) (defectMor h G))
      (isCompanion_assocOne (defectMor h D) (defectMor h E) (defectMor h G) rfl rfl rfl _ _)
      (composableR (compMor h φ) (defectMor h G)) _ _ (composableL (defectMor h D) (compMor h ψ))
      _ _)
  comp_left {A _ D _} φ L w := (homMk_eq_of_sameClass (sameClass_leftUnit h φ L w
    (isCompanion_left h φ) _)).trans (Category.assoc (homMk (whiskerR (unitMor h A)
      (defectMor h D))) (homMk (compMor h φ)) (homMk (sectorMor h L)))
  comp_right {_ B D _} φ L w := (homMk_eq_of_sameClass (sameClass_rightUnit h φ L w
    (isCompanion_right h φ) _)).trans (Category.assoc (homMk (whiskerL (defectMor h D)
      (unitMor h B))) (homMk (compMor h φ)) (homMk (sectorMor h L)))

end StatementNotions.ConformalNets
