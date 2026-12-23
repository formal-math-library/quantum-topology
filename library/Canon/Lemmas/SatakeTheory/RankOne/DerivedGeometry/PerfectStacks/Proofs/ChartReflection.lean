import Canon.Lemmas.CategoryTheory.Monoidal.ReflectiveUnit
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemePerfect

/-!
# Evaluation at the initial point of an affine open, on monoidal homotopy categories

On a prestack with affine diagonal, evaluation at a dg point initial in an affine open is pullback
to the open followed by an equivalence.  So as a monoidal functor of homotopy categories of
sheaves it has a fully faithful right adjoint, and by the projection formula for the affine
inclusion of the open the product of a local object with any sheaf is local.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.evaluationColours`: the monoidal evaluation.
* `DerivedGeometry.PerfectStacks.evaluationColoursIso`: it is the evaluation of sheaves.
* `DerivedGeometry.PerfectStacks.exists_chartReflection`: it localises, smashingly.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))

/-- The value at a dg point, as a monoidal functor of homotopy categories. -/
abbrev evaluationColours (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    HomotopyQCoh X hY ⥤ Colours (isOperatorCategory_homotopyIndex
      (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))) :=
  colourMap (C := qcohTensorCategory X hY)
    (D := moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))
    (have := quasicategory_dgAlgebra k
     isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y)

/-- The monoidal evaluation is the evaluation of sheaves, through the comparisons with homotopy
categories of underlying infinity-categories. -/
def evaluationColoursIso (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    letI := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
    (underlyingToColours (qcohTensorCategory X hY)).inv ⋙
      (hoFunctor.map (underlyingEvaluation X y)).toFunctor ⋙
        underlyingToColours (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y)) ≅
      evaluationColours hY y :=
  haveI := quasicategory_dgAlgebra k
  letI := isEquivalence_underlyingToColours (qcohTensorCategory X hY)
  Functor.isoWhiskerLeft _ (underlyingColoursIso (C := qcohTensorCategory X hY)
    (D := moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))
    (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (underlyingToColours (qcohTensorCategory X hY)).asEquivalence.counitIso _ ≪≫
    Functor.leftUnitor _

/-- **Evaluation at the initial point of an affine open is a smashing localisation.** -/
theorem exists_chartReflection (hdiag : HasAffineDiagonal X.proj)
    {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hy : IsAffineOpenPoint X y.1.1) :
    ∃ (G : Colours (isOperatorCategory_homotopyIndex
        (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))) ⥤ HomotopyQCoh X hY)
      (adj : evaluationColours hY y ⊣ G), G.Full ∧ G.Faithful ∧
      ∀ W M, IsIso (adj.unit.app W) → IsIso (adj.unit.app (W ⊗ M)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated (k := k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  obtain ⟨G₀, -, ⟨adj₀⟩, hfull, hfaith, -⟩ := exists_chart_pushforward hT hdiag hP hmem hinit
  -- the adjunction on monoidal homotopy categories
  let C := qcohTensorCategory X hY
  let D := moduleTensorCategoryAt ((dgPoints.algebra X).app _ y)
  let hF := isSymMonFunctor_evaluation hq X y
  let LC := underlyingToColours C
  let LD := underlyingToColours D
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  let adjC : LC.inv ⊣ LC := LC.asEquivalence.symm.toAdjunction
  let adjD : LD ⊣ LD.inv := LD.asEquivalence.toAdjunction
  let G := (LD.inv ⋙ (hoFunctor.map G₀).toFunctor) ⋙ LC
  let adj : evaluationColours hY y ⊣ G :=
    (adjC.comp (adj₀.comp adjD)).ofNatIsoLeft (evaluationColoursIso hY y)
  have hG : G.FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful LD.inv).comp
      (@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ (hoFunctor.map G₀).toFunctor
        hfull hfaith)).comp (Functor.FullyFaithful.ofFullyFaithful LC)
  have := hG.full
  have := hG.faithful
  refine ⟨G, adj, inferInstance, inferInstance, fun W M hW => ?_⟩
  -- evaluation factors through pullback to the open
  have hP' : ∀ a b, Edge a b → a ∈ P → b ∈ P := fun _ _ f => hP.mem_of_edge f
  let U := subprestack X hP'
  let j : U ⟶ X := subprestackMap X hP'
  let o : (dgPoints U : SSet.{u + 1}) _⦋0⦌ := ⟨(⟨y.1.1, hmem⟩, y.1.2), y.2⟩
  have ho : IsStronglyInitial o := isStronglyInitial_dgPoint_of_point hT U hinit
  have hev : Prestack.pullback j ≫ Prestack.evaluation U o = Prestack.evaluation X y :=
    (cancel_mono (DerivedGeometry.Mod ((dgPoints.algebra X).app _ y)).ι).1
      ((Category.assoc _ _ _).trans (pullback_evaluation_ι j o))
  let hE := isSymMonFunctor_evaluation hq U o
  have : (colourMap (C := qcohMonoidal hq U) (D := D) hE).IsEquivalence :=
    isEquivalence_colourMap _ (isEquivalence_underlyingEvaluation_initial ho)
  have := animatedAlgebras.quasicategory k
  have := (X.2 : SSet.leftFibrations X.proj).innerFibration
  have : Quasicategory X.points := SSet.quasicategory_of_innerFibration X.proj
  have haff : IsAffineMorphism (Hom.points j) :=
    isAffineMorphism_fullSubcomplex_ι (isAffineMorphism_forget_points hT hdiag) hP' hinit
  obtain ⟨Γ, adjΓ, hproj⟩ :=
    exists_affineProjection hq j (leftFibrations_fullSubcomplex_ι P hP') haff
  let E := colourMap (C := qcohMonoidal hq U) (D := D) hE
  let adj' : evaluationColours hY y ⊣ E.inv ⋙ Γ :=
    (adjΓ.comp E.asEquivalence.toAdjunction).ofNatIsoLeft
      (colourMapComp (C := qcohMonoidal hq X) (D := qcohMonoidal hq U) (E := D)
        (isSymMonFunctor_pullback hq j) hE hF hev)
  let φ := adj.rightAdjointUniq adj'
  -- the projection formula keeps the image of the pushforward stable under products
  let A := (evaluationColours hY y).obj W
  have := hproj M (E.inv.obj A)
  let B := (pullbackColourMap hq j).obj M ⊗ E.inv.obj A
  exact adj.isIso_unit_app_iff_mem_essImage.2 ⟨E.obj B, ⟨
    φ.app _ ≪≫ Γ.mapIso (E.asEquivalence.unitIso.app B).symm ≪≫
      (asIso (adjΓ.projectionMap M (E.inv.obj A))).symm ≪≫
      whiskerLeftIso M (φ.app A).symm ≪≫ whiskerLeftIso M (asIso (adj.unit.app W)).symm ≪≫
      β_ M W⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
