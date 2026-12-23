import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.RightActionScalars
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PointFunctor
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# The values of invertible sheaves

At a dg point the value of an invertible sheaf is an invertible module, so its endomorphisms are
the functions there.

## Main results

* `SatakeTheory.Tori.bijective_scalarEnd_of_isUnit`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
open InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.Tori

/-- The endomorphisms of an invertible object are the actions of those of the unit. -/
theorem bijective_rightAct {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {M N : C} (e : M ⊗ N ≅ 𝟙_ C) : Function.Bijective fun a : 𝟙_ C ⟶ 𝟙_ C => rightAct a M := by
  have := isEquivalence_tensorLeft_of_tensorIso e (β_ N M ≪≫ e)
  refine ⟨fun a b h => (tensorLeft M).map_injective ?_, fun f =>
    (exists_rightAct_eq e f).imp fun _ h => h.symm⟩
  simpa [rightAct] using h

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hz : (dgPoints.algebra X).app _ z = algebraVertex R) {q : (QCoh X : SSet.{u + 1}) _⦋0⦌}

/-- The value of an invertible sheaf is invertible. -/
theorem exists_invertible_value (hq : IsUnit (sheafClass q)) :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    ∃ A B : HomotopyMod R, Nonempty (A ⊗ B ≅ 𝟙_ _) ∧
      Nonempty ((valueFunctor hz).obj (hoObj q) ≅
        (underlyingToColours (modTensorCategory R)).inv.obj A) := by
  have := quasicategory_dgAlgebra k
  let hY := isSymmetricMonoidal_qcoh X
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨b, hb⟩ := hq.exists_right_inv
  obtain ⟨n, rfl⟩ := exists_sheafClass_eq b
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 hb
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (F : (QCohTensor X : SSet.{u + 1}) ⟶ Mod v) (hF : IsSymMonFunctor (qcohProj X) (modProj v) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          Prestack.pointValue hz ≫ moduleCategoryIncl R → _ from
    key _ hz (evaluation X z)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X z)
      (underlyingMap_evaluation_incl hz)
  rintro v rfl F hF h
  let G : HomotopyQCoh X hY ⥤ HomotopyMod R :=
    colourMap (C := qcohTensorCategory X hY) (D := modTensorCategory R) hF
  obtain ⟨i⟩ := nonempty_colourMap_iso_pointFunctor hY hz F hF h
  exact ⟨G.obj (homotopyClass hY q), G.obj (homotopyClass hY n),
    ⟨Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso e ≪≫ (Functor.Monoidal.εIso G).symm⟩,
    ⟨(valueFunctor hz).mapIso (LC.asEquivalence.unitIso.app (hoObj q)) ≪≫ (i.app _).symm⟩⟩

/-- **The endomorphisms of the value of an invertible sheaf are the functions.** -/
theorem bijective_scalarEnd_of_isUnit (hq : IsUnit (sheafClass q)) :
    Function.Bijective fun t : R.1.zeroHomology =>
      scalarEnd t ((valueFunctor hz).obj (hoObj q)) := by
  let K := underlyingToColours (modTensorCategory R)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨A, B, ⟨e⟩, ⟨w⟩⟩ := exists_invertible_value hz hq
  obtain ⟨s, hs⟩ := exists_unitScalar (R := R)
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp
    ((Iso.homCongr w.symm w.symm).bijective.comp
      (Function.Bijective.comp ⟨K.inv.map_injective, K.inv.map_surjective⟩
        ((bijective_rightAct e).comp s.bijective)))
  exact (congrArg (fun f => w.hom ≫ f ≫ w.inv) (inv_map_rightAct_eq_scalarEnd hs t A)).trans
    (scalarEnd_eq_conj t w).symm

end SatakeTheory.Tori

end
