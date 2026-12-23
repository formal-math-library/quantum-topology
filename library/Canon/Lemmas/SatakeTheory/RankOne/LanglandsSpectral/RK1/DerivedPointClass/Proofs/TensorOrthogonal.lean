import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.ConnectiveTensor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.SheafOrthogonal

/-!
# Tensor products of objects without maps from the negative shifts of the unit

On a prestack with an initial dg point evaluation there is a symmetric monoidal equivalence with
modules over its algebra, so objects without maps from the negative shifts of the unit, the
connective ones, are closed under tensor products.

See more: Lurie, *Higher algebra*, Proposition 7.1.1.13.

## Main results

* `LanglandsSpectral.RankOne.forall_hom_unit_shift_tensor`
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}
  {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) ℤ]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) ℤ]
  (LY : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)))
  [LY.CommShift ℤ] (hLY : LY = underlyingToColours (qcohMonoidal hm Y))
  (φ : SuspensionIso (underlyingSSet (qcohMonoidal hm Y))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) (1 : ℤ)))

include hLY φ in
/-- **Connective objects are closed under tensor products.** -/
theorem forall_hom_unit_shift_tensor (hc : IsStronglyInitial c)
    {A B : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))}
    (hA : ∀ n : ℤ, n < 0 → ∀ f : (𝟙_ _)⟦n⟧ ⟶ A, f = 0)
    (hB : ∀ n : ℤ, n < 0 → ∀ f : (𝟙_ _)⟦n⟧ ⟶ B, f = 0) :
    ∀ n : ℤ, n < 0 → ∀ f : (𝟙_ _)⟦n⟧ ⟶ A ⊗ B, f = 0 := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := hm.1
  have := hq.1
  suffices key : ∀ (w : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶
    DerivedGeometry.Mod w)
      (hF : IsSymMonFunctor (qcohProj Y) (modProj w) F),
      InfinityCat.IsEquivalence (InfinityCat.underlyingMap F hF.1) →
      (((InfinityCat.underlyingMap F hF.1).app _ (structureSheaf Y)).1.1 =
        (unitSection k).app _ w) →
      ∀ n : ℤ, n < 0 → ∀ f : (𝟙_ _)⟦n⟧ ⟶ A ⊗ B, f = 0 by
    have : InnerFibration (modProj ((dgPoints.algebra Y).app _ c)) :=
      ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
        (mem_innerFibrations _)⟩
    have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ c)) : SSet.{u + 1}) :=
      quasicategory_fibre (modProj _) _
    obtain ⟨e, he, hei⟩ := exists_isEquivalence_of_isStronglyInitial hq Y hc
    have hF := isSymMonFunctor_evaluation hm Y c
    have heq : e = InfinityCat.underlyingMap (Prestack.evaluation Y c) hF.1 :=
      (cancel_mono (Subcomplex.ι _)).1 (hei.trans (InfinityCat.underlyingMap_ι _ _).symm)
    exact key _ (Prestack.evaluation Y c) hF (heq ▸ he) (evaluation_structureSheaf Y c)
  intro w F hF he hes
  obtain ⟨R, rfl⟩ : ∃ R, w = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let e := InfinityCat.underlyingMap F hF.1
  have hes' : e.app _ (structureSheaf Y) = moduleObject R (SemifreeModule.unit R.1.obj) :=
    Subtype.ext (Subtype.ext (hes.trans (unitSection_algebraVertex R)))
  have : LY.IsEquivalence := hLY ▸ isEquivalence_underlyingToColours _
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have hQ : IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) := isStableCategory_qcoh Y
  have := hQ.quasicategory
  have := hasZeroObject_hoFunctor hQ.exists_zero
  let H : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
      hoFunctor.obj (moduleCategory R) := (hoFunctor.map e).toFunctor
  have : H.IsEquivalence := isEquivalence_hoFunctor_map he
  let E := homotopyColours (C := qcohMonoidal hm Y) (D := modTensorCategory R) hF
  -- every object is given by a module, and maps from the shifts of the unit are its homology
  have hval : ∀ W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)),
      ∃ P : SemifreeModule R.1.obj, Nonempty (E.obj W ≅ moduleColour R P) ∧
        ∀ n : ℤ, (∀ f : (𝟙_ _)⟦n⟧ ⟶ W, f = 0) ↔ P.toDGModule.HomologyVanishes n := by
    intro W
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (LY.objPreimage W)
    obtain ⟨P, hP⟩ := exists_eq_moduleObject (R := R) (e.app _ x)
    let ι : LY.obj (hoObj x) ≅ W := eqToIso (congrArg LY.obj hx) ≪≫ LY.objObjPreimageIso W
    refine ⟨P, ⟨E.mapIso (ι.symm ≪≫ eqToIso (congrArg (fun G => G.obj (hoObj x)) hLY)) ≪≫
      ((underlyingColoursIso (C := qcohMonoidal hm Y) (D := modTensorCategory R) hF).app
        (hoObj x)).symm ≪≫ eqToIso ((congrArg (fun z => (underlyingToColours
          (modTensorCategory R)).obj (Truncated.HomotopyCategory.mk z)) hP).trans
            (colour_moduleObject P))⟩, fun n => ?_⟩
    rw [← forall_hom_shift_unit_eq_zero_iff R n P]
    obtain ⟨y, hy, ⟨j⟩⟩ := exists_isShift_iso_unit_shift LY hLY φ n
    obtain ⟨i⟩ := nonempty_iso_shift_unit he hes' hy
    let i' : H.obj (hoObj y) ≅
        hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := i
    let h' : H.obj (hoObj x) ≅ hoObj (moduleObject R P) := eqToIso (congrArg hoObj hP)
    refine ⟨fun h g => ?_, fun h f => ?_⟩
    · obtain ⟨g', hg'⟩ := H.map_surjective (i'.hom ≫ g ≫ h'.inv)
      have : LY.map g' = 0 := by
        rw [← cancel_epi j.inv, ← cancel_mono ι.hom, comp_zero, zero_comp, Category.assoc]
        exact h _
      rw [LY.map_eq_zero_iff] at this
      rw [this, H.map_zero] at hg'
      rw [← cancel_epi i'.hom, ← cancel_mono h'.inv, comp_zero, zero_comp, Category.assoc, hg']
    · obtain ⟨f', hf'⟩ := LY.map_surjective (j.hom ≫ f ≫ ι.inv)
      have h₀ : f' = 0 := by
        refine H.map_injective ?_
        rw [H.map_zero, ← cancel_epi i'.inv, ← cancel_mono h'.hom, comp_zero, zero_comp]
        exact h _
      rw [h₀, LY.map_zero] at hf'
      rw [← cancel_epi j.hom, ← cancel_mono ι.inv, comp_zero, zero_comp, Category.assoc, hf']
  intro n hn
  obtain ⟨PA, ⟨eA⟩, hPA⟩ := hval A
  obtain ⟨PB, ⟨eB⟩, hPB⟩ := hval B
  obtain ⟨P, ⟨eP⟩, hP⟩ := hval (A ⊗ B)
  exact (hP n).2 (homologyVanishes_of_iso_tensor (fun m hm => (hPA m).1 (hA m hm))
    (fun m hm => (hPB m).1 (hB m hm))
    (eP.symm ≪≫ (Functor.Monoidal.μIso E _ _).symm ≪≫ tensorIso eA eB) hn)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
