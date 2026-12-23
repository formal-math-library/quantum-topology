import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.ModuleHomOrthogonal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.PointSplitting

/-!
# Orthogonality of sheaves on an affine prestack

On a prestack with an initial dg point over a semifree algebra, in any monoidal homotopy category
of sheaves with the shift of the sheaves, an object without maps from the negative shifts of the
unit has no maps to one without maps from the others.  On the point there are no maps between
different shifts of the unit.

## Main results

* `LanglandsSpectral.RankOne.eq_zero_of_forall_hom_unit_shift`
* `LanglandsSpectral.RankOne.eq_zero_of_hom_unit_shift_shift`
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
  {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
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
omit [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))]
    [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)))] in
/-- The shifts of the unit come from shifts of the structure sheaf. -/
theorem exists_isShift_iso_unit_shift (n : ℤ) :
    ∃ y, IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y ∧
      Nonempty (LY.obj (hoObj y) ≅
        (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))))⟦n⟧) := by
  have hst : IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) := isStableCategory_qcoh Y
  have := hst.quasicategory
  let v : (underlyingSSet (qcohMonoidal hm Y) : SSet.{u + 1}) _⦋0⦌ := structureSheaf Y
  let x : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) := (hoObj v)⟦n⟧
  obtain ⟨y, hy⟩ : ∃ y, hoObj y = x := Truncated.HomotopyCategory.mk_surjective x
  have hv : (qcohMonoidal hm Y).IsUnitObject v :=
    IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y)
  obtain ⟨iz⟩ := nonempty_objColour_iso_unit hv
  refine ⟨y, (isShift_iff φ hst n v y).2 ⟨eqToIso hy.symm⟩, ⟨LY.mapIso (eqToIso hy) ≪≫
    (LY.commShiftIso n).app (hoObj v) ≪≫ (shiftFunctor _ n).mapIso
      (eqToIso (congrArg (fun F => F.obj (hoObj v)) hLY) ≪≫ iz)⟩⟩

include hLY φ in
/-- **Orthogonality**: an object without maps from the negative shifts of the unit has no maps to
one without maps from the others. -/
theorem eq_zero_of_forall_hom_unit_shift (hc : IsStronglyInitial c)
    (hR : (dgPoints.algebra Y).app _ c = algebraVertex R)
    {X Z : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))}
    (hX : ∀ n : ℤ, n < 0 → ∀ f : (𝟙_ _)⟦n⟧ ⟶ X, f = 0)
    (hZ : ∀ n : ℤ, 0 ≤ n → ∀ f : (𝟙_ _)⟦n⟧ ⟶ Z, f = 0) (f : X ⟶ Z) : f = 0 := by
  have : LY.IsEquivalence := hLY ▸ isEquivalence_underlyingToColours _
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have hQ : IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) := isStableCategory_qcoh Y
  have := hQ.quasicategory
  have := hasZeroObject_hoFunctor hQ.exists_zero
  have := isEquivalence_hoFunctor_map he
  let E : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
      hoFunctor.obj (moduleCategory R) := (hoFunctor.map e).toFunctor
  have : E.IsEquivalence := isEquivalence_hoFunctor_map he
  let H := LY.inv ⋙ E
  have key : ∀ (W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) (n : ℤ),
      (∀ f : (𝟙_ _)⟦n⟧ ⟶ W, f = 0) → ∀ g : (hoObj (moduleObject R
        ((SemifreeModule.unit R.1.obj).shift n)) : hoFunctor.obj (moduleCategory R)) ⟶ H.obj W,
          g = 0 := by
    intro W n h g
    obtain ⟨y, hy, ⟨j⟩⟩ := exists_isShift_iso_unit_shift LY hLY φ n
    obtain ⟨i⟩ := nonempty_iso_shift_unit he hes hy
    let i' : H.obj ((𝟙_ _)⟦n⟧) ≅ hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :=
      E.mapIso (LY.inv.mapIso j.symm ≪≫ (LY.asEquivalence.unitIso.app (hoObj y)).symm) ≪≫ i
    obtain ⟨f, hf⟩ := H.map_surjective (i'.hom ≫ g)
    rw [← cancel_epi i'.hom, comp_zero, ← hf, h f, H.map_zero]
  refine H.map_injective ?_
  rw [H.map_zero]
  exact eq_zero_of_forall_unitShift_hom (fun n hn => key X n (hX n hn))
    (fun n hn => key Z n (hZ n hn)) (H.map f)

include hLY φ in
/-- **There are no maps between shifts of the unit** by `n` and `m` on a prestack with an initial
dg point over an algebra without homology in degree `n - m`. -/
theorem eq_zero_of_hom_unit_shift_shift
    [∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))) n)
      |>.Additive]
    (hc : IsStronglyInitial c) (hR : (dgPoints.algebra Y).app _ c = algebraVertex R)
    {n m : ℤ} (hv : homogeneousCycles R.1 (n + -m) ≤ homogeneousBoundaries R.1 (n + -m))
    (f : (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))))⟦n⟧ ⟶
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))))⟦m⟧) : f = 0 := by
  have : LY.IsEquivalence := hLY ▸ isEquivalence_underlyingToColours _
  obtain ⟨y, hy, ⟨j⟩⟩ := exists_isShift_iso_unit_shift LY hLY φ (n + -m)
  have hQ : IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) := isStableCategory_qcoh Y
  have := hQ.quasicategory
  obtain ⟨iz⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))
  let v : (underlyingSSet (qcohMonoidal hm Y) : SSet.{u + 1}) _⦋0⦌ := structureSheaf Y
  let i₀ : LY.obj (hoObj v) ≅ 𝟙_ _ := eqToIso (congrArg (fun F => F.obj (hoObj v)) hLY) ≪≫ iz
  let a := (shiftFunctorAdd' _ n (-m) (n + -m) rfl).hom.app
    (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)))) ≫ f⟦-m⟧' ≫
      (shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).hom.app _
  have ha : a = 0 := by
    obtain ⟨g, hg⟩ := LY.map_surjective (j.hom ≫ a ≫ i₀.inv)
    rw [← cancel_epi j.hom, ← cancel_mono i₀.inv, Category.assoc, ← hg,
      eq_zero_of_hom_shift_structureSheaf hc hR hv hy g, LY.map_zero, comp_zero,
      zero_comp]
  refine (shiftFunctor _ (-m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi ((shiftFunctorAdd' _ n (-m) (n + -m) rfl).hom.app
    (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))))),
    ← cancel_mono ((shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).hom.app _), comp_zero,
    zero_comp, Category.assoc]
  exact ha

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
