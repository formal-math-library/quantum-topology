import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.DerivationBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TensorOrthogonal

/-!
# The connecting map of a derived point is a derivation

On a derived point the pushforward of the degree is the shift by two of that of the unit, so its
square lives in degrees at least four and has no maps to it: the connecting map is a derivation,
and so are its base changes to the prestacks over the derived point.

## Main results

* `DerivedPoint.isDerivation_baseTriangle`, `DerivedPoint.isDerivation_triangle`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations CommDGAlgCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)
  {W : Prestack k} (v : W ⟶ O)

/-- Pushforward from the slice is lax monoidal. -/
@[reducible] def basePushLax : D.basePush.LaxMonoidal :=
  D.baseAdj.rightAdjointLaxMonoidal

/-- Pushforward from the closed point is lax monoidal. -/
@[reducible] def pushLax : (D.push v).LaxMonoidal :=
  (D.adj v).rightAdjointLaxMonoidal

attribute [local instance] basePushLax pushLax

/-- There are no maps between different shifts of the unit on the slice. -/
theorem eq_zero_of_hom_base {n m : ℤ} (h : n ≠ m)
    (f : (𝟙_ (ColoursQCoh hm D.base))⟦n⟧ ⟶ (𝟙_ (ColoursQCoh hm D.base))⟦m⟧) : f = 0 := by
  have hT := isEquivalence_toAnimated (k := k)
  let pt := Prestack.point k
  let K := groundSemifree k
  let c₁ : (dgPoints pt : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex K), algebraVertex K), rfl⟩
  have hc₁ : IsStronglyInitial c₁ := isStronglyInitial_dgPoint_of_point hT pt
    (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k))
  let Q := pullbackColourMap hm (D.baseIncl ≫ toPoint O)
  have : Q.IsEquivalence := isEquivalence_pullbackColourMap hm _
    (isEquivalence_points_pointSlice O D.point D.initial_proj)
  let i : ∀ a : ℤ, Q.obj ((𝟙_ _)⟦a⟧) ≅ (𝟙_ _)⟦a⟧ := fun a => (Q.commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso (Functor.Monoidal.εIso Q).symm
  obtain ⟨g, hg⟩ := Q.map_surjective ((i n).hom ≫ f ≫ (i m).inv)
  let := (chosenColours hm pt).commShift
  have hg₀ : g = 0 := eq_zero_of_hom_unit_shift_shift (hoToColours hm pt) rfl
    (suspensionHoQCoh hm pt) hc₁ rfl (homogeneousCycles_groundSemifree_le (by omega)) g
  rw [hg₀, Q.map_zero] at hg
  rw [← cancel_epi (i n).hom, ← cancel_mono (i m).inv, comp_zero, zero_comp, Category.assoc, hg]

/-- The pushforward of the degree has maps from the shift by two of the unit only. -/
theorem eq_zero_of_hom_push_degree {n a : ℤ} (h : n ≠ 2 + a)
    (f : (𝟙_ (ColoursQCoh hm O))⟦n⟧ ⟶ (D.basePush.obj D.baseTriangle.degree)⟦a⟧) : f = 0 := by
  obtain ⟨δ⟩ := D.nonempty_degree_iso
  let := D.baseAdj.rightAdjointCommShift ℤ
  have := D.baseAdj.right_adjoint_additive
  let I := pullbackColourMap hm D.baseIncl
  let j : D.baseTriangle.degree⟦a⟧ ≅ (𝟙_ _)⟦2 + a⟧ := (shiftFunctor _ a).mapIso δ ≪≫
    ((shiftFunctorAdd' _ (2 : ℤ) a (2 + a) rfl).app _).symm
  let i : I.obj ((𝟙_ _)⟦n⟧) ≅ (𝟙_ _)⟦n⟧ := (I.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso I).symm
  rw [← cancel_mono ((D.basePush.commShiftIso a).inv.app D.baseTriangle.degree), zero_comp]
  refine (D.baseAdj.homEquiv _ _).symm.injective ?_
  rw [D.baseAdj.homEquiv_counit _ _ 0, I.map_zero, zero_comp, ← cancel_epi i.inv,
    ← cancel_mono j.hom, comp_zero, zero_comp]
  exact D.eq_zero_of_hom_base h _

/-- **The connecting map of a derived point is a derivation.** -/
theorem isDerivation_baseTriangle : D.baseTriangle.IsDerivation := by
  refine UnitTriangle.isDerivation_of_forall_eq_zero _ fun E => ?_
  let := (chosenColours hm O).commShift
  let X := D.basePush.obj D.baseTriangle.degree
  let e : (X ⊗ X)⟦(-3 : ℤ)⟧ ≅ X⟦(-2 : ℤ)⟧ ⊗ X⟦(-1 : ℤ)⟧ :=
    (shiftFunctorAdd' _ (-2 : ℤ) (-1) (-3) (by norm_num)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso
        (((MonoidalCategory.tensorRight X).commShiftIso (-2 : ℤ)).app X).symm ≪≫
      (((MonoidalCategory.tensorLeft (X⟦(-2 : ℤ)⟧)).commShiftIso (-1 : ℤ)).app X).symm
  refine (shiftFunctor _ (-3 : ℤ)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi e.inv, comp_zero]
  refine eq_zero_of_forall_hom_unit_shift (hoToColours hm O) rfl (suspensionHoQCoh hm O)
    D.isStronglyInitial_dgPoint D.algebra_eq ?_ ?_ _
  · exact forall_hom_unit_shift_tensor (hoToColours hm O) rfl (suspensionHoQCoh hm O)
      D.isStronglyInitial_dgPoint
      (fun n hn f => D.eq_zero_of_hom_push_degree (by omega) f)
      (fun n hn f => D.eq_zero_of_hom_push_degree (by omega) f)
  · exact fun n hn f => D.eq_zero_of_hom_push_degree (by omega) f

/-- **The connecting map of a closed point is a derivation.** -/
theorem isDerivation_triangle : (D.triangle v).IsDerivation := by
  have := (D.square_spec v).1
  have := (D.square_spec v).2.2 (𝟙_ _)
  exact (D.isBaseChange v).isDerivation D.isDerivation_baseTriangle

end SatakeTheory.RankOne.LanglandsSpectral.RankOne.DerivedPoint

end
