import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.TensorResolutionMaps
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.GroundPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Levels
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.ShiftedCoefficients

/-!
# Strict families in a smooth algebra over a shifted extension

Let `H` be smooth over a field of characteristic zero, `z` run over the points with sheets of
a coordinate and `A → B` be `C ⊕ N[j] → C` with `j` at least two. Over every point of `H` the
natural families of maps from `H` to `z ⊗ A` over a constant one into `z ⊗ B` form a connected
space.

## Main results

* `DerivedGeometry.isWeakEquivalence_toCylinderMaps`
* `DerivedGeometry.subsingleton_π₀_fibre_cylinderMaps_of_smooth`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.RelativeNerve
open CoherentNerve (vertexOf)
open SatakeTheory.RankOne.CoherentNerve (homsFrom)
open LanglandsStatement.FormalLine (SheetsOf sheetsIncl splitFibres IsChartSheet)
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open SSet.modelCategoryQuillen HomotopicalAlgebra
open CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Postcomposition takes the vertex of a map to that of the composite. -/
theorem mapsPostcomp_homVertex {R S T : CommDGAlgCat.{u} k} (v : R ⟶ S) (f : S ⟶ T) :
    (mapsPostcomp R f).app (op ⦋0⦌) (homVertex v) = homVertex (v ≫ f) := by
  refine (mapsUnderFormsEquiv R T _).injective ?_
  rw [mapsUnderFormsEquiv_postcomp, homVertex, homVertex, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Category.assoc, constants_tensorFormsHom, Category.assoc]

variable {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))
  {A B : CommDGAlgCat.{u} k} (p : A ⟶ B)

/-- The comparison with the resolved tensor products is a levelwise equivalence. -/
theorem isWeakEquivalence_toCylinderMaps (R : (semifreeAlgebras k).Obj)
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥)
    (j : Levels (CoordinatePoints hmap)) :
    HigherCat.IsWeakEquivalence ((toCylinderMaps p hmap R).app j) := by
  have hz : ∀ (a : RanContractible.Algebras k) (i : ℤ), i < 0 →
      (RanContractible.discreteDG a).obj.deg i = ⊥ := fun a i hi =>
    (Submodule.eq_bot_iff _).2 fun _ hx => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hx
  obtain ⟨⟨⟨i⟩, a⟩, rfl⟩ : ∃ y, AsSmall.up.obj y = j := ⟨AsSmall.down.obj j, rfl⟩
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      (isWeakEquivalence_mapsPostcomp_tensorMap_resolutionProj R.2 (hz _) ?_)))
  have key : ∀ l : Fin 2, ∀ m < 0, ((ComposableArrows.mk₁ p).obj l).obj.deg m = ⊥ :=
    Fin.forall_fin_two.2 ⟨hA, hB⟩
  exact key i

omit [Algebra ℚ k] in
/-- At a point, the map of the cylinder to the end is the map of the tensor products. -/
theorem cylinderMaps_map_toEnd (R : (semifreeAlgebras k).Obj)
    (z : AsSmall.{u + 1} (CoordinatePoints hmap)) :
    (cylinderMaps p hmap R).map ((Levels.toEnd _).app ((Levels.inclusion _ 0).obj z)) =
      SSet.uliftFunctor.{u + 1, u}.map
        (mapsPostcomp R.1 (ordinaryTensorMap (AsSmall.down.obj z).1.obj.alg p)) :=
  congrArg (fun a => SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp R.1 (tensorMap a p)))
    ((CommDGAlgCat.ofAlgebraFunctor k).map_id _)

variable {H : Type u} [CommRing H] [Algebra k H] (εH : H →ₐ[k] k)

variable (k H) in
/-- The semifree resolution of an ordinary algebra. -/
abbrev resolvedOfAlgebra : (semifreeAlgebras k).Obj :=
  resolvedAlgebra (CommDGAlgCat.ofAlgebra k H)

/-- The constants of a rational point are its values. -/
theorem cylinderConstant_app
    {v₀ : ((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).obj (groundIndex k)) _⦋0⦌}
    (hu : v₀ = ULift.up (homVertex (resolutionPointMap εH (groundAlgebra k))))
    (x : Levels (CoordinatePoints hmap)) :
    (cylinderConstant p hmap (resolvedOfAlgebra k H) v₀).app x =
      SSet.const (ULift.up (homVertex (resolutionPointMap εH
        ((pointsModels hmap ⋙ discreteTensorModels (arrowModel p)).obj (AsSmall.down.obj x))))) :=
      by
  subst hu
  have h : ∀ (j : SemifreeIndex k) (f : groundIndex k ⟶ j) {S : CommDGAlgCat.{u} k}
      (g : ((semifreeIndexFamily k).obj j).1 ⟶ S),
      (SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp _ g)).app (op ⦋0⦌)
        (((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).map f).app (op ⦋0⦌)
          (ULift.up (homVertex (resolutionPointMap εH (groundAlgebra k))))) =
        ULift.up (homVertex (resolutionPointMap εH S)) := fun j f S g => by
    have hf : (semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).map f =
        SSet.uliftFunctor.{u + 1, u}.map
          (mapsPostcomp (resolvedOfAlgebra k H).1
            ((AsSmall.down.map f).hom : groundAlgebra k ⟶ _)) :=
      congrArg SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerLeft_homOfMap (resolvedOfAlgebra k H) _)
    have hv : ∀ {S' T' : CommDGAlgCat.{u} k} (a : S' ⟶ T'),
        (SSet.uliftFunctor.{u + 1, u}.map (mapsPostcomp (resolvedOfAlgebra k H).1 a)).app
          (op ⦋0⦌)
          (ULift.up (homVertex (resolutionPointMap εH S'))) =
            ULift.up (homVertex (resolutionPointMap εH T')) := fun a =>
      congrArg ULift.up ((mapsPostcomp_homVertex _ a).trans
        (congrArg homVertex (LanglandsStatement.FormalLine.resolutionPointMap_comp εH a)))
    rw [hf]
    exact (congrArg _ (hv _)).trans (hv g)
  refine (SSet.const_comp (X := (Δ[0] : SSet.{u + 1})) _
      (((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).map
          ((isInitialGroundIndex k).to ((tensorIndex p hmap).obj x))) ≫
        (toCylinderMaps p hmap (resolvedOfAlgebra k H)).app x)).trans (congrArg SSet.const ?_)
  exact h _ ((isInitialGroundIndex k).to ((tensorIndex p hmap).obj x))
    ((tensorResolutionProj (arrowModel p)).app ((pointsModels hmap).obj (AsSmall.down.obj x)))

/-- The split fibres, as a kernel of the maps to the end at the start. -/
def splitFibresStart :
    sheetsIncl (coordinateSheets hmap) ⋙ splitFibres εH p ⋙ SSet.uliftFunctor.{u + 1, u} ⟶
      Levels.inclusion (CoordinatePoints hmap) 0 ⋙ cylinderMaps p hmap (resolvedOfAlgebra k H) where
  app z := SSet.uliftFunctor.{u + 1, u}.map
    (fibre (mapsPostcomp (resolvedOfAlgebra k H).1
        (ordinaryTensorMap (AsSmall.down.obj z).1.obj.alg p))
      (homVertex (resolutionPointMap εH _))).ι
  naturality z w f := by
    refine (SSet.uliftFunctor.{u + 1, u}.map_comp _ _).symm.trans
      (Eq.trans ?_ (SSet.uliftFunctor.{u + 1, u}.map_comp _ _))
    refine congrArg SSet.uliftFunctor.{u + 1, u}.map ?_
    exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => rfl

/-- The simplices of the split fibres lie over the point. -/
theorem mapsPostcomp_splitFibresStart (z : SheetsOf (coordinateSheets hmap))
    (n : SimplexCategoryᵒᵖ)
    (g : ((sheetsIncl (coordinateSheets hmap) ⋙ splitFibres εH p ⋙
      SSet.uliftFunctor.{u + 1, u}).obj z).obj n) :
    (mapsPostcomp (resolvedOfAlgebra k H).1
        (ordinaryTensorMap (AsSmall.down.obj z).1.obj.alg p)).app n g.down.1 =
      (mapsUnderForms (resolvedOfAlgebra k H).1 _ : SSet.{u}).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (homVertex (resolutionPointMap εH _)) :=
  (mapsUnderFormsEquiv (resolvedOfAlgebra k H).1 _ n).injective
    ((mapsUnderFormsEquiv_postcomp _ n _).trans
      (((mem_fibre_homVertex _ _ _).1 g.down.2).trans (mapsUnderFormsEquiv_map_homVertex _ _).symm))

/-- The split fibres have one image at the end. -/
theorem splitFibresStart_const (z : SheetsOf (coordinateSheets hmap)) (n : SimplexCategoryᵒᵖ)
    (g g' : ((sheetsIncl (coordinateSheets hmap) ⋙ splitFibres εH p ⋙
      SSet.uliftFunctor.{u + 1, u}).obj z).obj n) :
    ((cylinderMaps p hmap (resolvedOfAlgebra k H)).map
        ((Levels.toEnd _).app ((Levels.inclusion _ 0).obj z))).app n
          (((splitFibresStart hmap p εH).app z).app n g) =
      ((cylinderMaps p hmap (resolvedOfAlgebra k H)).map
        ((Levels.toEnd _).app ((Levels.inclusion _ 0).obj z))).app n
          (((splitFibresStart hmap p εH).app z).app n g') := by
  rw [cylinderMaps_map_toEnd]
  exact congrArg ULift.up ((mapsPostcomp_splitFibresStart hmap p εH z n g).trans
    (mapsPostcomp_splitFibresStart hmap p εH z n g').symm)

/-- The point of the split fibres. -/
def splitFibresPoint :
    (Functor.const (SheetsOf (coordinateSheets hmap))).obj (Δ[0] : SSet.{u + 1}) ⟶
      sheetsIncl (coordinateSheets hmap) ⋙ splitFibres εH p ⋙ SSet.uliftFunctor.{u + 1, u} where
  app z := SSet.const (ULift.up ⟨homVertex (resolutionPointMap εH _),
    (mem_fibre_homVertex _ _ _).2 (by
      refine (congrArg (· ≫ _) ((mapsUnderFormsEquiv _ _ _).apply_symm_apply _)).trans ?_
      rw [Category.assoc, constants_tensorFormsHom, ← Category.assoc,
        LanglandsStatement.FormalLine.resolutionPointMap_comp])⟩)
  naturality z w f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const (ULift.ext _ _ (Subtype.ext ?_))
    exact ((mapsPostcomp_homVertex _ _).trans
      (congrArg homVertex (LanglandsStatement.FormalLine.resolutionPointMap_comp εH _))).symm

/-- The point of the split fibres is the constant of the rational point. -/
theorem splitFibresPoint_comp
    {v₀ : ((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).obj (groundIndex k)) _⦋0⦌}
    (hu : v₀ = ULift.up (homVertex (resolutionPointMap εH (groundAlgebra k)))) :
    splitFibresPoint hmap p εH ≫ splitFibresStart hmap p εH =
      restrictConstant (Levels.inclusion (CoordinatePoints hmap) 0)
        (cylinderMaps p hmap (resolvedOfAlgebra k H))
        (cylinderConstant p hmap (resolvedOfAlgebra k H) v₀) := by
  ext1
  ext1 z
  exact (SSet.const_comp _ _).trans
    (cylinderConstant_app hmap p εH hu ((Levels.inclusion _ 0).obj z)).symm

variable (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
  [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ}

/-- **Strict families over a shifted extension with constant end form a connected space.** -/
theorem subsingleton_π₀_fibre_cylinderMaps_of_smooth [Algebra.Smooth k H] (hj : 2 ≤ j)
    {t : SheetsOf (coordinateSheets hmap)} (ht : IsChartSheet t finitePoints_thickening_mem)
    (u : ((semifreeIndexFamily k ⋙ homsFrom (resolvedOfAlgebra k H)).obj
      (groundIndex k)) _⦋0⦌) :
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ rfl
          (Export.relativeNerve.proj
            (cylinderMaps (squareZeroShiftFst k C N j) hmap (resolvedOfAlgebra k H))) :
        mapOver (indexCylinder (CoordinatePoints hmap)) _ ⟶ _)
      (constantSectionsOn
        (cylinderConstant (squareZeroShiftFst k C N j) hmap (resolvedOfAlgebra k H) u)
        (SSet.ι₁ ≫ indexCylinder (CoordinatePoints hmap))))) := by
  obtain ⟨εH, hu⟩ := exists_eq_homVertex_resolutionPointMap u.down
  replace hu : u = ULift.up (homVertex (resolutionPointMap εH (groundAlgebra k))) :=
    ULift.ext _ _ hu
  let p := squareZeroShiftFst k C N j
  let P := cylinderMaps p hmap (resolvedOfAlgebra k H)
  let α := splitFibresStart hmap p εH
  have hα : ∀ z n, Function.Injective ((α.app z).app n) := fun z n a b h =>
    ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))
  refine subsingleton_π₀_fibre_indexCylinder
    (kanComplex_cylinderMaps p hmap (resolvedOfAlgebra k H)) (fun z => ?_) α
    (fun z n x g h => ?_) (splitFibresStart_const hmap p εH) hα _ (splitFibresPoint hmap p εH)
    (splitFibresPoint_comp hmap p εH hu)
    (LanglandsStatement.FormalLine.exists_comp_eq_splitFibresSections_of_smooth εH ht C N hj)
  · have := fibration_mapsPostcomp (ordinaryTensorMap (AsSmall.down.obj z).1.obj.alg p)
      (resolvedOfAlgebra k H).2 (surjective_tensorMap _ Function.surjective_id
        (LanglandsStatement.FormalLine.surjective_squareZeroShiftFst C N))
    rw [cylinderMaps_map_toEnd]
    exact SSet.Ulift.fibration_map _
  · rw [cylinderMaps_map_toEnd] at h
    exact ⟨ULift.up ⟨x.down, (mem_fibre_homVertex _ _ _).2
      (((mapsUnderFormsEquiv_postcomp _ n _).symm.trans
        ((congrArg (mapsUnderFormsEquiv _ _ n) ((congrArg ULift.down h).trans
          (mapsPostcomp_splitFibresStart hmap p εH z n g))).trans
            (mapsUnderFormsEquiv_map_homVertex _ _))))⟩, rfl⟩

end SatakeTheory.RankOne.DerivedGeometry

end
