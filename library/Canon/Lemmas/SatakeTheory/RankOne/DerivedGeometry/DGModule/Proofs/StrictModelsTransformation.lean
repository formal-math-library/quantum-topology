import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.InfinityCat.RelativeNerveTransformation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelsPrecomposition

/-!
# Natural transformations of strict families as sections of arrows

A natural transformation of functors to semifree tuples that fixes the algebras and the positions
gives a section of the vertical arrows between the two sections of the family of modules.  At an
object, between base changes, its arrow is that of the vertex of the strict maps there.

## Main results

* `DerivedGeometry.SemifreeTuples.exists_transformationSection`;
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.CoherentNerve

/-- A functor that trivialises the components of a transformation trivialises its functor on the
product with the interval. -/
theorem uncurry_mk₁_comp_eq {I C D : Type*} [Category* I] [Category* C] [Category* D] {S T : I ⥤ C}
    (α : S ⟶ T) (H : C ⥤ D) (h : ∀ i, ∃ e : H.obj (S.obj i) = H.obj (T.obj i),
      H.map (α.app i) = eqToHom e) :
    Functor.uncurry.obj (ComposableArrows.mk₁ α) ⋙ H = CategoryTheory.Prod.snd _ _ ⋙ S ⋙ H := by
  choose e he using h
  refine CategoryTheory.Functor.ext (fun ⟨s, i⟩ => ?_) fun ⟨s, i⟩ ⟨s', j⟩ ⟨f, g⟩ => ?_
  · fin_cases s
    · rfl
    · exact (e i).symm
  · have hn := congrArg H.map (α.naturality g)
    simp only [Functor.map_comp, he] at hn
    fin_cases s <;> fin_cases s'
    · show H.map (𝟙 (S.obj i) ≫ S.map g) =
        𝟙 (H.obj (S.obj i)) ≫ H.map (S.map g) ≫ 𝟙 (H.obj (S.obj j))
      simp
    · show H.map (α.app i ≫ T.map g) = 𝟙 (H.obj (S.obj i)) ≫ H.map (S.map g) ≫ eqToHom (e j)
      rw [H.map_comp, he, ← hn]
      simp
    · exact absurd (leOfHom f) (show ¬((1 : Fin 2) ≤ 0) by decide)
    · show H.map (𝟙 (T.obj i) ≫ T.map g) = eqToHom (e i).symm ≫ H.map (S.map g) ≫ eqToHom (e j)
      rw [Category.id_comp, hn]
      simp

end SatakeTheory.RankOne.CoherentNerve

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.CoherentNerve (transformationCylinder)
open _root_.InfinityCat (sectionArrows)
open _root_.InfinityCat.Monadicity (valueIncl objVertex)

variable {k : Type u} [CommRing k]

namespace SemifreeTuples

variable {J : Type (u + 1)} [SmallCategory J] {F G : J ⥤ SemifreeTuples k} (τ : F ⟶ G)

/-- The algebra part of the extension of a map to the forms. -/
theorem underlying_map_tupleConstantForms {X Y : SemifreeTuples k} (f : X ⟶ Y) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map ((tupleConstantForms k).map f) =
      (algebraConstantForms k).map ((SemifreeTuples.toAlgebra k).map f) :=
  (CoherentNerve.underlying_map _ _).trans
    (Subtype.ext (NatTrans.ext (funext fun n => tupleExtension_algHom f.hom n)))

variable (hA : ∀ j, ∃ e : (SemifreeTuples.toAlgebra k).obj (F.obj j) =
    (SemifreeTuples.toAlgebra k).obj (G.obj j),
      (SemifreeTuples.toAlgebra k).map (τ.app j) = eqToHom e)
  (hI : ∀ j, ∃ e : SemifreeTuple.index (F.obj j) = SemifreeTuple.index (G.obj j),
    (τ.app j).hom.indexHom = eqToHom e)

include hA in
/-- The cylinder is constant on algebras. -/
theorem transformationCylinder_algebra :
    transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) ≫
        moduleFamilyToAlgebra k =
      snd _ _ ≫ CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k) ≫
        moduleFamilyToAlgebra k := by
  ext d ⟨t, x⟩
  show EnrichedFunctor.comp SSet ((transformationCylinder
      (Functor.whiskerRight τ (tupleConstantForms k))).app d (t, x)) (moduleTuplesToAlgebras k) =
    EnrichedFunctor.comp SSet (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙
      (x : ComposableArrows J _) ⋙ F ⋙ tupleConstantForms k)) (moduleTuplesToAlgebras k)
  refine (congrArg (fun S => EnrichedFunctor.comp SSet S (moduleTuplesToAlgebras k))
    (CoherentNerve.transformationCylinder_app _ t x)).trans
      ((CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans
        (Eq.trans ?_ (CoherentNerve.ofOrderFunctor_comp_enriched _ _).symm))
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine congrArg (fun H => CoherentNerve.down.{u} _ ⋙
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙ H)
    (CoherentNerve.uncurry_mk₁_comp_eq (Functor.whiskerRight τ (tupleConstantForms k))
      (CoherentNerve.underlying (moduleTuplesToAlgebras k)) fun j => ?_)
  obtain ⟨e, he⟩ := hA j
  refine ⟨congrArg (algebraConstantForms k).obj e, ?_⟩
  refine (underlying_map_tupleConstantForms (τ.app j)).trans ?_
  rw [he, eqToHom_map]
  rfl

include hI in
/-- The cylinder is constant on positions. -/
theorem transformationCylinder_toNFin :
    transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) ≫
        moduleFamilyToNFin k =
      snd _ _ ≫ CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k) ≫
        moduleFamilyToNFin k := by
  ext d ⟨t, x⟩
  show CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len
      ((transformationCylinder
        (Functor.whiskerRight τ (tupleConstantForms k))).app d (t, x)) =
    CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len
      (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙
        ((x : ComposableArrows J _) ⋙ F ⋙ tupleConstantForms k)))
  refine (congrArg (CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len)
    (CoherentNerve.transformationCylinder_app _ t x)).trans
      ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans
        (Eq.trans ?_ (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).symm))
  refine congrArg (fun H =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙ H)
    (CoherentNerve.uncurry_mk₁_comp_eq (Functor.whiskerRight τ (tupleConstantForms k))
      (moduleTuplesToFinPtd k) fun j => ?_)
  obtain ⟨e, he⟩ := hI j
  refine ⟨congrArg (fun m : InfinityCat.FinPtd.{u} => InfinityCat.FinPtd.of.{u + 1} m.card) e, ?_⟩
  have key : ∀ {X Y : InfinityCat.FinPtd.{u}} (v : X ⟶ Y) (h : X = Y), v = eqToHom h →
      (show InfinityCat.FinPtd.of.{u + 1} X.card ⟶ InfinityCat.FinPtd.of.{u + 1} Y.card from v) =
        eqToHom (congrArg (fun m : InfinityCat.FinPtd.{u} =>
          InfinityCat.FinPtd.of.{u + 1} m.card) h) := by
    intro X Y v h hv
    subst h hv
    rfl
  exact key _ e ((tupleExtension_indexHom (τ.app j).hom (op ⦋0⦌)).trans he)

include hA hI in
/-- **A natural transformation that fixes algebras and positions gives a section of arrows.** -/
theorem exists_transformationSection :
    ∃ η : nerve J ⟶ sectionArrows (moduleFamilyProj k)
        (CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k))
        (CoherentNerve.nerveToCoherent (G ⋙ tupleConstantForms k)),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
        sectionArrows.arrow η =
          transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) := by
  refine sectionArrows.exists_lift _ _ ?_ ?_ ?_
  · exact (CoherentNerve.lift_zero_transformationCylinder _).trans (Category.id_comp _).symm
  · exact (CoherentNerve.lift_one_transformationCylinder _).trans (Category.id_comp _).symm
  · rw [Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [moduleFamilyProj, Category.assoc]
      exact transformationCylinder_algebra τ hA
    · simp only [moduleFamilyProj, Category.assoc]
      exact transformationCylinder_toNFin τ hI

end SemifreeTuples

end SatakeTheory.RankOne.DerivedGeometry
