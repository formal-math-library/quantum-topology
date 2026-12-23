import Canon.Lemmas.LanglandsTheory.Tori.TransformationPullback
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# Transformations act on crystals

A transformation of two morphisms of prestacks in groupoids gives one of the inverse images of
crystals along them.

## Main definitions

* `SatakeTheory.MainEquivalence.crystalTransformation`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open InfinityCat hiding transformationFunctor
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

section Algebras

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- A morphism of prestacks keeps the maps of algebras. -/
theorem map_p_heq (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {x y : X.obj} (n : x ⟶ y) :
    HEq (Y.p.map (F.map n)) (X.p.map n) :=
  (heq_of_eq (Functor.congr_hom F.w n)).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- A transformation of morphisms of prestacks is constant on algebras. -/
theorem transformationFunctor_comp_p (N : F ⟶ G) :
    transformationFunctor N.toNatTrans ⋙ Y.p = CategoryTheory.Prod.snd _ _ ⋙ X.p := by
  have h (x : X.obj) : Y.p.map (N.toNatTrans.app x) =
      eqToHom ((F.w_obj x).trans (G.w_obj x).symm) := by
    have := N.isHomLift' x
    simpa using IsHomLift.fac' Y.p (𝟙 (X.p.obj x)) (N.toNatTrans.app x)
  refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => ?_) fun ⟨i, x⟩ ⟨j, y⟩ ⟨v, n⟩ => ?_
  · fin_cases i
    exacts [F.w_obj x, G.w_obj x]
  · fin_cases i <;> fin_cases j
    · exact (heq_of_eq ((Y.p.map_comp _ _).trans ((congrArg (· ≫ _) (Y.p.map_id _)).trans
        (Category.id_comp _)))).trans (map_p_heq F n)
    · exact (heq_of_eq ((Y.p.map_comp _ _).trans (congrArg (· ≫ _) (h x)))).trans
        ((eqToHom_comp_heq _ _).trans (map_p_heq G n))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
    · exact (heq_of_eq ((Y.p.map_comp _ _).trans ((congrArg (· ≫ _) (Y.p.map_id _)).trans
        (Category.id_comp _)))).trans (map_p_heq G n)

end Algebras

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}

/-- **Transformations of morphisms of prestacks in groupoids act on crystals.** -/
def crystalTransformation {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (N : F ⟶ G) :
    hoPull (deRhamMap F) ⟶ hoPull (deRhamMap G) :=
  let C : SSet.QCat.{u + 1} := ⟨_, (isStableCategory_qcoh Y.deRham).quasicategory⟩
  let D : SSet.QCat.{u + 1} := ⟨_, (isStableCategory_qcoh X.deRham).quasicategory⟩
  TwoCells.homotopyNatTrans (C := C) (D := D)
    (f := ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap F)))
    (g := ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap G)))
    (Prestack.pullbackHomotopy
      (transformationHomotopy N.toNatTrans (transformationFunctor_comp_p N))
      (transformationHomotopy_proj _ _))
    (ι₀_pullbackHomotopy_transformationHomotopy _ _)
    (ι₁_pullbackHomotopy_transformationHomotopy _ _)

end SatakeTheory.MainEquivalence

end
