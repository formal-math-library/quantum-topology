import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# The centre of a prestack acts on crystals by moving points

An element of the centre of a prestack in groupoids is an automorphism of each point. Inverse image
of crystals along this automorphism is isomorphic to the identity, and on crystals that come from
the whole prestack the isomorphism is the action of the element.

## Main result

* `SatakeTheory.MainEquivalence.exists_iso_crystalsAlong_centre`: the isomorphism.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite Simplicial SSet
  LanglandsTheory
open InfinityCat hiding transformationFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (γ : X.baseCenter) (a : X.obj)

/-- Composition of the maps out of a point with the value there of an element of the centre. -/
abbrev movePoints : (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory ⥤ᵇ
    (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory :=
  ⟨CategoryOfElements.map (coyoneda.map (γ.1.app a).op), rfl⟩

/-- The element is a transformation from the identity to the composition. -/
def movePointsTransformation :
    (BasedFunctor.id (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory).toFunctor ⟶
      (movePoints γ a).toFunctor where
  app z := CategoryOfElements.homMk _ _ (γ.1.app z.1) (γ.1.naturality z.2)
  naturality _ _ m := CategoryOfElements.ext _ _ _ (γ.1.naturality m.1)

/-- The transformation is constant on algebras. -/
theorem movePointsTransformation_comp_p : transformationFunctor (movePointsTransformation γ a) ⋙
    (elementsPrestack X _).p = CategoryTheory.Prod.snd _ _ ⋙ (elementsPrestack X _).p := by
  refine CategoryTheory.Functor.hext (fun ⟨i, _⟩ => by fin_cases i <;> rfl)
    fun ⟨i, _⟩ ⟨j, _⟩ ⟨v, n⟩ => ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
    | exact heq_of_eq ((X.p.map_comp _ _).trans
        ((congrArg (· ≫ _) (X.p.map_id _)).trans (Category.id_comp _)))
    | exact heq_of_eq ((X.p.map_comp _ _).trans
        ((congrArg (· ≫ _) (γ.2 _)).trans (Category.id_comp _)))

/-- Over the prestack the transformation is the element. -/
theorem movePointsTransformation_comp_proj :
    transformationFunctor (movePointsTransformation γ a) ⋙ (elementsProj X _).toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj X.baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) γ).prod (elementsProj X _).toFunctor ⋙ X.centreFunctor := by
  refine CategoryTheory.Functor.hext (fun ⟨i, _⟩ => by fin_cases i <;> rfl)
    fun ⟨i, _⟩ ⟨j, _⟩ ⟨v, n⟩ => ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
    | exact heq_of_eq rfl

/-- **The centre acts on crystals by moving points.** -/
theorem exists_iso_crystalsAlong_centre [CharZero k] :
    ∃ ν : 𝟭 (crystalsAt a) ≅ crystalsAlong (γ.1.app a), ∀ M,
      ∃ p, ν.hom.app ((valuesAt a).obj M) =
        (valuesAt a).map ((crystalAction X γ).app M) ≫ eqToHom p := by
  have hX := (Prestack.isStableCategory_qcoh X.deRham).quasicategory
  obtain ⟨ν, hν⟩ := exists_iso_hoPullback_of_transformation (movePointsTransformation γ a)
    (movePointsTransformation_comp_p γ a) (movePointsTransformation_comp_proj γ a)
  refine ⟨ν, fun M => ?_⟩
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact hν b

end SatakeTheory.MainEquivalence

end
