import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve

/-!
# Prestacks in groupoids as left fibrations, and maps to their products

A category over commutative algebras is a prestack in groupoids exactly when its nerve is a left
fibration over that of algebras.  A morphism to a product of two prestacks in groupoids is a pair of
morphisms to the factors.

## Main results

* `SatakeTheory.DerivedFoundations.exists_classicalPrestack_iff_leftFibrations`
* `SatakeTheory.DerivedFoundations.existsUnique_prodLift`

## See more

* J. Lurie, *Higher topos theory*, 2.1.1.3
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.DerivedFoundations

variable {k : Type u} [CommRing k]

/-- A category over algebras is a prestack in groupoids exactly when the map of nerves is a left
fibration. -/
theorem exists_classicalPrestack_iff_leftFibrations {C : Type (u + 1)} [Category.{u} C]
    (p : C ⥤ CommAlgCat.{u} k) :
    (∃ X : ClassicalPrestack k, X.toBasedCategory = BasedCategory.ofFunctor p) ↔
      SSet.leftFibrations (nerveMap p) := by
  refine ⟨?_, fun hp => ⟨⟨BasedCategory.ofFunctor p, fun a _ f =>
    LanglandsTheory.exists_isHomLift_of_leftFibrations hp a f, fun φ =>
    ClassicalPrestack.isStronglyCocartesian_of_unique p φ fun w g hg =>
      LanglandsTheory.existsUnique_factor_of_leftFibrations hp φ g w hg.symm⟩, rfl⟩⟩
  rintro ⟨⟨X, h₁, h₂⟩, rfl : X = _⟩
  exact ClassicalPrestack.leftFibrations_pointsProjection ⟨BasedCategory.ofFunctor p, h₁, h₂⟩

section Product

variable {W X Y : ClassicalPrestack k}

/-- The isomorphism in a point of a product is an identity. -/
theorem prod_iso_hom (P : (X.prod Y).obj) : P.iso.hom = eqToHom P.base_eq.symm := by
  have := P.isHomLift
  refine (IsHomLift.fac' (ClassicalPrestack.base k).p (𝟙 (X.p.obj P.fst)) P.iso.hom).trans ?_
  rw [Category.id_comp, eqToHom_trans]
  rfl

/-- A point of a product is determined by its components. -/
theorem prod_point_ext {P Q : (X.prod Y).obj} (h₁ : P.fst = Q.fst) (h₂ : P.snd = Q.snd) :
    P = Q := by
  have h₃ := prod_iso_hom P
  have h₄ := prod_iso_hom Q
  obtain ⟨a, b, i, hi⟩ := P
  obtain ⟨a', b', i', hi'⟩ := Q
  obtain rfl : a = a' := h₁
  obtain rfl : b = b' := h₂
  obtain rfl : i = i' := Iso.ext (h₃.trans h₄.symm)
  rfl

/-- A morphism to a product of prestacks in groupoids is a pair of morphisms to the factors. -/
theorem existsUnique_prodLift (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∃! L : W.toBasedCategory ⥤ᵇ (X.prod Y).toBasedCategory,
      L.comp (ClassicalPrestack.fiberProductFst X.toFinal Y.toFinal) = F ∧
        L.comp (ClassicalPrestack.fiberProductSnd X.toFinal Y.toFinal) = G := by
  refine ⟨ClassicalPrestack.prodLift F G, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨L, hL⟩ ⟨h₁, h₂⟩
  replace h₁ := congrArg BasedFunctor.toFunctor h₁
  replace h₂ := congrArg BasedFunctor.toFunctor h₂
  obtain rfl : L = (ClassicalPrestack.prodLift F G).toFunctor := by
    refine CategoryTheory.Functor.ext (fun w => prod_point_ext (Functor.congr_obj h₁ w)
      (Functor.congr_obj h₂ w)) fun w w' f => ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_
    · refine (Functor.congr_hom h₁ f).trans (Eq.symm ?_)
      change (ClassicalPrestack.fiberProductFst X.toFinal Y.toFinal).map (_ ≫ _ ≫ _) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
    · refine (Functor.congr_hom h₂ f).trans (Eq.symm ?_)
      change (ClassicalPrestack.fiberProductSnd X.toFinal Y.toFinal).map (_ ≫ _ ≫ _) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
  rfl

end Product

end SatakeTheory.DerivedFoundations
