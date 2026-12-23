import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# Squares of points of affine schemes

A 2-fibre product over an affine scheme is a fibre product of points.  The affine scheme of a
coproduct of algebras is the product of their affine schemes.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pointsMap_affine`: 2-fibre products.
* `SatakeTheory.MainEquivalence.isPullback_pointsMap_coproduct`: coproducts of algebras.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open CategoryTheory.Limits (BinaryCofan IsColimit)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd pointsMap
  FiberProductPoint ofFunctorMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- **2-fibre products over an affine scheme** are fibre products of points. -/
theorem isPullback_pointsMap_affine {S : CommAlgCat.{u} k} {T V : ClassicalPrestack k}
    (φ : T.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
    (π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) :
    IsPullback (pointsMap (fiberProductFst φ π)) (pointsMap (fiberProductSnd φ π)) (pointsMap φ)
      (pointsMap π) := by
  have hw := congrArg BasedFunctor.toFunctor (fiberProduct_condition φ π)
  have hi {x : T.obj} {y : V.obj} (h : φ.obj x = π.obj y) :
      (affineBase S).p.IsHomLift (𝟙 (T.p.obj x)) (eqToHom h) :=
    IsHomLift.eqToHom_domain_lift_id h (φ.w_obj x)
  refine isPullback_nerveMap_of_existsUnique hw (fun x y h => ⟨⟨x, y, eqToIso h, hi h⟩, ⟨rfl, rfl⟩,
    fun P hP => fiberProductPoint_ext_affine hP.1 hP.2⟩) fun {P Q} f g h => ⟨⟨f, g, ?_⟩,
      ⟨rfl, rfl⟩, fun t ht => FiberProductPoint.Hom.ext ht.1 ht.2⟩
  have e (P : FiberProductPoint φ π) : P.iso.hom = eqToHom (Functor.congr_obj hw P) :=
    hom_ext_affineBase P.isHomLift (hi _)
  rw [e P, e Q]
  exact (comp_eqToHom_iff _ _ _).2 (h.trans (Category.assoc _ _ _).symm)

/-- **Affine schemes of coproducts** of algebras are products. -/
theorem isPullback_pointsMap_coproduct {A B C : CommAlgCat.{u} k} {j : A ⟶ C} {f : B ⟶ C}
    (h : IsColimit (BinaryCofan.mk j f))
    {α : (affineBase C).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory} (hα : affineMap α = j)
    {β : (affineBase C).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory} (hβ : affineMap β = f) :
    IsPullback (pointsMap α) (pointsMap β) (affineBase A).pointsProjection
      (affineBase B).pointsProjection := by
  have key {A : CommAlgCat.{u} k} {j : A ⟶ C}
      {α : (affineBase C).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
      (hα : affineMap α = j) : α = ofFunctorMap (coyoneda.map j.op) :=
    affineMap_injective (hα.trans ((Category.comp_id _).trans (Category.comp_id _)).symm)
  rw [key hα, key hβ]
  refine isPullback_nerveMap_of_existsUnique rfl ?_ ?_
  · rintro ⟨R, a⟩ ⟨R', b⟩ e
    obtain rfl : R = R' := e
    obtain ⟨c, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' h a b
    refine ⟨⟨R, c⟩, ⟨congrArg (Sigma.mk R) h₁, congrArg (Sigma.mk R) h₂⟩, ?_⟩
    rintro ⟨R', c'⟩ ⟨h₁', h₂'⟩
    obtain ⟨rfl, h₁'⟩ := Sigma.mk.inj h₁'
    refine congrArg (Sigma.mk R') (BinaryCofan.IsColimit.hom_ext h ?_ ?_)
    · exact (eq_of_heq h₁').trans h₁.symm
    · exact (eq_of_heq (Sigma.mk.inj h₂').2).trans h₂.symm
  · rintro ⟨R, c⟩ ⟨R', c'⟩ φ ψ e
    have e' : φ.1 = ψ.1 := e.trans ((Category.id_comp _).trans (Category.comp_id _))
    have h₁ : (j ≫ c) ≫ φ.1 = j ≫ c' := φ.2
    have h₂ : (f ≫ c) ≫ ψ.1 = f ≫ c' := ψ.2
    refine ⟨⟨φ.1, BinaryCofan.IsColimit.hom_ext h ?_ ?_⟩, ⟨rfl, Subtype.ext e'⟩,
      fun t ht => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans h₁
    · exact (Category.assoc _ _ _).symm.trans ((congrArg _ e').trans h₂)
    · have h₃ := congrArg Subtype.val ht.1
      exact Subtype.ext h₃

end SatakeTheory.MainEquivalence

end
