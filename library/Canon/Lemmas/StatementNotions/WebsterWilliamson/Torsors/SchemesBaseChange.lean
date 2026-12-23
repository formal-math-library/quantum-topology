import Canon.Lemmas.AlgebraicGeometry.StackBaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesSite
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# The lisse-étale site of a base change

An isomorphism of schemes `Z ≅ Z'` over `B` gives an equivalence between the lisse-étale sites of
the base changes to `Z` and `Z'` of a stack over `B`. For the Frobenius automorphism of the spectrum
of an algebraic closure of a finite field this is the action of Frobenius on the schemes that are
smooth over the base change of the stack.

## Main definitions

* `WebsterWilliamson.SmoothOver.map p σ`: the functor given by an isomorphism `σ`.
-/

open AlgebraicGeometry CategoryTheory Functor

universe w v u

namespace WebsterWilliamson.SmoothOver

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over B) {Z Z' : Over B}
  (σ : Z ≅ Z')

/-- The functor between the schemes with a smooth morphism to the base changes of a stack that is
given by an isomorphism of the bases. It only changes the morphism of a scheme to the base. -/
abbrev map : SmoothOver (p.baseProjection Z) ⥤ SmoothOver (p.baseProjection Z') :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CostructuredArrow.map σ.hom) fun x ↦ x.property.map σ

instance : (map p σ).IsEquivalence :=
  have : (CostructuredArrow.map (S := p) σ.hom).IsEquivalence :=
    (CostructuredArrow.mapIso σ).isEquivalence_functor
  { essSurj := ⟨fun y ↦ ⟨⟨(CostructuredArrow.map σ.inv).obj y.obj, y.property.map σ.symm⟩,
      ⟨eqToIso (ObjectProperty.FullSubcategory.ext (by
        change (CostructuredArrow.map σ.hom).obj ((CostructuredArrow.map σ.inv).obj y.obj) = y.obj
        rw [← CostructuredArrow.map_comp, σ.inv_hom_id, CostructuredArrow.map_id]))⟩⟩⟩ }

variable [p.IsFiberedInGroupoids]

instance : (map p σ).IsContinuous (topology _) (topology _) :=
  IsCoverDense.isContinuous _ _ _ ⟨fun {_ S} hS P ↦ by
    obtain ⟨x, f, hf, hf', hP⟩ := hS P
    exact ⟨_, (map p σ).map f, S.image_mem_functorPushforward _ hf, hf', hP⟩⟩

end WebsterWilliamson.SmoothOver
