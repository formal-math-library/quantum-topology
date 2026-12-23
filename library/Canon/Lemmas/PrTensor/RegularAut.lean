/-
The regular central functor on morphisms of the first factor, and representations on which a
group element does not act by the identity.
-/
import Canon.Lemmas.PrTensor.CentralAut
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.TwistedRep

/-!
# Automorphisms of the regular central functor

For a braided category `C`, the functor `(x, y) ↦ (x, β_{x,-}) ⊗ (y, β_{-,y}⁻¹)` to the
Drinfeld centre sends a morphism `(f, 𝟙_y)` to `f ⊗ y`. Hence it sends `(f, 𝟙)` to the
identity only when `f` is the identity, and the automorphism of this central functor given
by a natural automorphism `τ` of the identity functor of `C` is not the identity as soon as
some `τ_x` is not the identity.

For a commutative group `G`, an element `z ≠ 1` does not act by the identity on the
representation of `G` on the functions on `G`, so the automorphism of the identity functor of
the category of representations given by `z` is not the identity.

## Main results

* `PrTensorLemmas.regularFunctor_map_mkHom_f`, `PrTensorLemmas.regularFunctor_map_mkHom_ne_id`.
* `PrTensorLemmas.functionRep_ρ_ne_id`,
  `PrTensorLemmas.actionCentralAut_hom_app_functionRep_ne_id`.
-/

universe v u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory BraidedCategory

section RegularFunctor

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The regular central functor sends a morphism `(f, 𝟙_y)` to `f ⊗ y`. -/
theorem regularFunctor_map_mkHom_f {x x' : C} (f : x ⟶ x') (y : C) :
    ((regularFunctor C).map (Prod.mkHom f (𝟙 y))).f = f ▷ y := by
  rw [← MonoidalCategory.tensorHom_id]
  rfl

/-- The regular central functor does not send `(f, 𝟙)` to the identity when the endomorphism
`f` is not the identity. -/
theorem regularFunctor_map_mkHom_ne_id {x : C} (f : x ⟶ x) (hf : f ≠ 𝟙 x) :
    (regularFunctor C).map (Prod.mkHom f (𝟙 (𝟙_ C))) ≠ 𝟙 ((regularFunctor C).obj (x, 𝟙_ C)) := by
  intro h
  have h1 := congrArg Center.Hom.f h
  rw [regularFunctor_map_mkHom_f] at h1
  have h2 : f ▷ 𝟙_ C = 𝟙 (x ⊗ 𝟙_ C) := h1
  apply hf
  have h3 := MonoidalCategory.rightUnitor_naturality f
  rw [h2, Category.id_comp] at h3
  exact (cancel_epi (ρ_ x).hom).1 (h3.symm.trans (Category.comp_id _).symm)

/-- The regular central functor sends the double braiding of `(x, 𝟙)` and `(x', 𝟙)`, for
the braiding on the first factor and the reversed braiding on the second, to the double
braiding of `x` and `x'` tensored with `𝟙 ⊗ 𝟙`. -/
theorem regularFunctor_map_braiding_comp_f (x x' : C) :
    ((regularFunctor C).map
          (Prod.mkHom (β_ x x').hom (β_ (𝟙_ C) (𝟙_ C)).inv :
            ((x ⊗ x', 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C)) ≫
        (regularFunctor C).map
          (Prod.mkHom (β_ x' x).hom (β_ (𝟙_ C) (𝟙_ C)).inv :
            ((x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x ⊗ x', 𝟙_ C ⊗ 𝟙_ C))).f =
      ((β_ x x').hom ≫ (β_ x' x).hom) ▷ (𝟙_ C ⊗ 𝟙_ C) := by
  have h : (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_inv_tensorUnit_left, ← MonoidalCategory.unitors_equal, Iso.hom_inv_id]
  rw [h, ← Functor.map_comp]
  have h2 : (Prod.mkHom (β_ x x').hom (𝟙 (𝟙_ C ⊗ 𝟙_ C)) :
      ((x ⊗ x', 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C)) ≫
      (Prod.mkHom (β_ x' x).hom (𝟙 (𝟙_ C ⊗ 𝟙_ C)) :
        ((x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x ⊗ x', 𝟙_ C ⊗ 𝟙_ C)) =
      Prod.mkHom ((β_ x x').hom ≫ (β_ x' x).hom) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) := by
    ext
    · rfl
    · exact Category.comp_id _
  rw [h2, regularFunctor_map_mkHom_f]

/-- If the double braiding of `x` and `x'` is not the identity, neither is the image under
the regular central functor of the double braiding of `(x, 𝟙)` and `(x', 𝟙)`, even after
tensoring on the left with the unit object. -/
theorem whiskerLeft_regularFunctor_map_braiding_comp_ne_id {x x' : C}
    (h : (β_ x x').hom ≫ (β_ x' x).hom ≠ 𝟙 (x ⊗ x')) :
    𝟙_ C ◁ ((regularFunctor C).map
          (Prod.mkHom (β_ x x').hom (β_ (𝟙_ C) (𝟙_ C)).inv :
            ((x ⊗ x', 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C)) ≫
        (regularFunctor C).map
          (Prod.mkHom (β_ x' x).hom (β_ (𝟙_ C) (𝟙_ C)).inv :
            ((x' ⊗ x, 𝟙_ C ⊗ 𝟙_ C) : C × C) ⟶ (x ⊗ x', 𝟙_ C ⊗ 𝟙_ C))).f ≠
      𝟙 (𝟙_ C ⊗ ((x ⊗ x') ⊗ (𝟙_ C ⊗ 𝟙_ C))) := by
  intro h'
  rw [regularFunctor_map_braiding_comp_f] at h'
  exact h (TensorCat.eq_id_of_whiskerLeft_whiskerRight_eq_id (Iso.refl _) (λ_ (𝟙_ C)) _ h')

end RegularFunctor

section FunctionRep

variable (k : Type u) [Field k] (G : Type)

/-- An element other than `1` of a monoid does not act by the identity on the functions on
the monoid. -/
theorem functionRep_ρ_ne_id [Monoid G] {a : G} (ha : a ≠ 1) :
    (functionRep k G).ρ a ≠ 𝟙 (functionRep k G).V := by
  classical
  intro h
  have h1 : ((functionRep k G).ρ a).hom (Pi.single (1 : G) (1 : k)) 1 =
      (Pi.single (1 : G) (1 : k) : G → k) 1 := by
    rw [h]
    rfl
  rw [functionRep_ρ_apply, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne ha] at h1
  exact zero_ne_one h1

/-- For a commutative group `G` and `z ≠ 1`, the automorphism of the identity functor of the
representations of `G` given by `z` is not the identity on the functions on `G`. -/
theorem actionCentralAut_hom_app_functionRep_ne_id [CommGroup G] {z : G} (hz : z ≠ 1) :
    (actionCentralAut (ModuleCat.{u} k) z).hom.app (functionRep k G) ≠ 𝟙 _ := by
  intro h
  exact functionRep_ρ_ne_id k G hz (congrArg Action.Hom.hom h)

end FunctionRep

end PrTensorLemmas
