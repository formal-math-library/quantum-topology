import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Published3.TensorCat.BalancedComposition

/-!
# Composition of balanced functors with a composite and with the identity

The proofs name two isomorphisms with identity components: a balanced functor followed by a
composite of right exact functors is the balanced functor followed by one functor, then the other,
and a balanced functor followed by the identity is the functor itself.  For the official
composition these are equalities, and the isomorphisms of the proofs are the identities.

## Main results

* `Published3.Links.BalancedCoherence.mapIso_postcompObjCompIso`
* `Published3.Links.BalancedCoherence.mapIso_postcompObjIdIso`
-/

universe w v u

namespace Published3.Links.BalancedCoherence

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]

/-- The official composition of a balanced functor with a right exact functor. -/
abbrev compose (B : BalancedFunctor k C M N P) (F : (rightExactLinear k P Q).FullSubcategory) :
    BalancedFunctor k C M N Q :=
  ((balancedComposition k C M N P Q).obj B).obj F

/-- The official composition with a composite is the composition with one functor, then the
other. -/
theorem compose_compose (B : BalancedFunctor k C M N P)
    (F : (rightExactLinear k P Q).FullSubcategory) (G : (rightExactLinear k Q R).FullSubcategory) :
    compose (compose B F) G = compose B ⟨F.obj ⋙ G.obj, F.property.comp G.property⟩ :=
  rfl

/-- The official composition with the identity changes nothing. -/
theorem compose_id (B : BalancedFunctor k C M N P) (h : IsRightExactLinear k (𝟭 P)) :
    compose B ⟨𝟭 P, h⟩ = B :=
  rfl

/-- The isomorphism of the proofs between a balanced functor followed by a composite and the functor
followed by one functor, then the other, is the identity of the official composition. -/
theorem mapIso_postcompObjCompIso (B : Canon.BalancedFunctor k C M N P)
    (F : (rightExactLinear k P Q).FullSubcategory) (G : (rightExactLinear k Q R).FullSubcategory)
    (h : Canon.IsRightExactLinear k (F.obj ⋙ G.obj)) :
    (BalancedFunctor.otherEquivalence k C M N R).inverse.mapIso
      (B.postcompObjCompIso ((BalancedFunctor.rightExactLinearEquivalence k P Q).functor.obj F)
        ((BalancedFunctor.rightExactLinearEquivalence k Q R).functor.obj G) h) =
      Iso.refl (((balancedComposition k C M N Q R).obj
        (((balancedComposition k C M N P Q).obj (BalancedFunctor.ofOther B)).obj F)).obj G) :=
  rfl

/-- The isomorphism of the proofs between a balanced functor followed by the identity and the
functor itself is the identity of the official composition. -/
theorem mapIso_postcompObjIdIso (B : Canon.BalancedFunctor k C M N P)
    (h : Canon.IsRightExactLinear k (𝟭 P)) (h' : IsRightExactLinear k (𝟭 P)) :
    (BalancedFunctor.otherEquivalence k C M N P).inverse.mapIso (B.postcompObjIdIso h) =
      Iso.refl (((balancedComposition k C M N P P).obj (BalancedFunctor.ofOther B)).obj
        ⟨𝟭 P, h'⟩) :=
  rfl

end Published3.Links.BalancedCoherence
