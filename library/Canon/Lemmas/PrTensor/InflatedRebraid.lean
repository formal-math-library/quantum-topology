/-
The half-braidings of the twisted braiding on the central functor of the flip of the
representations of the Klein four-group.
-/
import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.Lemmas.PrTensor.Rebraid

/-!
# The flip central functor with the half-braidings of the twisted braiding

The central functors `inflFlipFunctor k` and `inflKleinFunctor k` from pairs of
representations of the group of signs to the Drinfeld centre of the representations of the
Klein four-group have the same underlying objects, morphisms, unit map and tensorators. So
the half-braidings `inflKleinHalfBraiding k x y` of the second are half-braidings of the
values of the first with which its underlying morphisms (`inflKleinHalfBraiding_comm_map`),
unit map (`inflKleinHalfBraiding_comm_ε`) and tensorators (`inflKleinHalfBraiding_comm_μ`)
commute and for which the braiding condition holds (`inflKleinHalfBraiding_braided`): the
hypotheses of `PrTensorLemmas.rebraid` and `PrTensorLemmas.rebraidMonoidal`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal

universe u

variable (k : Type u) [Field k] [NeZero (2 : k)]

attribute [local instance] inflFlipFunctorMonoidal

/-- The underlying morphisms of the values of `inflFlipFunctor k` commute with the
half-braidings of the twisted braiding. -/
theorem inflKleinHalfBraiding_comm_map
    {p q : Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ} (f : p ⟶ q)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    (((inflFlipFunctor k).map f).f ▷ U) ≫ ((inflKleinHalfBraiding k q.1 q.2).β U).hom =
      ((inflKleinHalfBraiding k p.1 p.2).β U).hom ≫ (U ◁ ((inflFlipFunctor k).map f).f) := by
  have h : (((inflSnd k).map f.1 ⊗ₘ (inflSnd k).map f.2) ▷ U) ≫
      ((inflKleinHalfBraiding k q.1 q.2).β U).hom =
      ((inflKleinHalfBraiding k p.1 p.2).β U).hom ≫
        (U ◁ ((inflSnd k).map f.1 ⊗ₘ (inflSnd k).map f.2)) :=
    ((inflKleinFunctor k).map f).comm U
  exact h

/-- The underlying morphism of the unit map of `inflFlipFunctor k` commutes with the
half-braidings of the unit object and of the twisted braiding. -/
theorem inflKleinHalfBraiding_comm_ε (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((ε (inflFlipFunctor k)).f ▷ U) ≫
        ((inflKleinHalfBraiding k (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))
          (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))).β U).hom =
      ((𝟙_ (Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).2.β U).hom ≫
        (U ◁ (ε (inflFlipFunctor k)).f) := by
  have h := (@ε _ _ _ _ _ _ (inflKleinFunctor k)
    (inflKleinFunctorMonoidal k).toLaxMonoidal).comm U
  rw [inflKleinFunctor_ε_f] at h
  have h' : ((λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv ▷ U) ≫
      ((inflKleinHalfBraiding k (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))
        (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))).β U).hom =
      ((𝟙_ (Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).2.β U).hom ≫
        (U ◁ (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv) := h
  rw [inflFlipFunctor_ε_f]
  exact h'

/-- The underlying morphisms of the tensorators of `inflFlipFunctor k` commute with the
half-braidings of the twisted braiding. -/
theorem inflKleinHalfBraiding_comm_μ
    (p q : Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((μ (inflFlipFunctor k) p q).f ▷ U) ≫
        ((inflKleinHalfBraiding k (p ⊗ q).1 (p ⊗ q).2).β U).hom =
      ((α_ ((inflFlipFunctor k).obj p).1 ((inflFlipFunctor k).obj q).1 U).hom ≫
        (((inflFlipFunctor k).obj p).1 ◁ ((inflKleinHalfBraiding k q.1 q.2).β U).hom) ≫
          (α_ ((inflFlipFunctor k).obj p).1 U ((inflFlipFunctor k).obj q).1).inv ≫
            (((inflKleinHalfBraiding k p.1 p.2).β U).hom ▷ ((inflFlipFunctor k).obj q).1) ≫
              (α_ U ((inflFlipFunctor k).obj p).1 ((inflFlipFunctor k).obj q).1).hom) ≫
        (U ◁ (μ (inflFlipFunctor k) p q).f) := by
  have h := (@μ _ _ _ _ _ _ (inflKleinFunctor k)
    (inflKleinFunctorMonoidal k).toLaxMonoidal p q).comm U
  rw [inflKleinFunctor_μ_f] at h
  have h' : (@tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
        ((inflSnd k).obj q.2) ▷ U) ≫
      ((inflKleinHalfBraiding k (p ⊗ q).1 (p ⊗ q).2).β U).hom =
      ((α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2) U).hom ≫
        (((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) ◁
          ((inflKleinHalfBraiding k q.1 q.2).β U).hom) ≫
          (α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) U
            ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).inv ≫
            (((inflKleinHalfBraiding k p.1 p.2).β U).hom ▷
              ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)) ≫
              (α_ U ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
                ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).hom) ≫
        (U ◁ @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
          ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
          ((inflSnd k).obj q.2)) := h
  rw [inflFlipFunctor_μ_f]
  exact h'

/-- The tensorators of `inflFlipFunctor k` intertwine the images of the pairs of a flip and
an inverse flip with the half-braidings of the twisted braiding. -/
theorem inflKleinHalfBraiding_braided (X X' Y Y' : Action (ModuleCat.{u} k) ℤˣ) :
    (μ (inflFlipFunctor k) (X, Y) (X', Y')).f ≫
        ((inflFlipFunctor k).map (Prod.mkHom (β_ X X').hom
          (@BraidedCategory.braiding _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) ℤˣ))
            Y Y').hom)).f =
      ((inflKleinHalfBraiding k X Y).β ((inflFlipFunctor k).obj (X', Y')).1).hom ≫
        (μ (inflFlipFunctor k) (X', Y') (X, Y)).f := by
  have h := congrArg Center.Hom.f (isProdBraided_inflKleinFunctor k X X' Y Y')
  rw [Center.comp_f, Center.comp_f, inflKleinFunctor_μ_f, inflKleinFunctor_μ_f] at h
  have h' : @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj X) ((inflSnd k).obj Y) ((inflSnd k).obj X') ((inflSnd k).obj Y') ≫
      ((inflSnd k).map (β_ X X').hom ⊗ₘ (inflSnd k).map
        (@BraidedCategory.braiding _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) ℤˣ))
          Y Y').hom) =
      ((inflKleinHalfBraiding k X Y).β ((inflSnd k).obj X' ⊗ (inflSnd k).obj Y')).hom ≫
        @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
          ((inflSnd k).obj X') ((inflSnd k).obj Y') ((inflSnd k).obj X) ((inflSnd k).obj Y) := h
  rw [inflFlipFunctor_μ_f, inflFlipFunctor_μ_f]
  exact h'

/-- The twisted braiding of any representation of the Klein four-group with the inflation of
the unit object is the flip: both are the braiding with the unit object. -/
theorem kleinBraiding_inflSnd_unit (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    (kleinBraiding k).braiding U ((inflSnd k).obj (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))) =
      β_ U ((inflSnd k).obj (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))) :=
  Iso.ext ((@braiding_tensorUnit_right _ _ _ (kleinBraiding k) U).trans
    (braiding_tensorUnit_right U).symm)

/-- On the pairs `(x, 𝟙)` the half-braidings of the twisted braiding are those of the flip. -/
theorem inflKleinHalfBraiding_unit_right (x : Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((inflKleinHalfBraiding k x (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))).β U).hom =
      ((inflFlipHalfBraiding k x (𝟙_ (Action (ModuleCat.{u} k) ℤˣ))).β U).hom := by
  rw [inflKleinHalfBraiding_β_hom, inflFlipHalfBraiding_β_hom, kleinBraiding_inflSnd_unit]

end PrTensorLemmas
