/-
The half-braidings of a tensor product of two pairs of inflated representations, through those of
the pairs.
-/
import Canon.Lemmas.PrTensor.HalfBraidingTwist
import Canon.Lemmas.PrTensor.InflatedFunctor

/-!
# The inverse tensorators of the two central functors of the Klein four-group

The functors `inflFlipFunctor k` and `inflKleinFunctor k` from pairs of representations of the
group of signs to the Drinfeld centre of the representations of the Klein four-group have the same
inverse tensorators (`inflFlipFunctor_δ_f`, `inflKleinFunctor_δ_f`). So the half-braidings of both
at a tensor product of two pairs come from those at the pairs by the same formula
(`inflFlipHalfBraiding_tensor`, `inflKleinHalfBraiding_tensor`).
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.OplaxMonoidal

universe u

section General

variable {E : Type*} [Category* E]

/-- A left inverse of a morphism is equal to a right inverse of it. -/
theorem eq_of_comp_eq_id {x y : E} {a b : x ⟶ y} {a' b' : y ⟶ x} (h : a = b)
    (ha : a' ≫ a = 𝟙 y) (hb : b ≫ b' = 𝟙 x) : a' = b' := by
  rw [← Category.comp_id a', ← hb, ← h, reassoc_of% ha]

/-- The half-braidings of the Drinfeld centre are natural in both variables. -/
theorem tensorHom_comp_halfBraiding [MonoidalCategory E] {X Y : Center E} (f : X ⟶ Y) {m m' : E}
    (g : m ⟶ m') : (f.f ⊗ₘ g) ≫ (Y.2.β m').hom = (X.2.β m).hom ≫ (g ⊗ₘ f.f) := by
  rw [tensorHom_def', Category.assoc, f.comm, reassoc_of% X.2.naturality g, ← tensorHom_def]

end General

variable (k : Type u) [Field k] (p q : Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ)
  (m : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))

/-- The inverse tensorator of `inflFlipFunctor k` is, on underlying morphisms, the exchange of the
two middle factors by the flip. -/
theorem inflFlipFunctor_δ_f :
    (@δ _ _ _ _ _ _ (inflFlipFunctor k) (inflFlipFunctorMonoidal k).toOplaxMonoidal p q).f =
      @tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
        ((inflSnd k).obj q.2) :=
  eq_of_comp_eq_id (inflFlipFunctor_μ_f k p q)
    (congrArg Center.Hom.f (@Functor.Monoidal.δ_μ _ _ _ _ _ _ (inflFlipFunctor k)
      (inflFlipFunctorMonoidal k) p q))
    (@tensorμ_tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) _ _ _ _)

/-- The half-braiding of the flip with a tensor product of two pairs, through those of the
pairs. -/
theorem inflFlipHalfBraiding_tensor :
    ((inflFlipHalfBraiding k (p ⊗ q).1 (p ⊗ q).2).β m).hom =
      (@tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
        ((inflSnd k).obj q.2) ▷ m) ≫
        (α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2) m).hom ≫
        (((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) ◁
          ((inflFlipHalfBraiding k q.1 q.2).β m).hom) ≫
        (α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) m
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).inv ≫
        (((inflFlipHalfBraiding k p.1 p.2).β m).hom ▷
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)) ≫
        (α_ m ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).hom ≫
        (m ◁ @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
          ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
          ((inflSnd k).obj q.2)) := by
  have h := @halfBraiding_tensor_eq _ _ _ _ _ _ (inflFlipFunctor k) (inflFlipFunctorMonoidal k)
    p q m
  rw [inflFlipFunctor_δ_f, inflFlipFunctor_μ_f] at h
  exact h

variable [NeZero (2 : k)]

/-- The inverse tensorator of `inflKleinFunctor k` is, on underlying morphisms, the exchange of the
two middle factors by the flip: the same as for `inflFlipFunctor k`. -/
theorem inflKleinFunctor_δ_f :
    (@δ _ _ _ _ _ _ (inflKleinFunctor k) (inflKleinFunctorMonoidal k).toOplaxMonoidal p q).f =
      @tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
        ((inflSnd k).obj q.2) :=
  eq_of_comp_eq_id (inflKleinFunctor_μ_f k p q)
    (congrArg Center.Hom.f (@Functor.Monoidal.δ_μ _ _ _ _ _ _ (inflKleinFunctor k)
      (inflKleinFunctorMonoidal k) p q))
    (@tensorμ_tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) _ _ _ _)

/-- The half-braiding of the twisted braiding with a tensor product of two pairs, through those of
the pairs. -/
theorem inflKleinHalfBraiding_tensor :
    ((inflKleinHalfBraiding k (p ⊗ q).1 (p ⊗ q).2).β m).hom =
      (@tensorδ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
        ((inflSnd k).obj q.2) ▷ m) ≫
        (α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2) m).hom ≫
        (((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) ◁
          ((inflKleinHalfBraiding k q.1 q.2).β m).hom) ≫
        (α_ ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2) m
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).inv ≫
        (((inflKleinHalfBraiding k p.1 p.2).β m).hom ▷
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)) ≫
        (α_ m ((inflSnd k).obj p.1 ⊗ (inflSnd k).obj p.2)
          ((inflSnd k).obj q.1 ⊗ (inflSnd k).obj q.2)).hom ≫
        (m ◁ @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
          ((inflSnd k).obj p.1) ((inflSnd k).obj p.2) ((inflSnd k).obj q.1)
          ((inflSnd k).obj q.2)) := by
  have h := @halfBraiding_tensor_eq _ _ _ _ _ _ (inflKleinFunctor k) (inflKleinFunctorMonoidal k)
    p q m
  rw [inflKleinFunctor_δ_f, inflKleinFunctor_μ_f] at h
  exact h

end PrTensorLemmas
