import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Action
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.Flip

/-!
# Componentwise right actions of a product of tensor categories

The mirror of the componentwise left actions: a product of tensor categories acts from the right
on a Deligne–Kelly product of categories acted on from the right by the factors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [Field k] {C D P : TensorCat.{w, w, w + 1} k}
  {M N Z : PresentableLinearCategory.{w, w, w + 1} k}
  [MonoidalRightAction C.carrier M.carrier] [MonoidalRightAction D.carrier N.carrier]
  {box : M.carrier × N.carrier ⥤ Z.carrier}

/-- A product of tensor categories acts from the right on a product of categories acted on by the
factors, and pairs act on pairs componentwise. -/
theorem TensorCatProduct.exists_rightAction (π : TensorCatProduct C D P)
    (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (hM : ∀ c : C.carrier, IsCocontinuousLinear k (actionRight M.carrier c))
    (hM' : ∀ m : M.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft C.carrier m))
    (hN : ∀ d : D.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight N.carrier d))
    (hN' : ∀ n : N.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft D.carrier n)) :
    ∃ _ : MonoidalRightAction P.carrier Z.carrier,
      (∀ p : P.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight Z.carrier p)) ∧
      (∀ z : Z.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionLeft P.carrier z)) ∧
      ∃ κ : ∀ (m : M.carrier) (n : N.carrier) (q : C.carrier × D.carrier),
          box.obj (m, n) ⊙ᵣ π.box.obj q ≅ box.obj (m ⊙ᵣ q.1, n ⊙ᵣ q.2),
        (∀ {m m'} (g : m ⟶ m') {n n'} (g' : n ⟶ n') {q q'} (f : q ⟶ q'),
          (box.map (g ×ₘ g') ⊙ᵣₘ π.box.map f) ≫ (κ m' n' q').hom =
            (κ m n q).hom ≫ box.map ((g ⊙ᵣₘ f.1) ×ₘ (g' ⊙ᵣₘ f.2))) ∧
        (∀ m n q q', (κ m n (q ⊗ q')).hom ≫
            box.map ((αᵣ m q.1 q'.1).hom ×ₘ (αᵣ n q.2 q'.2).hom) =
          _ ⊴ᵣ δ π.box q q' ≫ (αᵣ _ _ _).hom ≫ (κ m n q).hom ⊵ᵣ π.box.obj q' ≫
            (κ _ _ q').hom) ∧
        ∀ m n, (κ m n (𝟙_ _)).hom ≫ box.map ((ρᵣ m).hom ×ₘ (ρᵣ n).hom) =
          _ ⊴ᵣ η π.box ≫ (ρᵣ _).hom := by
  let : MonoidalLeftAction C.mop.carrier M.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction C.carrier M.carrier
  let : MonoidalLeftAction D.mop.carrier N.carrier :=
    MonoidalLeftAction.monoidalOppositeLeftAction D.carrier N.carrier
  obtain ⟨A, hA, hA', ι, hι, hι₂, hι₀⟩ := π.mop.exists_action (M := M) (N := N) h
    (fun c ↦ (hM c.unmop :)) (fun m ↦ ((hM' m).unmop_comp :)) (fun d ↦ (hN d.unmop :))
    (fun n ↦ ((hN' n).unmop_comp :))
  let R : MonoidalRightAction P.carrier Z.carrier :=
    @MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction P.carrier Z.carrier _ _ _ A
  refine ⟨R, fun p ↦ (hA (MonoidalOpposite.mop p) :), fun z ↦ ((hA' z).mop_comp :),
    fun m n q ↦ ι (MonoidalOpposite.mop q.1, MonoidalOpposite.mop q.2) (m, n),
    fun {m m'} g {n n'} g' {q q'} f ↦ ?_,
    fun m n q q' ↦ ?_, fun m n ↦ ?_⟩
  · exact hι (x := (MonoidalOpposite.mop q.1, MonoidalOpposite.mop q.2))
      (x' := (MonoidalOpposite.mop q'.1, MonoidalOpposite.mop q'.2)) (f.1.mop ×ₘ f.2.mop)
      (y := (m, n)) (y' := (m', n')) (g ×ₘ g')
  · exact hι₂ (MonoidalOpposite.mop q'.1, MonoidalOpposite.mop q'.2)
      (MonoidalOpposite.mop q.1, MonoidalOpposite.mop q.2) (m, n)
  · exact hι₀ (m, n)

end Canon
