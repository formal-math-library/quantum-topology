/-
Bimodule transformations out of a composite of bimodule categories.
-/
import Canon.Lemmas.TensorCat.InducedTransformationExistence

/-!
# Bimodule transformations out of a composite

Let `c` present `P` as a composite of `M` and `N`, and let `H`, `H' : P ⟶ P'` be bimodule functors.
Natural families `H (m ⊠ n) ⟶ H' (m ⊠ n)` that are balanced and commute with the outer actions come
from bimodule transformations `H ⟶ H'` (`TensorCat.FinBimodCat.Composite.exists_hom_app_eq`).
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P P' : FinBimodCat k A C} (c : Composite M N P)

/-- Balanced families that commute with the outer actions come from bimodule transformations. -/
theorem exists_hom_app_eq {H H' : P ⟶ P'}
    {θ : ∀ (m : M.carrier) (n : N.carrier), H.toFunctor.obj ((c.functor.functor.obj m).obj n) ⟶
      H'.toFunctor.obj ((c.functor.functor.obj m).obj n)}
    (h₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      H.toFunctor.map ((c.functor.functor.map f).app n) ≫ θ m' n =
        θ m n ≫ H'.toFunctor.map ((c.functor.functor.map f).app n))
    (h₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      H.toFunctor.map ((c.functor.functor.obj m).map g) ≫ θ m n' =
        θ m n ≫ H'.toFunctor.map ((c.functor.functor.obj m).map g))
    (hb : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      H.toFunctor.map (c.functor.balancing m b n).hom ≫ θ m (b ⊙ₗ n) =
        θ (m ⊙ᵣ b) n ≫ H'.toFunctor.map (c.functor.balancing m b n).hom)
    (hl : ∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
      H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫ a ⊴ₗ θ m n =
        θ (a ⊙ₗ m) n ≫ H'.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          δₗ H'.toFunctor a ((c.functor.functor.obj m).obj n))
    (hr : ∀ (m : M.carrier) (n : N.carrier) (x : C.carrier),
      H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫ θ m n ⊵ᵣ x =
        θ m (n ⊙ᵣ x) ≫ H'.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          δᵣ H'.toFunctor ((c.functor.functor.obj m).obj n) x) :
    ∃ γ : H ⟶ H', ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) = θ m n := by
  obtain ⟨γ, hγ⟩ := c.isRelativeDeligneProduct.exists_natTrans P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear θ
    (fun {m m' n n'} f g => by
      rw [Functor.map_comp, Category.assoc, h₂, reassoc_of% (h₁ f n), Functor.map_comp])
    hb
  refine ⟨⟨γ, fun a p => ?_, fun p x => ?_⟩, hγ⟩
  · let ν₁ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ a ⊴ₗ γ.app p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ a ⊴ₗ γ.app p' =
            (δₗ H.toFunctor a p ≫ a ⊴ₗ γ.app p) ≫ a ⊴ₗ H'.toFunctor.map f
          rw [δₗ_naturality_right_assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalLeftAction.actionHomRight_comp, γ.naturality] }
    let ν₂ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => γ.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ γ.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (γ.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ a ⊴ₗ H'.toFunctor.map f
          rw [γ.naturality_assoc, Category.assoc, δₗ_naturality_right] }
    have hν : ν₁ = ν₂ := by
      refine c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
        ((P.leftAction_bilinear.1 a).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.leftAction_bilinear.1 a)) (fun m n => ?_)
      change δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
          a ⊴ₗ γ.app ((c.functor.functor.obj m).obj n) =
        γ.app (a ⊙ₗ (c.functor.functor.obj m).obj n) ≫
          δₗ H'.toFunctor a ((c.functor.functor.obj m).obj n)
      have hn : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          γ.app (a ⊙ₗ (c.functor.functor.obj m).obj n) =
          γ.app ((c.functor.functor.obj (a ⊙ₗ m)).obj n) ≫
            H'.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) :=
        γ.naturality (δₗ (c.functor.functor.flip.obj n) a m)
      rw [← cancel_epi (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m)),
        reassoc_of% hn, hγ, hγ]
      exact hl a m n
    exact congrArg (fun ν => ν.app p) hν
  · let ν₁ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => δᵣ H.toFunctor p x ≫ γ.app p ⊵ᵣ x
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ δᵣ H.toFunctor p' x ≫ γ.app p' ⊵ᵣ x =
            (δᵣ H.toFunctor p x ≫ γ.app p ⊵ᵣ x) ≫ H'.toFunctor.map f ⊵ᵣ x
          rw [δᵣ_naturality_left_assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
            ← MonoidalRightAction.comp_actionHomLeft, γ.naturality] }
    let ν₂ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => γ.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ γ.app (p' ⊙ᵣ x) ≫ δᵣ H'.toFunctor p' x =
            (γ.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x) ≫ H'.toFunctor.map f ⊵ᵣ x
          rw [γ.naturality_assoc, Category.assoc, δᵣ_naturality_left] }
    have hν : ν₁ = ν₂ := by
      refine c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
        ((P.rightAction_bilinear.1 x).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.rightAction_bilinear.1 x)) (fun m n => ?_)
      change δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫
          γ.app ((c.functor.functor.obj m).obj n) ⊵ᵣ x =
        γ.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) ≫
          δᵣ H'.toFunctor ((c.functor.functor.obj m).obj n) x
      have hn : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          γ.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) =
          γ.app ((c.functor.functor.obj m).obj (n ⊙ᵣ x)) ≫
            H'.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) :=
        γ.naturality (δᵣ (c.functor.functor.obj m) n x)
      rw [← cancel_epi (H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x)),
        reassoc_of% hn, hγ, hγ]
      exact hr m n x
    exact congrArg (fun ν => ν.app p) hν

end TensorCat.FinBimodCat.Composite
