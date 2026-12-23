/-
Natural families of isomorphisms between the two actions of a pair of braided tensor
categories on a bimodule category are determined on the pairs of objects `(x ⊠ x', y ⊠ y')`.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Bimodule
import Canon.PrTensor.Central

/-!
# Centered structures over a product are determined on pairs of pure tensors

Let `C` and `D` be central algebras over braided tensor categories `XX` and `YY` that are
presented as Deligne–Kelly products `X ⊠ X'` and `Y ⊠ Y'`, and let `Z` be a bimodule
category between them. Two families of isomorphisms `F_C (a) ⊙ₗ q ≅ q ⊙ᵣ F_D (a)`, natural
in the pair `a` and in `q`, that agree at all pairs `a = (x ⊠ x', y ⊠ y')` are equal: the
central functors and the actions are cocontinuous and linear in each variable, and the
objects `x ⊠ x'` and `y ⊠ y'` detect natural transformations of such functors.

* `PrTensorLemmas.centering_hom_ext_of_product`: the statement.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg XX YY}
  (Z : BimodCatB C.toTensCat D.toTensCat)
  (η η' : ∀ (a : XX.carrier × YY.bop.carrier) (q : Z.carrier),
    (C.functor.obj a).1 ⊙ₗ q ≅ q ⊙ᵣ (D.functor.obj a).1)

/-- Two natural families of isomorphisms `F_C (u, v) ⊙ₗ q ≅ q ⊙ᵣ F_D (u, v)` that agree, for
a fixed `u`, at all `v = y ⊠ y'` agree at every `v`. -/
theorem centering_hom_ext_right (PY : BrTensCat.Product Y Y' YY)
    (hn : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η a' q').hom = (η a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (hn' : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η' a' q').hom =
        (η' a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (u : XX.carrier) (q : Z.carrier)
    (h : ∀ (y : Y.carrier) (y' : Y'.carrier),
      (η (u, PY.functor.obj (y, y')) q).hom = (η' (u, PY.functor.obj (y, y')) q).hom)
    (v : YY.bop.carrier) : (η (u, v) q).hom = (η' (u, v) q).hom := by
  have := Z.isLocallyPresentable
  let H : YY.carrier ⥤ Z.carrier :=
    (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj u ⋙
      (MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj q
  let H' : YY.carrier ⥤ Z.carrier :=
    (Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)).obj u ⋙
      (MonoidalRightAction.curriedAction D.carrier Z.carrier).flip.obj q
  have hH : IsCocontinuousLinear k H :=
    (C.isCocontinuousBilinear.1 u).comp k (Z.leftAction_bilinear.2 q)
  have hH' : IsCocontinuousLinear k H' :=
    (D.isCocontinuousBilinear.1 u).comp k (Z.rightAction_bilinear.2 q)
  let γ : H ⟶ H' :=
    { app := fun v => (η (u, v) q).hom
      naturality := fun v v' g => by
        have h1 := hn (Prod.mkHom (𝟙 u) g : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u, v'))
          (𝟙 q)
        rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h1
        exact h1 }
  let γ' : H ⟶ H' :=
    { app := fun v => (η' (u, v) q).hom
      naturality := fun v v' g => by
        have h1 := hn' (Prod.mkHom (𝟙 u) g : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u, v'))
          (𝟙 q)
        rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h1
        exact h1 }
  have e : γ = γ' := PY.isDeligneKellyProduct.natTrans_ext hH hH' h
  exact congrArg (fun t => t.app v) e

/-- Two natural families of isomorphisms `F_C (u, v) ⊙ₗ q ≅ q ⊙ᵣ F_D (u, v)` that agree, for
a fixed `v`, at all `u = x ⊠ x'` agree at every `u`. -/
theorem centering_hom_ext_left (PX : BrTensCat.Product X X' XX)
    (hn : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η a' q').hom = (η a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (hn' : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η' a' q').hom =
        (η' a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (v : YY.bop.carrier) (q : Z.carrier)
    (h : ∀ (x : X.carrier) (x' : X'.carrier),
      (η (PX.functor.obj (x, x'), v) q).hom = (η' (PX.functor.obj (x, x'), v) q).hom)
    (u : XX.carrier) : (η (u, v) q).hom = (η' (u, v) q).hom := by
  have := Z.isLocallyPresentable
  let H : XX.carrier ⥤ Z.carrier :=
    (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj v ⋙
      (MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj q
  let H' : XX.carrier ⥤ Z.carrier :=
    (Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)).flip.obj v ⋙
      (MonoidalRightAction.curriedAction D.carrier Z.carrier).flip.obj q
  have hH : IsCocontinuousLinear k H :=
    (C.isCocontinuousBilinear.2 v).comp k (Z.leftAction_bilinear.2 q)
  have hH' : IsCocontinuousLinear k H' :=
    (D.isCocontinuousBilinear.2 v).comp k (Z.rightAction_bilinear.2 q)
  let γ : H ⟶ H' :=
    { app := fun u => (η (u, v) q).hom
      naturality := fun u u' g => by
        have h1 := hn (Prod.mkHom g (𝟙 v) : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u', v))
          (𝟙 q)
        rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h1
        exact h1 }
  let γ' : H ⟶ H' :=
    { app := fun u => (η' (u, v) q).hom
      naturality := fun u u' g => by
        have h1 := hn' (Prod.mkHom g (𝟙 v) : ((u, v) : XX.carrier × YY.bop.carrier) ⟶ (u', v))
          (𝟙 q)
        rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h1
        exact h1 }
  have e : γ = γ' := PX.isDeligneKellyProduct.natTrans_ext hH hH' h
  exact congrArg (fun t => t.app u) e

/-- Two natural families of isomorphisms `F_C (a) ⊙ₗ q ≅ q ⊙ᵣ F_D (a)` that agree at all
pairs `a = (x ⊠ x', y ⊠ y')` are equal. -/
theorem centering_hom_ext_of_product (PX : BrTensCat.Product X X' XX)
    (PY : BrTensCat.Product Y Y' YY)
    (hn : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η a' q').hom = (η a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (hn' : ∀ {a a' : XX.carrier × YY.bop.carrier} {q q' : Z.carrier} (f : a ⟶ a') (g : q ⟶ q'),
      ((C.functor.map f).f ⊙ₗₘ g) ≫ (η' a' q').hom =
        (η' a q).hom ≫ (g ⊙ᵣₘ (D.functor.map f).f))
    (h : ∀ (x : X.carrier) (x' : X'.carrier) (y : Y.carrier) (y' : Y'.carrier) (q : Z.carrier),
      (η (PX.functor.obj (x, x'), PY.functor.obj (y, y')) q).hom =
        (η' (PX.functor.obj (x, x'), PY.functor.obj (y, y')) q).hom)
    (a : XX.carrier × YY.bop.carrier) (q : Z.carrier) : (η a q).hom = (η' a q).hom :=
  centering_hom_ext_left Z η η' PX hn hn' a.2 q
    (fun x x' => centering_hom_ext_right Z η η' PY hn hn' (PX.functor.obj (x, x')) q
      (fun y y' => h x x' y y' q) a.2) a.1

end PrTensorLemmas
