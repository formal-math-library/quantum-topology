/-
A bimodule functor between composites of centered bimodule categories that is induced by two
centered bimodule functors commutes with the centered structures.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CenteredCompositeExistence
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.PrTensor.CenteredComposite

/-!
# Induced functors on composites of centered bimodules are centered

* `PrTensorLemmas.centering_comm_of_isInducedFunctorIso`: a bimodule functor `H₀` between
  composites of centered bimodule categories, with comparison isomorphisms that exhibit it as
  induced by two centered bimodule functors, commutes with the centered structures at the
  objects `m ⊠ n`.
* `PrTensorLemmas.centering_comm_of_isInducedFunctor`: it commutes with them at every object,
  so `H₀` is the underlying bimodule functor of a centered bimodule functor.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- A bimodule functor `H₀` between composites of centered bimodule categories, with
isomorphisms `e m n : H₀ (m ⊠ n) ≅ F m ⊠ G n` that exhibit it as induced by two centered
bimodule functors `F` and `G`, commutes with the centered structures at the objects `m ⊠ n`:
there the centered structures of the composites are given by those of the factors, the
balancings and the lineators, which `e` takes to one another. -/
theorem centering_comm_of_isInducedFunctorIso (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N')
    (H₀ : Q.toBimodCatB ⟶ Q'.toBimodCatB)
    {e : ∀ (m : M.carrier) (n : N.carrier),
      H₀.toBimoduleFunctor.toFunctor.obj ((c.toComposite.functor.functor.obj m).obj n) ≅
        (c'.toComposite.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).obj
          (G.toHom.toBimoduleFunctor.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso c.toComposite.functor c'.toComposite.functor
      F.toHom.toBimoduleFunctor G.toHom.toBimoduleFunctor H₀.toBimoduleFunctor e)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) :
    H₀.toBimoduleFunctor.toFunctor.map
          (Q.centering p ((c.toComposite.functor.functor.obj m).obj n)).hom ≫
        δᵣ H₀.toBimoduleFunctor.toFunctor ((c.toComposite.functor.functor.obj m).obj n)
          (E.functor.obj p).1 =
      δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1
          ((c.toComposite.functor.functor.obj m).obj n) ≫
        (Q'.centering p (H₀.toBimoduleFunctor.toFunctor.obj
          ((c.toComposite.functor.functor.obj m).obj n))).hom := by
  obtain ⟨hnat, hbal, hl, hr⟩ := h
  have hnat₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier),
      H₀.toBimoduleFunctor.toFunctor.map ((c.toComposite.functor.functor.map f).app n) ≫
          (e m' n).hom =
        (e m n).hom ≫ (c'.toComposite.functor.functor.map
          (F.toHom.toBimoduleFunctor.toFunctor.map f)).app
            (G.toHom.toBimoduleFunctor.toFunctor.obj n) := by
    intro m m' f n
    simpa using hnat f (𝟙 n)
  have hnat₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      H₀.toBimoduleFunctor.toFunctor.map ((c.toComposite.functor.functor.obj m).map g) ≫
          (e m n').hom =
        (e m n).hom ≫ (c'.toComposite.functor.functor.obj
          (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
            (G.toHom.toBimoduleFunctor.toFunctor.map g) := by
    intro m n n' g
    simpa using hnat (𝟙 m) g
  have h1 := hr m n (E.functor.obj p).1
  have h2 := hnat₂ m (N.centering p n).hom
  have h3 := congrArg (c'.toComposite.functor.functor.obj
    (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map (G.centering_comm p n)
  have h4 := hbal m (D.functor.obj p).1 n
  have h5 := hnat₁ (M.centering p m).hom n
  have h6 := congrArg (fun t => (c'.toComposite.functor.functor.map t).app
    (G.toHom.toBimoduleFunctor.toFunctor.obj n)) (F.centering_comm p m)
  have h7 := hl (C.functor.obj p).1 m n
  have h8 := CenteredBimod.actionHomRight_comp_centering Q' p (e m n).hom
  have h9 := c'.centering_eq p (F.toHom.toBimoduleFunctor.toFunctor.obj m)
    (G.toHom.toBimoduleFunctor.toFunctor.obj n)
  have h10 := c.centering_eq p m n
  simp only [Functor.map_comp, NatTrans.comp_app] at h3 h6
  have key : H₀.toBimoduleFunctor.toFunctor.map
        (μₗ (c.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m) ≫
      (e ((C.functor.obj p).1 ⊙ₗ m) n).hom ≫
        (c'.toComposite.functor.functor.map
          (δₗ F.toHom.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m)).app
          (G.toHom.toBimoduleFunctor.toFunctor.obj n) =
      δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1
          ((c.toComposite.functor.functor.obj m).obj n) ≫
        ((C.functor.obj p).1 ⊴ₗ (e m n).hom) ≫
          μₗ (c'.toComposite.functor.functor.flip.obj
            (G.toHom.toBimoduleFunctor.toFunctor.obj n)) (C.functor.obj p).1
            (F.toHom.toBimoduleFunctor.toFunctor.obj m) := by
    rw [← cancel_epi (H₀.toBimoduleFunctor.toFunctor.map
      (δₗ (c.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m)),
      ← Functor.map_comp_assoc, Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id,
      Category.id_comp, reassoc_of% h7, Functor.LeftLinear.δₗ_comp_μₗ]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rw [← cancel_mono ((e m n).hom ⊵ᵣ (E.functor.obj p).1), Category.assoc, Category.assoc,
    ← h8, h9, h10]
  simp only [Functor.map_comp, Category.assoc]
  rw [h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6,
    reassoc_of% key]

/-- A cocontinuous bimodule functor between composites of centered bimodule categories that
is induced by two centered bimodule functors commutes with the centered structures, so it is
a centered bimodule functor: both sides of the law are natural transformations between
cocontinuous linear functors, and they agree on the objects `m ⊠ n`. -/
theorem centering_comm_of_isInducedFunctor (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N')
    (H₀ : Q.toBimodCatB ⟶ Q'.toBimodCatB)
    (h : TensorCat.IsInducedFunctor c.toComposite.functor c'.toComposite.functor
      F.toHom.toBimoduleFunctor G.toHom.toBimoduleFunctor H₀.toBimoduleFunctor)
    (p : A.carrier × B.bop.carrier) (q : Q.carrier) :
    H₀.toBimoduleFunctor.toFunctor.map (Q.centering p q).hom ≫
        δᵣ H₀.toBimoduleFunctor.toFunctor q (E.functor.obj p).1 =
      δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
        (Q'.centering p (H₀.toBimoduleFunctor.toFunctor.obj q)).hom := by
  obtain ⟨e, he⟩ := h
  let τ₁ : (MonoidalLeftAction.curriedAction C.carrier Q.carrier).obj (C.functor.obj p).1 ⋙
        H₀.toBimoduleFunctor.toFunctor ⟶
      H₀.toBimoduleFunctor.toFunctor ⋙
        (MonoidalRightAction.curriedAction E.carrier Q'.carrier).obj (E.functor.obj p).1 :=
    { app := fun q => H₀.toBimoduleFunctor.toFunctor.map (Q.centering p q).hom ≫
        δᵣ H₀.toBimoduleFunctor.toFunctor q (E.functor.obj p).1
      naturality := fun q q' g => by
        change H₀.toBimoduleFunctor.toFunctor.map ((C.functor.obj p).1 ⊴ₗ g) ≫
            H₀.toBimoduleFunctor.toFunctor.map (Q.centering p q').hom ≫
              δᵣ H₀.toBimoduleFunctor.toFunctor q' (E.functor.obj p).1 =
          (H₀.toBimoduleFunctor.toFunctor.map (Q.centering p q).hom ≫
              δᵣ H₀.toBimoduleFunctor.toFunctor q (E.functor.obj p).1) ≫
            (H₀.toBimoduleFunctor.toFunctor.map g ⊵ᵣ (E.functor.obj p).1)
        rw [← Functor.map_comp_assoc, CenteredBimod.actionHomRight_comp_centering,
          Functor.map_comp_assoc, δᵣ_naturality_left, Category.assoc] }
  let τ₂ : (MonoidalLeftAction.curriedAction C.carrier Q.carrier).obj (C.functor.obj p).1 ⋙
        H₀.toBimoduleFunctor.toFunctor ⟶
      H₀.toBimoduleFunctor.toFunctor ⋙
        (MonoidalRightAction.curriedAction E.carrier Q'.carrier).obj (E.functor.obj p).1 :=
    { app := fun q => δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
        (Q'.centering p (H₀.toBimoduleFunctor.toFunctor.obj q)).hom
      naturality := fun q q' g => by
        change H₀.toBimoduleFunctor.toFunctor.map ((C.functor.obj p).1 ⊴ₗ g) ≫
            δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q' ≫
              (Q'.centering p (H₀.toBimoduleFunctor.toFunctor.obj q')).hom =
          (δₗ H₀.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
              (Q'.centering p (H₀.toBimoduleFunctor.toFunctor.obj q)).hom) ≫
            (H₀.toBimoduleFunctor.toFunctor.map g ⊵ᵣ (E.functor.obj p).1)
        rw [δₗ_naturality_right_assoc, CenteredBimod.actionHomRight_comp_centering,
          Category.assoc] }
  have := Q'.toBimodCatB.isLocallyPresentable
  have hH : IsCocontinuousLinear k H₀.toBimoduleFunctor.toFunctor :=
    ⟨H₀.toBimoduleFunctor.isRightExactLinear.1, H₀.toBimoduleFunctor.isRightExactLinear.2.1,
      H₀.preservesColimits⟩
  have key : τ₁ = τ₂ :=
    c.toComposite.isRelativeDeligneKellyProduct.natTrans_ext
      ((Q.toBimodCatB.leftAction_bilinear.1 (C.functor.obj p).1).comp k hH)
      (hH.comp k (Q'.toBimodCatB.rightAction_bilinear.1 (E.functor.obj p).1)) τ₁ τ₂
      (fun m n => centering_comm_of_isInducedFunctorIso c c' F G H₀ he p m n)
  exact congrArg (fun t => t.app q) key

end PrTensorLemmas
