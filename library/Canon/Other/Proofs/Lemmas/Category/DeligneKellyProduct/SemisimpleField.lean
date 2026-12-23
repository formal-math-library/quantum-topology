import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfBalanced
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.ModuleCat
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Compact
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.FiniteSemisimple

/-!
# Deligne–Kelly products of finite semisimple categories in characteristic zero

A Deligne–Kelly product of ind-completions of finite semisimple categories is a balanced product
over vector spaces, acting by copowers. So over a field of characteristic zero it is again the
ind-completion of a finite semisimple category; its pure tensors of compact objects are compact
and have every simple object as a retract.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 5.17 and Section 2.3.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe v u u₁ u₂

variable {k : Type v} [Field k]

namespace Copower

attribute [local instance] leftAction rightAction

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [HasCoproducts.{v} M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [HasCoproducts.{v} N]

/-- A Deligne–Kelly product is a balanced one over vector spaces acting by copowers. -/
theorem isBalancedDeligneKellyProduct {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    {F : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k F) :
    (balanced h.isCocontinuousBilinear).IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := h.isCocontinuousBilinear
  isEquivalence L _ _ _ _ := by
    let Φ : CocontinuousLinearFunctor k P L ⥤
        CocontinuousBalancedFunctor k (ModuleCat.{v} k) M N L :=
      BalancedFunctor.cocontinuousPostcomp
        (B := balanced h.isCocontinuousBilinear) h.isCocontinuousBilinear L
    have : (h.isCocontinuousBilinear.postcomp k L).IsEquivalence :=
      { faithful := ⟨fun {G G' η θ} e ↦ ObjectProperty.hom_ext _ (h.natTrans_ext G.property
          G'.property fun X Y ↦ congr((($e).hom.app X).app Y))⟩
        full := ⟨fun {G G'} τ ↦ by
          obtain ⟨η, hη⟩ := h.exists_natTrans G.property G'.property τ.hom
          exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ (by ext X Y; exact hη X Y)⟩⟩
        essSurj := ⟨fun F' ↦ by
          obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor F'.obj F'.property
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
    have : (Φ ⋙ forgetBalance L).IsEquivalence :=
      inferInstanceAs (h.isCocontinuousBilinear.postcomp k L).IsEquivalence
    exact Functor.isEquivalence_of_comp_right Φ (forgetBalance L)

end Copower

namespace IsDeligneKellyProduct

attribute [local instance] Copower.leftAction Copower.rightAction

variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  {N : Type u} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]

/-- Over a field of characteristic zero a Deligne–Kelly product of ind-completions of finite
semisimple categories is abelian and is again one. -/
theorem exists_isIndFiniteSemisimple [CharZero k] {P : Type (max u v)} [Category.{v} P]
    [Preadditive P] [Linear k P] {F : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k F) :
    ∃ a : IsAbelianCategory P, letI := a.abelian; IsIndFiniteSemisimple k P := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  exact (Copower.isBalancedDeligneKellyProduct h).exists_isIndFiniteSemisimple
    Copower.isCocontinuousLinear_mapLeft Copower.isCocontinuousLinear_mapRight
    Copower.isCocontinuousLinear_mapRight Copower.isCocontinuousLinear_mapLeft

/-- In a Deligne–Kelly product of ind-completions of finite semisimple categories the pure
tensors of compact objects are compact. -/
theorem isFinitelyPresentable_obj {P : Type (max u v)} [Category.{v} P] [Preadditive P]
    [Linear k P] {F : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k F) (m : M) (n : N)
    [hm : IsFinitelyPresentable.{v} m] [hn : IsFinitelyPresentable.{v} n] :
    IsFinitelyPresentable.{v} ((F.obj m).obj n) := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  exact ((Copower.isBalancedDeligneKellyProduct h).exists_compact_generator
    Copower.isCocontinuousLinear_mapLeft Copower.isCocontinuousLinear_mapRight
    Copower.isCocontinuousLinear_mapRight Copower.isCocontinuousLinear_mapLeft).1 m n hm hn

variable {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]
  [IsIndFiniteSemisimple k P] {F : M ⥤ N ⥤ P}

/-- In a Deligne–Kelly product of ind-completions of finite semisimple categories which is one,
each simple object is a retract of a pure tensor of compact objects. -/
theorem exists_retract_simple (h : IsDeligneKellyProduct k F) (S : P) [Simple S] :
    ∃ (m : M) (n : N), IsFinitelyPresentable.{v} m ∧ IsFinitelyPresentable.{v} n ∧
      Nonempty (Retract S ((F.obj m).obj n)) := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  exact (Copower.isBalancedDeligneKellyProduct h).exists_retract_simple
    Copower.isCocontinuousLinear_mapLeft Copower.isCocontinuousLinear_mapRight
    Copower.isCocontinuousLinear_mapRight Copower.isCocontinuousLinear_mapLeft S

/-- A cocontinuous functor out of a Deligne–Kelly product of ind-completions of finite semisimple
categories preserves compact objects if it sends pure tensors of compact objects to compact
objects. -/
theorem isCompactPreserving (h : IsDeligneKellyProduct k F) {R : Type u₁} [Category.{v} R]
    (G : P ⥤ R) [PreservesColimitsOfSize.{v, v} G]
    (hG : ∀ (m : M) (n : N), IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} n →
      IsFinitelyPresentable.{v} (G.obj ((F.obj m).obj n))) :
    IsCompactPreserving G := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := N)
  exact (Copower.isBalancedDeligneKellyProduct h).isCompactPreserving
    Copower.isCocontinuousLinear_mapLeft Copower.isCocontinuousLinear_mapRight
    Copower.isCocontinuousLinear_mapRight Copower.isCocontinuousLinear_mapLeft G hG

end IsDeligneKellyProduct

end Canon
