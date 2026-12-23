import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Semisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Semisimple

/-!
# Compact objects of balanced Deligne–Kelly products

Over a cocomplete multifusion category, the pure tensors of compact objects in a balanced
Deligne–Kelly product of ind-completions of finite semisimple categories are compact and detect
zero objects. When the product is again such a category, each simple object is a retract of one of
them, so a cocontinuous functor out of the product preserves compact objects as soon as it sends
those pure tensors to compact objects.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v u₁ u₂ u₃ u₄

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type v} [Field k]
  {A : Type u₁} [Category.{v} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsIndMultifusionCategory k A]
  {N : Type u₂} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [MonoidalLeftAction A N]
  (hNr : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A n))
  (hNl : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N a))
  {M : Type u₃} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]
  [MonoidalRightAction A M]
  (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
  (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
  {Q : Type (max u₃ v)} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {B : BalancedFunctor k A M N Q}

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

attribute [local instance] InternalEnd.algebraLinear

include hNr hNl hMr hMl in
/-- In a balanced Deligne–Kelly product pure tensors of compact objects are compact, and an
object receiving no nonzero morphism from a pure tensor with compact right factor is zero. -/
theorem exists_compact_generator (hB : B.IsBalancedDeligneKellyProduct) :
    (∀ (m : M) (n : N), IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} n →
        IsFinitelyPresentable.{v} ((B.toFunctor.obj m).obj n)) ∧
      ∃ g : N, IsFinitelyPresentable.{v} g ∧
        ∀ X : Q, (∀ (m : M) (f : (B.toFunctor.obj m).obj g ⟶ X), f = 0) → IsZero X := by
  obtain ⟨g, U, adj, ⟨hg, hUc⟩, hU, _, hsplit⟩ := exists_splitGenerator hNr hNl
  have := IsIndFiniteSemisimple.isLocallyPresentable k (M := M)
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).additive
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).linear
  have h₀ := InternalEnd.isBalancedDeligneKellyProduct adj hMr hMl hU hsplit
  obtain ⟨e, he, ⟨i⟩⟩ := h₀.exists_equivalence hB
  have := he.additive
  let T := InternalEnd.monad adj M
  have : PreservesColimitsOfSize.{v, v} T.forget :=
    (InternalEnd.algebra_colimits adj hMr).2
  have : T.forget.IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  have : e.inverse.IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
  -- pure tensors with the generator are images of free algebras
  have φ : ∀ m, Nonempty (e.functor.obj (T.free.obj m) ≅ (B.toFunctor.obj m).obj g) := fun m ↦
    ⟨⟨(i.hom.toNatTrans.app m).app g, (i.inv.toNatTrans.app m).app g,
      congrArg (fun t ↦ (t.toNatTrans.app m).app g) i.hom_inv_id,
      congrArg (fun t ↦ (t.toNatTrans.app m).app g) i.inv_hom_id⟩⟩
  have hfree : ∀ m, IsFinitelyPresentable.{v} m →
      IsFinitelyPresentable.{v} ((B.toFunctor.obj m).obj g) := fun m hm ↦ by
    have := T.adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 m
    have := e.toAdjunction.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 (T.free.obj m)
    exact isCardinalPresentable_of_iso (φ m).some _
  refine ⟨fun m n hm hn ↦ ?_, g, hg, fun X hX ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hsplit n
    have := hUc n hn
    have : IsFinitelyPresentable.{v} ((B.toFunctor.obj (m ⊙ᵣ U.obj n)).obj g) :=
      hfree _ (isCompactPreserving_actionRight hMr (U.obj n) m hm)
    have := isCardinalPresentable_of_iso (B.balance m (U.obj n) g) Cardinal.aleph0.{v}
    exact ObjectProperty.prop_of_retract (isCardinalPresentable Q Cardinal.aleph0.{v})
      ((Retract.mk s (InternalEnd.ev adj n) hs).map (B.toFunctor.obj m)) this
  · have hY : IsZero (e.inverse.obj X) := by
      let Y := e.inverse.obj X
      have h : T.adj.counit.app Y = 0 := by
        refine e.functor.map_injective ?_
        rw [Functor.map_zero, ← cancel_mono (e.counitIso.hom.app X), zero_comp]
        exact (cancel_epi (φ Y.A).some.inv).1 ((hX _ _).trans comp_zero.symm)
      rw [IsZero.iff_id_eq_zero]
      refine Monad.Algebra.Hom.ext ?_
      have hY : Y.a = 0 := by
        rw [← show (T.adj.counit.app Y).f = Y.a by rw [Monad.adj_counit]]
        exact (congrArg Monad.Algebra.Hom.f h).trans (T.forget.map_zero _ _)
      exact Y.unit.symm.trans
        (((congrArg (T.η.app Y.A ≫ ·) hY).trans comp_zero).trans (T.forget.map_zero _ _).symm)
    exact IsZero.of_iso (e.functor.map_isZero hY) (e.counitIso.app X).symm

variable {P : Type (max u₃ v)} [Category.{v} P] [Abelian P] [Linear k P]
  [IsIndFiniteSemisimple k P] {B : BalancedFunctor k A M N P}

include hNr hNl hMr hMl in
/-- In a balanced Deligne–Kelly product which is the ind-completion of a finite semisimple
category each simple object is a retract of a pure tensor of compact objects. -/
theorem exists_retract_simple (hB : B.IsBalancedDeligneKellyProduct) (S : P) [Simple S] :
    ∃ (m : M) (n : N), IsFinitelyPresentable.{v} m ∧ IsFinitelyPresentable.{v} n ∧
      Nonempty (Retract S ((B.toFunctor.obj m).obj n)) := by
  obtain ⟨-, g, hg, hgen⟩ := hB.exists_compact_generator hNr hNl hMr hMl
  obtain ⟨m, f, hf⟩ : ∃ (m : M) (f : (B.toFunctor.obj m).obj g ⟶ S), f ≠ 0 := by
    by_contra! h
    exact Simple.not_isZero S (hgen S h)
  obtain ⟨ι, s, c, hs, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) m
  obtain ⟨_, _, _⟩ := hB.isCocontinuousBilinear.cocontinuousLinear_right g
  obtain ⟨i, hi⟩ : ∃ i, (B.toFunctor.map (c.inj i ≫ a.hom)).app g ≫ f ≠ 0 := by
    by_contra! h
    refine hf ((cancel_epi ((B.toFunctor.map a.hom).app g)).1 ?_)
    rw [comp_zero]
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (B.toFunctor.flip.obj g) s
      c.inj (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))) _ _ fun i ↦ ?_
    rw [comp_zero]
    simpa using h i
  have := epi_of_nonzero_to_simple hi
  have := IsIndFiniteSemisimple.projective k S
  exact ⟨s i, g, IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hs i), hg,
    ⟨⟨_, _, Projective.factorThru_comp (𝟙 S) ((B.toFunctor.map (c.inj i ≫ a.hom)).app g ≫ f)⟩⟩⟩

include hNr hNl hMr hMl in
/-- A cocontinuous functor out of a balanced Deligne–Kelly product which is the ind-completion of
a finite semisimple category preserves compact objects when it sends pure tensors of compact
objects to compact objects. -/
theorem isCompactPreserving (hB : B.IsBalancedDeligneKellyProduct) {R : Type u₄}
    [Category.{v} R] (G : P ⥤ R) [PreservesColimitsOfSize.{v, v} G]
    (hG : ∀ (m : M) (n : N), IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} n →
      IsFinitelyPresentable.{v} (G.obj ((B.toFunctor.obj m).obj n))) :
    IsCompactPreserving G := by
  intro X hX
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ :=
    (IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X).1 hX
  have : IsFinitelyPresentable.{v} (G.obj c.pt) :=
    isFinitelyPresentable_of_cofan (isColimitCofanMkObjOfIsColimit G f c.inj
      (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))) fun i ↦ by
        have := hf i
        obtain ⟨m, n, hm, hn, ⟨r⟩⟩ := hB.exists_retract_simple hNr hNl hMr hMl (f i)
        exact ObjectProperty.prop_of_retract (isCardinalPresentable R Cardinal.aleph0.{v})
          (r.map G) (hG m n hm hn)
  exact isCardinalPresentable_of_iso (G.mapIso a) Cardinal.aleph0.{v}

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
