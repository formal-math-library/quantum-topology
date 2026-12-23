/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.HigherCat.UnderlyingSegalBaseChange
import Canon.Lemmas.Supplements.CobordismAction.LiftBaseChange
import Canon.Lemmas.Supplements.CobordismAction.Proofs.StrictFibres
import Canon.Lemmas.Supplements.PresentableMorita.ConstantPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DegenerateCells
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ForgettingPoints

/-!
# The 2-endomorphisms of algebras with points

An algebra with two compatible multiplications is a diagram in `V`.  Before completion, the
2-endomorphisms of an algebra with points over the identity of the algebra are the lifts of this
diagram to chains in the fibres of `w`, naturally in the algebra.

## Main results

* `Supplements.areWeaklyEquivalent_of_isHomotopyPullback`: 2-endomorphisms after a base change.
* `Supplements.PointedMorita.areWeaklyEquivalent_chainLifts`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat
open CobordismProgram (AreWeaklyEquivalent)
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- **Base change of underlying fold Segal spaces** along a map that is a weak equivalence where an
index other than the last one is zero. -/
theorem isHomotopyPullback_underlyingSegalCounit_app {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (p : X ⟶ Y) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (h : ∀ (K : Fin (n + 1) → SimplexCategory) (i : Fin n), K i.castSucc = ⦋0⦌ →
      IsWeakEquivalence (p.app (op K))) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback (((underlyingSegalCounit (n + 1)).app X).app K)
      (((underlyingSegal (n + 1)).map p).app K) (p.app K)
      (((underlyingSegalCounit (n + 1)).app Y).app K) :=
  isHomotopyPullback_underlyingSegalCounit (P := fun _ => True) trivial (n + 1) p hX hY
    (fun K i hi h₀ _ => h K ⟨i, by omega⟩ h₀) K.unop fun _ _ => trivial

/-- **2-endomorphisms after a base change.**  If `p₀` is the base change of a Kan fibration `p` that
is a weak equivalence where one of the first two indices is zero, its 2-endomorphisms are the cells
over constant ones along `p`. -/
theorem areWeaklyEquivalent_of_isHomotopyPullback {E₀ D₀ E D : NUpleSimplicialSpace.{u} 3}
    {p₀ : E₀ ⟶ D₀} {p : E ⟶ D} {e : E₀ ⟶ E} {d : D₀ ⟶ D} (he : p₀ ≫ d = e ≫ p)
    (hE₀ : ∀ k, SSet.KanComplex (E₀.obj k)) (hD₀ : ∀ k, SSet.KanComplex (D₀.obj k))
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (sq : ∀ k, IsHomotopyPullback (e.app k) (p₀.app k) (p.app k) (d.app k))
    (hp : ∀ k, Fibration (p.app k))
    (h : ∀ k : Fin 3 → SimplexCategory, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ → IsWeakEquivalence (p.app (op k)))
    (G : ∀ {X : SSet.{u}} (_ : X ⟶ E.core), X.Elements ⥤ NUpleSimplicialSpace.{u} 3)
    (hG : ∀ {X : SSet.{u}} (c : X ⟶ E.core), AreWeaklyEquivalent
      ((CategoryOfElements.map c).prod (𝟭 _) ⋙ strictFibres p) (Functor.uncurry.obj (G c))) :
    AreWeaklyEquivalent (Functor.uncurry.obj (twoEndomorphismFamilies p₀))
      (Functor.uncurry.obj (G (mapOfObjects e))) := by
  have h₁ : AreWeaklyEquivalent (Functor.uncurry.obj (twoEndomorphismFamilies p₀))
      (Functor.uncurry.obj (CategoryOfElements.map (mapOfObjects e) ⋙ twoEndomorphismFamilies p)) :=
    .rel _ _ ⟨Functor.uncurry.map (twoEndomorphismFamilies.postcomp e d he), fun x =>
      isWeakEquivalence_twoEndomorphismFamilies_postcomp he hE₀ hD₀ hE hD sq x.1 x.2⟩
  have h₂ := (areWeaklyEquivalent_strictFibres p hE hD hp h).whiskerLeft
    ((CategoryOfElements.map (mapOfObjects e)).prod (𝟭 _))
  exact (h₁.trans _ _ _ (h₂.symm _ _)).trans _ _ _ (hG _)

/-- **Before completion the 2-endomorphisms of an algebra are the chains of its points.** -/
theorem PointedMorita.areWeaklyEquivalent_chainLifts {V W : SSet.{u}} {q : V ⟶ NFin.{u}}
    {w : W ⟶ V} (P : PointedMorita q w 2) (h : IsPointing q w) :
    AreWeaklyEquivalent (Functor.uncurry.obj (twoEndomorphismFamilies P.forgetFold))
      (Functor.uncurry.obj (chainLifts P.values w)) := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hD (k) := (P.fibration_forget h (1 : ℕ) k).1
  have hq (k) := (P.fibration_forget h (1 : ℕ) k).2
  have hE (k) : SSet.KanComplex ((P.pointed.obj (1 : ℕ)).obj k) :=
    have := hD k
    have := hq k
    isFibrant_of_fibration ((P.forget.app (1 : ℕ)).app k)
  have h₁ := P.isWeakEquivalence_forget h (1 : ℕ)
  rw [P.values_eq]
  exact areWeaklyEquivalent_of_isHomotopyPullback
    (e := (underlyingSegalCounit (2 + 1)).app (P.pointed.obj (1 : ℕ))) (p := P.forget.app (1 : ℕ))
    ((underlyingSegalCounit (2 + 1)).naturality (P.forget.app (1 : ℕ)))
    (kanComplex_underlyingSegal_obj (2 + 1) _ hE) (kanComplex_underlyingSegal_obj (2 + 1) _ hD)
    hE hD (isHomotopyPullback_underlyingSegalCounit_app (P.forget.app (1 : ℕ)) hE hD h₁) hq
    (fun K hK => hK.elim (h₁ K 0) (h₁ K 1))
    (fun c => chainLifts (c ▷ _ ≫ familyOfMaps P.objectDiagrams) w)
    (fun c => .rel _ _ ⟨P.toChainLifts c h.isCoCartesianFibration,
      P.isWeakEquivalence_toChainLifts c h.isCoCartesianFibration⟩)

end Supplements

end
