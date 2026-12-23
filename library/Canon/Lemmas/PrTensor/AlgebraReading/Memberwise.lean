import Canon.Lemmas.PrOperad.Multilinear
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Functors to a product that are equivalences of one variable each

Let the functors `F c` on a product of categories be equivalences of one variable each, every
variable occurring once.  They form an equivalence to the product of their targets, and its inverse
changes one variable at a time.

## Main results

* `PrTensor.isEquivalence_pi'_of_iso`: the functors form an equivalence.
* `PrTensor.nonempty_single_comp_inv_iso`: its inverse changes one variable at a time.
* `PrTensor.isCocontinuousMultilinear_inv_comp`: substituting the inverse in a functor of several
  variables that is cocontinuous and linear in each of them preserves this property.
-/

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

variable {K M : Type} {T : M → Type u} [∀ m, Category.{v} (T m)] {C : K → Type u}
  [∀ c, Category.{v} (C c)]

/-- Functors `F c` on a product of categories form an equivalence to a product if every `F c` is an
equivalence of one variable and every variable occurs once. -/
theorem isEquivalence_pi'_of_iso (i : K ≃ M) {F : ∀ c, (∀ m, T m) ⥤ C c} {e : ∀ c, T (i c) ⥤ C c}
    (he : ∀ c, (e c).IsEquivalence) (α : ∀ c, F c ≅ Pi.eval T (i c) ⋙ e c) :
    (Functor.pi' F).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := (Pi.equivalenceOfEquiv T i).inverse ⋙ Functor.pi e)
    (NatIso.pi' fun c => (α c).symm)

variable [DecidableEq K] [DecidableEq M]

/-- If functors `F c` on a product of categories are equivalences of one variable each, then the
inverse of the functor that they form changes one variable when one variable is changed. -/
theorem nonempty_single_comp_inv_iso (i : K ≃ M) {F : ∀ c, (∀ m, T m) ⥤ C c}
    {e : ∀ c, T (i c) ⥤ C c} [∀ c, (e c).IsEquivalence] (α : ∀ c, F c ≅ Pi.eval T (i c) ⋙ e c)
    [(Functor.pi' F).IsEquivalence] (x : ∀ c, C c) (c : K) :
    Nonempty ((e c).inv ⋙ single ((Functor.pi' F).inv.obj x) (i c) ≅
      single x c ⋙ (Functor.pi' F).inv) := by
  let x' := (Functor.pi' F).inv.obj x
  have h (d : K) : Nonempty (((e c).inv ⋙ single x' (i c)) ⋙ F d ≅ single x c ⋙ Pi.eval C d) := by
    by_cases hd : c = d
    · subst hd
      exact ⟨Functor.isoWhiskerLeft ((e c).inv ⋙ single x' (i c)) (α c) ≪≫
        Functor.isoWhiskerLeft (e c).inv
          (Functor.isoWhiskerRight (eqToIso (single_comp_eval_self x' (i c))) (e c)) ≪≫
            (e c).asEquivalence.counitIso ≪≫ eqToIso (single_comp_eval_self x c).symm⟩
    · let a : (e d).obj (x' (i d)) ≅ x d := ((α d).app x').symm ≪≫
        Pi.isoApp ((Functor.pi' F).asEquivalence.counitIso.app x) d
      exact ⟨Functor.isoWhiskerLeft ((e c).inv ⋙ single x' (i c)) (α d) ≪≫
        Functor.isoWhiskerLeft (e c).inv (Functor.isoWhiskerRight
          (eqToIso (single_comp_eval_of_ne x' fun h => hd (i.injective h))) (e d)) ≪≫
            NatIso.ofComponents (G := (Functor.const _).obj (x d)) (fun _ => a)
                (fun _ => by simp) ≪≫
              eqToIso (single_comp_eval_of_ne x hd).symm⟩
  exact ⟨Functor.fullyFaithfulCancelRight (Functor.pi' F)
    ((NatIso.pi' fun d => (h d).some) ≪≫
      (Functor.isoWhiskerLeft (single x c) (Functor.pi' F).asEquivalence.counitIso).symm)⟩

variable (k : Type w) [Semiring k] [∀ m, Preadditive (T m)] [∀ m, Linear k (T m)]
  [∀ c, Preadditive (C c)] [∀ c, Linear k (C c)]

/-- If functors `F c` on a product of categories are linear equivalences of one variable each, then
substituting the inverse of the functor that they form preserves cocontinuity and linearity in each
variable. -/
theorem isCocontinuousMultilinear_inv_comp (i : K ≃ M) {F : ∀ c, (∀ m, T m) ⥤ C c}
    {e : ∀ c, T (i c) ⥤ C c} [∀ c, (e c).IsEquivalence] [∀ c, (e c).Additive]
    [∀ c, (e c).Linear k] (α : ∀ c, F c ≅ Pi.eval T (i c) ⋙ e c)
    (hF : (Functor.pi' F).IsEquivalence) {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
    {H : (∀ m, T m) ⥤ E} (hH : IsCocontinuousMultilinear k H) :
    IsCocontinuousMultilinear k ((Functor.pi' F).inv ⋙ H) :=
  isCocontinuousMultilinear_of_forall_iso k _ fun c x => by
    obtain ⟨h₁, h₂, h₃⟩ := hH (i c) ((Functor.pi' F).inv.obj x)
    have h₄ : (e c).asEquivalence.functor.Additive := inferInstanceAs (e c).Additive
    have h₅ : (e c).asEquivalence.functor.Linear k := inferInstanceAs ((e c).Linear k)
    have h₆ : (e c).inv.Additive := inferInstanceAs (e c).asEquivalence.inverse.Additive
    have h₇ : (e c).inv.Linear k := inferInstanceAs ((e c).asEquivalence.inverse.Linear k)
    exact ⟨(e c).inv ⋙ single ((Functor.pi' F).inv.obj x) (i c) ⋙ H, inferInstance, inferInstance,
      inferInstance, ⟨Functor.isoWhiskerRight (nonempty_single_comp_inv_iso i α x c).some H⟩⟩

end PrTensor
