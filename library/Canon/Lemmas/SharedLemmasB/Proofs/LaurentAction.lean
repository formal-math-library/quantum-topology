import Canon.Bridge.Proofs.KTheory.SplitK0
import Canon.Lemmas.KTheory.Shift

/-!
# Laurent polynomials on the split Grothendieck group: shifts and self-equivalences

On the split Grothendieck group of an additive category the Laurent polynomials act in two ways.
For a category with a shift by `ℤ` the variable acts by the shift by one
(`KTheory.SplitK0.laurentAction`). For an additive self-equivalence `e` the variable acts by `e`
(`Canon.SplitK0.laurentAction`). Under the isomorphism of the two groups the actions agree exactly
when `e` and the shift by one have the same effect on the classes of objects, so in particular for
the shift by one itself.

## Main results

* `SharedLemmasB.LaurentAction.forall_equivOther_laurentAction_iff`: when the two actions agree.
* `SharedLemmasB.LaurentAction.equivOther_laurentAction`: they agree for the shift by one.
-/

open CategoryTheory CategoryTheory.Limits KTheory
open LaurentPolynomial (T)

universe v u

namespace SharedLemmasB.LaurentAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The action of an additive self-equivalence `e` and that of the shift by one agree exactly when
`e X` and `X⟦1⟧` have the same class for every object `X`. -/
theorem forall_equivOther_laurentAction_iff (e : C ≌ C) [e.functor.Additive] :
    (∀ p x, SplitK0.equivOther C (SplitK0.laurentAction C p x) =
        Canon.SplitK0.laurentAction e p (SplitK0.equivOther C x)) ↔
      ∀ X : C, SplitK0.of (e.functor.obj X) = SplitK0.of (X⟦(1 : ℤ)⟧) := by
  set h := SplitK0.equivOther C
  have hT (X : C) : Canon.SplitK0.laurentAction e (T 1) (h (SplitK0.of X)) =
      h (SplitK0.of (e.functor.obj X)) := by
    rw [Canon.SplitK0.laurentAction_T, zpow_one, SplitK0.equivOther_of, SplitK0.equivOther_of]
    exact Canon.SplitK0.map_of _ X
  have hS (X : C) : SplitK0.laurentAction C (T 1) (SplitK0.of X) = SplitK0.of (X⟦(1 : ℤ)⟧) :=
    SplitK0.T_smul_of 1 X
  refine ⟨fun H X => h.injective ?_, fun H => ?_⟩
  · rw [← hT, ← H, hS]
  · let ψ : AddMonoid.End (Canon.SplitK0 C) →+* AddMonoid.End (SplitK0 C) :=
      { toFun f := h.symm.toAddMonoidHom.comp (f.comp h.toAddMonoidHom)
        map_one' := AddMonoidHom.ext h.symm_apply_apply
        map_mul' f g := AddMonoidHom.ext fun x =>
          congrArg (fun y => h.symm (f y)) (h.apply_symm_apply (g (h x))).symm
        map_zero' := AddMonoidHom.ext fun _ => map_zero h.symm
        map_add' _ _ := AddMonoidHom.ext fun _ => map_add h.symm _ _ }
    suffices H' : SplitK0.laurentAction C = ψ.comp (Canon.SplitK0.laurentAction e) by
      intro p x
      rw [H']
      exact h.apply_symm_apply _
    refine AddMonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext_mint ?_)
    refine SplitK0.hom_ext fun X => h.injective ?_
    change h (SplitK0.laurentAction C (T 1) (SplitK0.of X)) =
      h (h.symm (Canon.SplitK0.laurentAction e (T 1) (h (SplitK0.of X))))
    rw [h.apply_symm_apply, hT, H, hS]

instance additive_shiftEquiv_functor : (shiftEquiv C (1 : ℤ)).functor.Additive :=
  inferInstanceAs (shiftFunctor C (1 : ℤ)).Additive

/-- The two actions agree when the self-equivalence is the shift by one. -/
theorem equivOther_laurentAction (p : LaurentPolynomial ℤ) (x : SplitK0 C) :
    SplitK0.equivOther C (SplitK0.laurentAction C p x) =
      Canon.SplitK0.laurentAction (shiftEquiv C (1 : ℤ)) p (SplitK0.equivOther C x) :=
  (forall_equivOther_laurentAction_iff _).2 (fun _ => rfl) p x

end SharedLemmasB.LaurentAction
