/-
Equivalent category-valued pseudofunctors are equivalent in the bicategory of pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Canon.Lemmas.StatementNotions.CentralTransformation
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# Equivalent category-valued pseudofunctors

Two pseudofunctors with values in categories are equivalent if a pseudonatural transformation
between them is an equivalence of categories at every object. Such a transformation belongs to an
adjoint equivalence in the bicategory of pseudofunctors, and every adjoint equivalence comes from
one.

## Main results

* `SharedLemmasB.isEquivalentTo_iff_exists_equivalenceOfTrans`
* `SharedLemmasB.isEquivalentTo_iff_nonempty_equivalence`
-/

namespace SharedLemmasB

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

/-- A functor is an equivalence of categories exactly when it belongs to an adjoint equivalence in
the bicategory of categories. -/
theorem isEquivalence_toFunctor_iff {X Y : Cat} (f : X ⟶ Y) :
    f.toFunctor.IsEquivalence ↔ ∃ e : Bicategory.Equivalence X Y, e.hom = f := by
  refine ⟨fun _ => ⟨.mkOfAdjointifyCounit (f := f) (g := f.toFunctor.inv.toCatHom)
    (Cat.Hom.isoMk f.toFunctor.asEquivalence.unitIso)
    (Cat.Hom.isoMk f.toFunctor.asEquivalence.counitIso), rfl⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact (CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
    (Cat.Hom.toNatIso e.unit) (Cat.Hom.toNatIso e.counit)).isEquivalence_functor

variable {B : Type*} [Bicategory B] {Φ Ψ : B ⥤ᵖ Cat}

/-- Two category-valued pseudofunctors are equivalent exactly when a pseudonatural equivalence
between them has an adjoint inverse. -/
theorem isEquivalentTo_iff_exists_equivalenceOfTrans : Φ.IsEquivalentTo Ψ ↔
    ∃ (e : Φ ≌ Ψ) (θ : Φ ⟶ Ψ) (h : Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence θ),
      StatementNotions.equivalenceOfTrans θ h = e :=
  ⟨fun ⟨θ, h⟩ => ⟨_, θ, fun b => (isEquivalence_toFunctor_iff _).1 (h b), rfl⟩,
    fun ⟨_, θ, h, _⟩ => ⟨θ, fun b => (isEquivalence_toFunctor_iff _).2 (h b)⟩⟩

/-- Two category-valued pseudofunctors are equivalent exactly when they are equivalent objects of
the bicategory of pseudofunctors. -/
theorem isEquivalentTo_iff_nonempty_equivalence : Φ.IsEquivalentTo Ψ ↔ Nonempty (Φ ≌ Ψ) := by
  refine ⟨fun h => ⟨(isEquivalentTo_iff_exists_equivalenceOfTrans.1 h).choose⟩, fun ⟨e⟩ =>
    ⟨e.hom, fun b => (isEquivalence_toFunctor_iff _).2 ⟨.mkOfAdjointifyCounit
      (StatementNotions.CentralTransformation.appIso e.unit b)
      (StatementNotions.CentralTransformation.appIso e.counit b), rfl⟩⟩⟩

end SharedLemmasB
