import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Functors that are left exact up to a shift

A functor to a triangulated category with a t-structure may send each object of a class closed under
countable coproducts to an object bounded below.  Then it does so with one bound.  A functor between
categories with t-structures that lowers degrees by at most `n` has a left adjoint that raises
degrees by at most `n`.

## Main results

* `CategoryTheory.Triangulated.TStructure.exists_forall_ge`: one bound for a class of objects.
* `CategoryTheory.Triangulated.TStructure.le_leftAdjoint`: the left adjoint.
-/

universe w

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (T : TStructure D)

/-- Retracts of objects of degrees at least `n` are of degrees at least `n`. -/
theorem ge_of_retract {X Y : D} (r : Retract X Y) {n : ℤ} (h : T.ge n Y) : T.ge n X := by
  refine (T.ge_iff_isGE X n).2 ((T.isGE_iff_orthogonal (n - 1) n (by lia) X).2 fun Z f hZ => ?_)
  have : T.IsGE Y n := ⟨h⟩
  exact (cancel_mono r.i).1 ((T.zero (f ≫ r.i) (n - 1) n).trans zero_comp.symm)

/-- **One bound for a class of objects.**  If a functor sends every object of a class closed under
countable coproducts to one bounded below, then it does so with one bound. -/
theorem exists_forall_ge {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCoproducts.{w} C]
    {F : C ⥤ D} {P : ObjectProperty C} [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (h : ∀ X, P X → ∃ n, T.ge n (F.obj X)) : ∃ n, ∀ X, P X → T.ge n (F.obj X) := by
  by_contra! hn
  choose X hX hn using fun n : ℕ => hn (-n)
  let G (n : ULift.{w} ℕ) : C := X n.down
  obtain ⟨n, hn'⟩ := h (∐ G) (P.prop_colimit _ fun j => hX j.as.down)
  let m : ULift.{w} ℕ := ⟨(-n).toNat⟩
  let r : Retract (G m) (∐ G) := ⟨Sigma.ι G m, Sigma.π G m, Sigma.ι_π_eq_id G m⟩
  exact hn (-n).toNat (T.ge_of_retract (r.map F) (T.ge_antitone (by lia) _ hn'))

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- **The left adjoint of a functor that lowers degrees by at most `n`** raises them by at most
`n`. -/
theorem le_leftAdjoint {L : D ⥤ C} {R : C ⥤ D} [R.CommShift ℤ] (adj : L ⊣ R) {n : ℤ}
    (h : ∀ X, t.ge 0 X → T.ge (-n) (R.obj X)) {Y : D} {m : ℤ} (hY : T.le m Y) :
    t.le (m + n) (L.obj Y) := by
  refine (t.le_iff_isLE _ _).2
    ((t.isLE_iff_orthogonal (m + n) (m + n + 1) rfl _).2 fun Z f hZ => ?_)
  have : T.IsLE Y m := ⟨hY⟩
  have : T.IsGE (R.obj Z) (m + 1) := by
    have := t.isGE_shift Z (m + n + 1) (m + n + 1) 0
    have : T.IsGE ((R.obj Z)⟦m + n + 1⟧) (-n) :=
      ⟨(T.ge (-n)).prop_of_iso ((R.commShiftIso (m + n + 1)).app Z) (h _ this.ge)⟩
    exact T.isGE_of_shift _ (m + 1) (m + n + 1) (-n)
  exact (adj.homEquiv Y Z).injective ((T.zero _ m (m + 1)).trans (T.zero _ m (m + 1)).symm)

end CategoryTheory.Triangulated.TStructure
