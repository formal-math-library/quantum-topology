import Canon.Other.Proofs.Lemmas.Knot.Flyping.Split
import Mathlib.GroupTheory.Perm.Basic

/-!
# The orders of the systems as permutations of all sides

To compare two systems the order of each is extended to all sides of the complex, fixing those
outside the system. The rules that give the order after an exchange in terms of the common order
of the two systems are then equations of sides.
-/

open Function

namespace Canon.Flyping

namespace Ribbon

variable {A : Type} [Finite A] (R : Ribbon A)

/-- The sides of a system, as sides of the complex that lie in it. -/
def memSidesEquiv (t : A → Bool) : Mem t × Bool ≃ {x : A × Bool // t x.1 = true} where
  toFun x := ⟨incl t x, x.1.2⟩
  invFun x := (⟨x.1.1, x.2⟩, x.1.2)

/-- The order of a system, fixing the sides outside it. -/
noncomputable def orderAt (t : A → Bool) : Equiv.Perm (A × Bool) :=
  (R.order t).extendDomain (memSidesEquiv t)

theorem orderAt_incl (t : A → Bool) (x : Mem t × Bool) :
    R.orderAt t (incl t x) = incl t (R.order t x) :=
  Equiv.Perm.extendDomain_apply_image _ _ x

theorem orderAt_symm_incl (t : A → Bool) (x : Mem t × Bool) :
    (R.orderAt t).symm (incl t x) = incl t ((R.order t).symm x) := by
  rw [Equiv.symm_apply_eq, orderAt_incl, Equiv.apply_symm_apply]

theorem orderAt_of_not_mem {t : A → Bool} {x : A × Bool} (hx : t x.1 ≠ true) :
    R.orderAt t x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

theorem mem_orderAt_iff (t : A → Bool) (x : A × Bool) :
    t (R.orderAt t x).1 = true ↔ t x.1 = true := by
  by_cases hx : t x.1 = true
  · obtain ⟨y, rfl⟩ := mem_range_incl.2 hx
    rw [R.orderAt_incl]
    exact iff_of_true (R.order t y).1.2 hx
  · rw [R.orderAt_of_not_mem hx]

theorem mem_orderAt_symm_iff (t : A → Bool) (x : A × Bool) :
    t ((R.orderAt t).symm x).1 = true ↔ t x.1 = true := by
  rw [← R.mem_orderAt_iff, Equiv.apply_symm_apply]

section AddArc

variable {t u : A → Bool} {e : A} (ht : t e = false) (hu : ∀ b, u b = true ↔ t b = true ∨ b = e)

include ht hu

/-- Where the larger order reaches a side off the added arc, so does the order. -/
theorem orderAt_addArc_of_eq {x y : A × Bool} (hx : t x.1 = true) (hy : y.1 ≠ e)
    (h : R.orderAt u x = y) : R.orderAt t x = y := by
  obtain ⟨x, rfl⟩ := mem_range_incl.2 hx
  have hx' : incl t x = incl u (toLarger hu x) := rfl
  rw [hx', R.orderAt_incl] at h
  obtain ⟨z, hz⟩ := (mem_range_toLarger hu ht (x := R.order u (toLarger hu x))).2
    (by subst h; exact hy)
  rw [R.orderAt_incl, R.order_addArc_of_eq ht hu hz.symm, ← h, ← hz]
  rfl

/-- Where the larger order reaches the added arc, the order goes on from its other side. -/
theorem orderAt_addArc_of_added {x y : A × Bool} {i : Bool} (hx : t x.1 = true) (hy : y.1 ≠ e)
    (h : R.orderAt u x = (e, i)) (h' : R.orderAt u (e, !i) = y) : R.orderAt t x = y := by
  obtain ⟨x, rfl⟩ := mem_range_incl.2 hx
  have hx' : incl t x = incl u (toLarger hu x) := rfl
  have he : ∀ j, ((e, j) : A × Bool) = incl u (addedSide hu j) := fun _ => rfl
  rw [hx', R.orderAt_incl, he] at h
  rw [he, R.orderAt_incl] at h'
  obtain ⟨z, hz⟩ := (mem_range_toLarger hu ht (x := R.order u (addedSide hu (!i)))).2
    (by subst h'; exact hy)
  rw [R.orderAt_incl, R.order_addArc_of_added ht hu ((incl_injective u) h) hz.symm, ← h', ← hz]
  rfl

end AddArc

theorem orderAt_switch {t : A → Bool} {g : A × Bool → Bool} (hg : IsSide R.next g)
    (hgl : ∀ p, g (glue t p) = g p) (x : A × Bool) : (R.switch g hg).orderAt t x =
    if g x then (R.orderAt t).symm x else R.orderAt t x := by
  by_cases hx : t x.1 = true
  · obtain ⟨y, rfl⟩ := mem_range_incl.2 hx
    rw [orderAt_incl, R.order_switch hg hgl, switchPerm_apply, R.orderAt_symm_incl, R.orderAt_incl]
    simp only [comp_apply]
    split <;> rfl
  · have hs : (R.orderAt t).symm x = x := by
      rw [Equiv.symm_apply_eq, R.orderAt_of_not_mem hx]
    rw [orderAt_of_not_mem _ hx, hs, R.orderAt_of_not_mem hx, ite_self]

namespace IsExchange

variable {R} {g : A × Bool → Bool} {a a' : A} (h : R.IsExchange g a a')

include h

theorem apply_orderAt (x : A × Bool) : g (R.orderAt (R.withArc a') x) = g x := by
  by_cases hx : R.withArc a' x.1 = true
  · obtain ⟨y, rfl⟩ := mem_range_incl.2 hx
    rw [R.orderAt_incl]
    exact h.side_order y
  · rw [R.orderAt_of_not_mem hx]

theorem apply_orderAt_symm (x : A × Bool) : g ((R.orderAt (R.withArc a')).symm x) = g x := by
  rw [← h.apply_orderAt, Equiv.apply_symm_apply]

theorem orderAt_switch (x : A × Bool) : (R.switch g h.isSide).orderAt (R.withArc a') x =
    if g x then (R.orderAt (R.withArc a')).symm x else R.orderAt (R.withArc a') x :=
  R.orderAt_switch h.isSide h.apply_glue_both x

end IsExchange

end Ribbon

end Canon.Flyping
