/-
Counting the linear orders of a finite type.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Hom.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# The linear orders of a finite type

* `LinearOrder.nonempty_equiv_equiv_fin`: the linear orders of a type with `n` elements
  correspond to its bijections with `Fin n`.
* `LinearOrder.natCard_eq_factorial`: a finite type with `n` elements has `n !` linear orders.
* `LinearOrder.exists_ne_of_ne`: a type with two distinct elements has two distinct linear
  orders.
* `PartialOrder.not_nonempty_equiv_linearOrder`: a finite type with two distinct elements has
  more partial orders than linear orders.

The file depends on Mathlib alone.
-/

variable {α : Type*}

namespace LinearOrder

/-- The linear orders of a type with `n` elements correspond to its bijections with `Fin n`: an
order goes to its increasing enumeration. -/
theorem nonempty_equiv_equiv_fin [Fintype α] {n : ℕ} (h : Fintype.card α = n) :
    Nonempty (LinearOrder α ≃ (α ≃ Fin n)) := by
  refine ⟨⟨fun o => (@Fintype.orderIsoFinOfCardEq α o _ n h).symm.toEquiv,
    fun e => LinearOrder.lift' e e.injective, fun o => ?_, fun e => ?_⟩⟩
  · refine LinearOrder.ext fun x y => ?_
    exact (@Fintype.orderIsoFinOfCardEq α o _ n h).symm.le_iff_le
  · let o : LinearOrder α := LinearOrder.lift' e e.injective
    let e' : α ≃o Fin n := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have he' : (Fintype.orderIsoFinOfCardEq α h).symm = e' := Subsingleton.elim _ _
    exact congrArg (fun f : α ≃o Fin n => f.toEquiv) he'

/-- A finite type with `n` elements has `n !` linear orders. -/
theorem natCard_eq_factorial [Finite α] :
    Nat.card (LinearOrder α) = (Nat.card α).factorial := by
  classical
  cases nonempty_fintype α
  obtain ⟨e⟩ := nonempty_equiv_equiv_fin (α := α) rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivFin α)]

/-- A type with two distinct elements has two distinct linear orders: an order and the order
obtained from it by exchanging the two elements. -/
theorem exists_ne_of_ne {a b : α} (h : a ≠ b) : ∃ o o' : LinearOrder α, o ≠ o' := by
  classical
  let o : LinearOrder α := linearOrderOfSTO WellOrderingRel
  refine ⟨o, LinearOrder.lift' (Equiv.swap a b) (Equiv.swap a b).injective, fun e => h ?_⟩
  have key : a ≤ b ↔ b ≤ a := by
    have h1 := congrArg (fun o' : LinearOrder α => @LE.le α o'.toLE a b) e
    have h2 : @LE.le α (LinearOrder.lift' (Equiv.swap a b) (Equiv.swap a b).injective).toLE a b ↔
        Equiv.swap a b a ≤ Equiv.swap a b b := Iff.rfl
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
    exact (iff_of_eq h1).trans h2
  rcases le_total a b with hab | hba
  · exact le_antisymm hab (key.1 hab)
  · exact le_antisymm (key.2 hba) hba

end LinearOrder

/-- A finite type with two distinct elements has more partial orders than linear orders: no
bijection exists between them, since the order in which no two distinct elements are comparable
is not linear. -/
theorem PartialOrder.not_nonempty_equiv_linearOrder [Finite α] {a b : α} (h : a ≠ b) :
    ¬Nonempty (PartialOrder α ≃ LinearOrder α) := by
  rintro ⟨e⟩
  have : Finite (PartialOrder α) :=
    Finite.of_injective (fun o : PartialOrder α => @LE.le α o.toLE) fun o o' hoo' =>
      PartialOrder.ext fun x y => iff_of_eq (congrFun (congrFun hoo' x) y)
  have hinj : Function.Injective fun o : PartialOrder α => (e o).toPartialOrder :=
    LinearOrder.toPartialOrder_injective.comp e.injective
  let d : PartialOrder α :=
    { le := fun x y => x = y
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ hxy _ => hxy }
  obtain ⟨o, ho⟩ := Finite.surjective_of_injective hinj d
  have hle : ∀ x y, @LE.le α (e o).toLE x y ↔ x = y := fun x y => by
    have h1 := congrArg (fun p : PartialOrder α => @LE.le α p.toLE x y) ho
    exact iff_of_eq h1
  rcases @le_total α (e o) a b with hab | hba
  · exact h ((hle a b).1 hab)
  · exact h ((hle b a).1 hba).symm
