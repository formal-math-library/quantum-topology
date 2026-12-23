/-
Induction on the elements of the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry

/-!
# The generators of the positive half of a quantum group

The `θ_i` generate the positive half as an algebra.  So a property of its elements can be proved by
induction, putting one generator after the other in front.

## Main statements

* `Published3.QuantumGroup.PositiveHalf.adjoin_range_theta`
* `Published3.QuantumGroup.PositiveHalf.induction_left`
-/

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {C : CartanDatum I}

/-- The `θ_i` generate the positive half. -/
theorem adjoin_range_theta : Algebra.adjoin k (Set.range (theta k q C)) = ⊤ :=
  Uq.adjoin_range_serreGen k q C

/-- A property of `1` that passes to multiples, to sums and to left multiples by the `θ_i` holds for
every element. -/
theorem induction_left {p : PositiveHalf k q C → Prop} (one : p 1)
    (smul : ∀ (c : k) x, p x → p (c • x)) (add : ∀ x y, p x → p y → p (x + y))
    (theta_mul : ∀ i x, p x → p (theta k q C i * x)) (x : PositiveHalf k q C) : p x := by
  have h : ∀ y ∈ Algebra.adjoin k (Set.range (theta k q C)), ∀ x, p x → p (y * x) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact theta_mul i
    | algebraMap r => exact fun x hx => Algebra.smul_def r x ▸ smul r x hx
    | add y y' _ _ hy hy' => exact fun x hx => add_mul y y' x ▸ add _ _ (hy x hx) (hy' x hx)
    | mul y y' _ _ hy hy' => exact fun x hx => mul_assoc y y' x ▸ hy _ (hy' x hx)
  exact mul_one x ▸ h x (adjoin_range_theta (k := k) ▸ Algebra.mem_top) 1 one

end Published3.QuantumGroup.PositiveHalf
