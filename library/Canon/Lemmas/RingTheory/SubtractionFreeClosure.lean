import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Data.Set.Lattice

/-!
# Subtraction-free expressions in a division ring

For a set `s` of elements of a division ring, the subtraction-free closure of `s` is the set of
the elements obtained from those of `s` by additions, multiplications and inversions: the
smallest subset that contains `s` and is closed under sums, products and inverses. A ring
homomorphism between division rings that sends `s` into the subtraction-free closure of a set
`t` sends the subtraction-free closure of `s` into that of `t`.

## Main definitions

* `DivisionRing.subtractionFreeClosure s`: the subtraction-free closure of the set `s`.
-/

namespace DivisionRing

variable {D : Type*} [DivisionRing D] {s : Set D}

/-- The subtraction-free closure of a set `s` of elements of a division ring: the smallest
subset that contains `s` and is closed under sums, products and inverses. Its elements are the
values of the expressions in elements of `s` that use additions, multiplications and inversions
only. -/
def subtractionFreeClosure (s : Set D) : Set D :=
  ⋂₀ {S | s ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ x * y ∈ S ∧ x⁻¹ ∈ S}

/-- The subtraction-free closure of a set contains the set. -/
theorem subset_subtractionFreeClosure : s ⊆ subtractionFreeClosure s :=
  fun _ hx => Set.mem_sInter.2 fun _ hS => hS.1 hx

/-- The subtraction-free closure is closed under sums. -/
theorem add_mem_subtractionFreeClosure {x y : D} (hx : x ∈ subtractionFreeClosure s)
    (hy : y ∈ subtractionFreeClosure s) : x + y ∈ subtractionFreeClosure s :=
  Set.mem_sInter.2 fun S hS =>
    (hS.2 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS)).1

/-- The subtraction-free closure is closed under products. -/
theorem mul_mem_subtractionFreeClosure {x y : D} (hx : x ∈ subtractionFreeClosure s)
    (hy : y ∈ subtractionFreeClosure s) : x * y ∈ subtractionFreeClosure s :=
  Set.mem_sInter.2 fun S hS =>
    (hS.2 x (Set.mem_sInter.1 hx S hS) y (Set.mem_sInter.1 hy S hS)).2.1

/-- The subtraction-free closure is closed under inverses. -/
theorem inv_mem_subtractionFreeClosure {x : D} (hx : x ∈ subtractionFreeClosure s) :
    x⁻¹ ∈ subtractionFreeClosure s :=
  Set.mem_sInter.2 fun S hS =>
    (hS.2 x (Set.mem_sInter.1 hx S hS) x (Set.mem_sInter.1 hx S hS)).2.2

/-- The subtraction-free closure of `s` is contained in every subset that contains `s` and is
closed under sums, products and inverses. -/
theorem subtractionFreeClosure_subset {S : Set D} (hs : s ⊆ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : subtractionFreeClosure s ⊆ S :=
  fun _ hx => Set.mem_sInter.1 hx S
    ⟨hs, fun x hx y hy => ⟨hadd x hx y hy, hmul x hx y hy, hinv x hx⟩⟩

/-- A product of a non-zero element of the subtraction-free closure with its inverse: the
subtraction-free closure contains `1` as soon as it contains a non-zero element. -/
theorem one_mem_subtractionFreeClosure {x : D} (hx : x ∈ subtractionFreeClosure s)
    (hx0 : x ≠ 0) : (1 : D) ∈ subtractionFreeClosure s := by
  rw [← mul_inv_cancel₀ hx0]
  exact mul_mem_subtractionFreeClosure hx (inv_mem_subtractionFreeClosure hx)

/-- The subtraction-free closure contains all integer powers of its non-zero elements. -/
theorem zpow_mem_subtractionFreeClosure {x : D} (hx : x ∈ subtractionFreeClosure s)
    (hx0 : x ≠ 0) (n : ℤ) : x ^ n ∈ subtractionFreeClosure s := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact one_mem_subtractionFreeClosure hx hx0
  | succ m ih =>
    rw [zpow_add_one₀ hx0]
    exact mul_mem_subtractionFreeClosure ih hx
  | pred m ih =>
    rw [zpow_sub_one₀ hx0]
    exact mul_mem_subtractionFreeClosure ih (inv_mem_subtractionFreeClosure hx)

/-- The subtraction-free closure contains the products of the lists of its elements, once it
contains `1`. -/
theorem list_prod_mem_subtractionFreeClosure (h1 : (1 : D) ∈ subtractionFreeClosure s)
    {l : List D} (hl : ∀ x ∈ l, x ∈ subtractionFreeClosure s) :
    l.prod ∈ subtractionFreeClosure s := by
  induction l with
  | nil => rwa [List.prod_nil]
  | cons a l ih =>
    rw [List.prod_cons]
    exact mul_mem_subtractionFreeClosure (hl a List.mem_cons_self)
      (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

/-- A ring homomorphism between division rings that sends a set `s` into the subtraction-free
closure of a set `t` sends the subtraction-free closure of `s` into that of `t`: it is enough
to check on generators that a homomorphism is subtraction-free. -/
theorem mapsTo_subtractionFreeClosure {E : Type*} [DivisionRing E] (φ : D →+* E) {t : Set E}
    (h : ∀ x ∈ s, φ x ∈ subtractionFreeClosure t) :
    Set.MapsTo φ (subtractionFreeClosure s) (subtractionFreeClosure t) :=
  subtractionFreeClosure_subset (S := φ ⁻¹' subtractionFreeClosure t) h
    (fun x hx y hy => by
      rw [Set.mem_preimage, map_add]
      exact add_mem_subtractionFreeClosure hx hy)
    (fun x hx y hy => by
      rw [Set.mem_preimage, map_mul]
      exact mul_mem_subtractionFreeClosure hx hy)
    fun x hx => by
      rw [Set.mem_preimage, map_inv₀]
      exact inv_mem_subtractionFreeClosure hx

end DivisionRing
