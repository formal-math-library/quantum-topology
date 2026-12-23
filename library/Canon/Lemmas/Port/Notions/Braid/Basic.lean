import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# The braid group on `n` strands

The braid group is given by Artin's presentation. The generators are indexed by `Fin (n - 1)`,
so that `BraidGroup.σ i` is the classical generator with subscript `i + 1`, interchanging the
strands in the positions `i` and `i + 1` (counted from `0`).
-/

namespace Port

/-- The relators of Artin's presentation: the commutators of two generators whose indices differ
by at least two, and the relators `σᵢσⱼσᵢ(σⱼσᵢσⱼ)⁻¹` for neighbouring indices. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
  {r | ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group `B_n`: generators `σ₀, …, σ_{n-2}`, far-apart ones commute and neighbouring
ones satisfy the braid relation.

-/
def BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)
deriving Group

namespace BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- Artin's generator: the strand in position `i` crosses the one in position `i + 1`
positively.

-/
def σ (i : Fin (n - 1)) : BraidGroup n := PresentedGroup.of i

/-- A braid is a product of generators and their inverses. -/
theorem induction_on {C : BraidGroup n → Prop} (β : BraidGroup n) (one : C 1)
    (σ_mul : ∀ i β, C β → C (σ i * β)) (inv_σ_mul : ∀ i β, C β → C ((σ i)⁻¹ * β)) : C β := by
  have h : β ∈ Subgroup.closure (Set.range (σ (n := n))) := by
    have := PresentedGroup.closure_range_of (braidRels n)
    exact this ▸ Subgroup.mem_top β
  induction h using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact σ_mul i y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact inv_σ_mul i y ih

/-- The homomorphism out of the braid group given by images of the generators that satisfy
Artin's relations. -/
def lift (f : Fin (n - 1) → G)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := f) (rels := braidRels n) <| by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hcomm i j h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact hbraid i j h

@[simp]
theorem lift_σ (f : Fin (n - 1) → G) (hcomm hbraid) (i : Fin (n - 1)) :
    lift f hcomm hbraid (σ i) = f i :=
  PresentedGroup.toGroup.of _

/-- The position `i` of the left strand at a generator, among the `n` positions. -/
def left (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- The position `i + 1` of the right strand at a generator, among the `n` positions. -/
def right (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

end BraidGroup

end Port
