import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Set.Basic

/-!
# Left-invariant strict total orders and positive cones

Elementary facts on a relation `lt` on a group that is a strict total order and is invariant
under multiplication on the left. Everything is stated for a bare relation, so that the lemmas
apply to any packaging of left-orderable groups.

## Main results

* `LeftInvariantOrder.isStrictTotalOrder_of`: a strict total order from irreflexivity,
  transitivity and comparability.
* `LeftInvariantOrder.exists_of_cone`: a subset `P` of a group that is closed under products and
  such that every `g` satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` is the set of the
  elements above `1` for a left-invariant strict total order.
* `LeftInvariantOrder.cone_mul`, `LeftInvariantOrder.cone_trichotomy`: conversely the elements
  above `1` form such a subset.
* `LeftInvariantOrder.eq_one_of_pow_eq_one`: a group with such an order has no torsion.
* `LeftInvariantOrder.exists_rightInvariant`: such an order gives a right-invariant one with the
  same elements above `1`.
-/

namespace LeftInvariantOrder

variable {G : Type*} [Group G]

/-- A relation that is irreflexive, transitive and compares any two distinct elements is a
strict total order. -/
theorem isStrictTotalOrder_of {α : Type*} (r : α → α → Prop) (hirr : ∀ a, ¬r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (htri : ∀ a b, r a b ∨ a = b ∨ r b a) :
    IsStrictTotalOrder α r where
  trichotomous a b h1 h2 := by
    rcases htri a b with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2
  irrefl := hirr
  trans := htrans

/-- A subset `P` of a group that is closed under products and such that every element `g`
satisfies exactly one of `g = 1`, `g ∈ P`, `g⁻¹ ∈ P` defines a strict total order invariant
under multiplication on the left, for which `g` is below `h` when `g⁻¹ * h ∈ P`. -/
theorem exists_of_cone (P : Set G) (hmul : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P)
    (htri : ∀ g : G, (g = 1 ∧ g ∉ P ∧ g⁻¹ ∉ P) ∨ (g ≠ 1 ∧ g ∈ P ∧ g⁻¹ ∉ P) ∨
      (g ≠ 1 ∧ g ∉ P ∧ g⁻¹ ∈ P)) :
    ∃ lt : G → G → Prop, IsStrictTotalOrder G lt ∧
      (∀ f g h : G, lt g h → lt (f * g) (f * h)) ∧ ∀ g h : G, lt g h ↔ g⁻¹ * h ∈ P := by
  refine ⟨fun g h => g⁻¹ * h ∈ P, isStrictTotalOrder_of _ ?_ ?_ ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro a h
    rw [inv_mul_cancel] at h
    rcases htri 1 with h' | h' | h'
    · exact h'.2.1 h
    · exact h'.1 rfl
    · exact h'.1 rfl
  · intro a b c hab hbc
    have h := hmul _ hab _ hbc
    rwa [mul_assoc, mul_inv_cancel_left] at h
  · intro a b
    rcases htri (a⁻¹ * b) with h | h | h
    · exact Or.inr (Or.inl (inv_mul_eq_one.mp h.1))
    · exact Or.inl h.2.1
    · refine Or.inr (Or.inr ?_)
      have h2 := h.2.2
      rwa [mul_inv_rev, inv_inv] at h2
  · intro f g h hgh
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- For a left-invariant relation on a group, `1` is below `g⁻¹` exactly when `g` is
below `1`. -/
theorem one_lt_inv_iff {lt : G → G → Prop}
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) (g : G) : lt 1 g⁻¹ ↔ lt g 1 := by
  constructor
  · intro h
    have h1 := hl g _ _ h
    rwa [mul_one, mul_inv_cancel] at h1
  · intro h
    have h1 := hl g⁻¹ _ _ h
    rwa [inv_mul_cancel, mul_one] at h1

/-- The elements above `1` for a left-invariant transitive relation on a group are closed
under products. -/
theorem cone_mul {lt : G → G → Prop} [IsTrans G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {a b : G} (ha : lt 1 a) (hb : lt 1 b) :
    lt 1 (a * b) := by
  have h1 : lt (a * 1) (a * b) := hl a 1 b hb
  rw [mul_one] at h1
  exact IsTrans.trans _ _ _ ha h1

/-- For a left-invariant strict total order on a group, every element `g` satisfies exactly one
of `g = 1`, `1 < g`, `1 < g⁻¹`. -/
theorem cone_trichotomy {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) (g : G) :
    (g = 1 ∧ ¬lt 1 g ∧ ¬lt 1 g⁻¹) ∨ (g ≠ 1 ∧ lt 1 g ∧ ¬lt 1 g⁻¹) ∨
      (g ≠ 1 ∧ ¬lt 1 g ∧ lt 1 g⁻¹) := by
  have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
  have htr : ∀ a b c, lt a b → lt b c → lt a c := fun a b c => IsTrans.trans (r := lt) a b c
  rw [one_lt_inv_iff hl]
  by_cases h1 : lt 1 g
  · refine Or.inr (Or.inl ⟨?_, h1, fun h2 => hirr _ (htr _ _ _ h1 h2)⟩)
    rintro rfl
    exact hirr _ h1
  · by_cases h2 : lt g 1
    · refine Or.inr (Or.inr ⟨?_, h1, h2⟩)
      rintro rfl
      exact hirr _ h2
    · exact Or.inl ⟨(Std.Trichotomous.trichotomous (r := lt) _ _ h1 h2).symm, h1, h2⟩

/-- For a left-invariant transitive relation on a group, the positive powers of an element
above `1` are above `1`. -/
theorem one_lt_pow {lt : G → G → Prop} [IsTrans G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {g : G} (hg : lt 1 g) (k : ℕ) :
    lt 1 (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [pow_succ]
    exact cone_mul hl ih hg

/-- A group with a left-invariant strict total order has no torsion: an element with a trivial
positive power is trivial. -/
theorem eq_one_of_pow_eq_one {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) {g : G} {k : ℕ} (hk : k ≠ 0)
    (h : g ^ k = 1) : g = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hirr : ∀ a, ¬lt a a := fun a => Std.Irrefl.irrefl (r := lt) a
  rcases cone_trichotomy hl g with h1 | h1 | h1
  · exact h1.1
  · have h2 := one_lt_pow hl h1.2.1 m
    rw [h] at h2
    exact absurd h2 (hirr 1)
  · have h2 := one_lt_pow hl h1.2.2 m
    rw [inv_pow, h, inv_one] at h2
    exact absurd h2 (hirr 1)

/-- A left-invariant strict total order on a group gives a right-invariant one with the same
elements above `1`, for which `g` is below `h` when `h⁻¹` is below `g⁻¹` in the given order. -/
theorem exists_rightInvariant {lt : G → G → Prop} [IsStrictTotalOrder G lt]
    (hl : ∀ f g h : G, lt g h → lt (f * g) (f * h)) :
    ∃ lt' : G → G → Prop, IsStrictTotalOrder G lt' ∧
      (∀ f g h : G, lt' g h → lt' (g * f) (h * f)) ∧ ∀ g : G, lt' 1 g ↔ lt 1 g := by
  refine ⟨fun g h => lt h⁻¹ g⁻¹, isStrictTotalOrder_of _ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun a => Std.Irrefl.irrefl (r := lt) a⁻¹
  · exact fun a b c hab hbc => IsTrans.trans (r := lt) _ _ _ hbc hab
  · intro a b
    by_cases h1 : lt b⁻¹ a⁻¹
    · exact Or.inl h1
    · by_cases h2 : lt a⁻¹ b⁻¹
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (inv_injective
          (Std.Trichotomous.trichotomous (r := lt) _ _ h2 h1)))
  · intro f g h hgh
    rw [mul_inv_rev, mul_inv_rev]
    exact hl f⁻¹ _ _ hgh
  · intro g
    change lt g⁻¹ 1⁻¹ ↔ lt 1 g
    rw [inv_one]
    constructor
    · intro h
      have h1 := hl g _ _ h
      rwa [mul_inv_cancel, mul_one] at h1
    · intro h
      have h1 := hl g⁻¹ _ _ h
      rwa [mul_one, inv_mul_cancel] at h1

end LeftInvariantOrder
