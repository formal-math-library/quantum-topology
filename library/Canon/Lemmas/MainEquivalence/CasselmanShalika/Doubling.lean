import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith

/-!
# Doubling

For a triangular family of complexes `s ν κ` with `s κ κ` a line in degree zero, suppose that the
sum of some members of a family `e η` is built from the products of `s ν κ` with the members `t ν μ`
of a second such family, the sum being without `e o` unless `κ = μ`.  If every `η` with `e η` not
zero occurs in the sum for some pair `κ = μ` and the `e η` with `η ≠ o` live in positive degrees,
then all `s ν κ` with `ν ≠ κ` vanish: a lower bound `b` for the `e η` is one for all of them, so
`2 b` is one for the `e η`.

Over a field only the sets of degrees of the complexes matter, so the statement is about sets of
integers.  It is the last step of the geometric Casselman–Shalika formula.

## Main definitions

* `SatakeTheory.MainEquivalence.IsFilteredBy`: what exact sequences say about the degrees of a complex
  with a finite filtration.

## Main results

* `SatakeTheory.MainEquivalence.eq_empty_of_isFilteredBy`: doubling.
-/

open scoped Pointwise

namespace SatakeTheory.MainEquivalence

/-- The relation between the set `T` of the degrees of a complex and those of the pieces of a finite
filtration: a degree of the complex is one of a piece, and a degree of a piece is one of the
complex or next to one of another piece. -/
structure IsFilteredBy (T : Set ℤ) {J : Type*} (P : J → Set ℤ) : Prop where
  /-- A degree of the complex is a degree of a piece. -/
  exists_mem : ∀ n ∈ T, ∃ j, n ∈ P j
  /-- A degree of a piece is a degree of the complex or next to one of another piece. -/
  mem_or : ∀ j, ∀ n ∈ P j, n ∈ T ∨ ∃ i, i ≠ j ∧ (n - 1 ∈ P i ∨ n + 1 ∈ P i)

namespace IsFilteredBy

variable {T T' Q : Set ℤ} {J : Type*} {P : J → Set ℤ}

/-- Nothing is built from nothing. -/
theorem empty : IsFilteredBy ∅ fun _ : J => ∅ :=
  ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩

/-- One more piece in a filtration: a long exact sequence relates the degrees `T` of the complex,
`Q` of the piece and `T'` of what is left. -/
theorem update [DecidableEq J] (h : IsFilteredBy T' P) {j : J} (hj : P j = ∅)
    (h₁ : ∀ n ∈ T, n ∈ T' ∨ n ∈ Q) (h₂ : ∀ n ∈ T', n ∈ T ∨ n - 1 ∈ Q ∨ n + 1 ∈ Q)
    (h₃ : ∀ n ∈ Q, n ∈ T ∨ n - 1 ∈ T' ∨ n + 1 ∈ T') :
    IsFilteredBy T (Function.update P j Q) := by
  have hP {i : J} {n : ℤ} (hn : n ∈ P i) : i ≠ j ∧ n ∈ Function.update P j Q i := by
    have hij : i ≠ j := by
      rintro rfl
      rw [hj] at hn
      exact hn
    exact ⟨hij, by rwa [Function.update_of_ne hij]⟩
  refine ⟨fun n hn => ?_, fun i n hn => ?_⟩
  · obtain hn | hn := h₁ n hn
    · obtain ⟨i, hi⟩ := h.exists_mem n hn
      exact ⟨i, (hP hi).2⟩
    · exact ⟨j, by rwa [Function.update_self]⟩
  · obtain rfl | hij := eq_or_ne i j
    · rw [Function.update_self] at hn
      refine (h₃ n hn).imp_right fun hn => ?_
      obtain hn | hn := hn
      · obtain ⟨l, hl⟩ := h.exists_mem _ hn
        exact ⟨l, (hP hl).1, Or.inl (hP hl).2⟩
      · obtain ⟨l, hl⟩ := h.exists_mem _ hn
        exact ⟨l, (hP hl).1, Or.inr (hP hl).2⟩
    · rw [Function.update_of_ne hij] at hn
      obtain hn | ⟨l, hl, hn⟩ := h.mem_or i n hn
      · exact (h₂ n hn).imp_right fun hn => ⟨j, hij.symm, by rwa [Function.update_self]⟩
      · exact Or.inr ⟨l, hl, hn.imp (fun hn => (hP hn).2) fun hn => (hP hn).2⟩

end IsFilteredBy

variable {ι : Type*} {o : ι} {s t : ι → ι → Set ℤ} {e : ι → Set ℤ} {m : ι → ι → Set ι} {d : ι → ℕ}

/-- A lower bound for the `e η`, `η ≠ o`, is one for all members off the diagonal. -/
private theorem le_of_forall_le (hs : ∀ ν κ, (s ν κ).Nonempty → ν = κ ∨ d ν < d κ)
    (ht : ∀ ν κ, (t ν κ).Nonempty → ν = κ ∨ d ν < d κ) (hs₀ : ∀ κ, s κ κ = {0})
    (ht₀ : ∀ κ, t κ κ = {0}) (hm : ∀ κ μ, o ∈ m κ μ → κ = μ)
    (h : ∀ κ μ, IsFilteredBy (⋃ η ∈ m κ μ, e η) fun ν => s ν κ + t ν μ) {b : ℤ} (hb : 1 ≤ b)
    (he : ∀ η, η ≠ o → ∀ n ∈ e η, b ≤ n) (l : ℕ) :
    ∀ ν κ, d ν ≤ l → ν ≠ κ → (∀ n ∈ s ν κ, b ≤ n) ∧ ∀ n ∈ t ν κ, b ≤ n := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro ν κ hν hκ
    by_cases hνκ : d ν < d κ
    swap
    · exact ⟨fun n hn => ((hs ν κ ⟨n, hn⟩).elim hκ hνκ).elim,
        fun n hn => ((ht ν κ ⟨n, hn⟩).elim hκ hνκ).elim⟩
    -- the total for a pair of different members is in degrees at least `b`
    have h₀ {κ μ : ι} (hκμ : κ ≠ μ) {n : ℤ} (hn : n ∈ ⋃ η ∈ m κ μ, e η) : b ≤ n := by
      simp only [Set.mem_iUnion] at hn
      obtain ⟨η, hη, hn⟩ := hn
      exact he η (fun h => hκμ (hm κ μ (h ▸ hη))) n hn
    -- the pieces below `ν` are in degrees at least `b + 1`
    have hlt {i : ι} (hi : d i < d ν) : i ≠ κ := fun h => by lia
    have h₁ {i : ι} {n : ℤ} (hi : i ≠ ν) (hn : n ∈ s i κ + t i ν) : b + 1 ≤ n := by
      obtain ⟨x, hx, y, hy, rfl⟩ := hn
      have h := (ht i ν ⟨y, hy⟩).resolve_left hi
      have := (ih (d i) (by lia) i κ le_rfl (hlt h)).1 x hx
      have := (ih (d i) (by lia) i ν le_rfl hi).2 y hy
      simp only
      lia
    have h₂ {i : ι} {n : ℤ} (hi : i ≠ ν) (hn : n ∈ s i ν + t i κ) : b + 1 ≤ n := by
      obtain ⟨x, hx, y, hy, rfl⟩ := hn
      have h := (hs i ν ⟨x, hx⟩).resolve_left hi
      have := (ih (d i) (by lia) i κ le_rfl (hlt h)).2 y hy
      have := (ih (d i) (by lia) i ν le_rfl hi).1 x hx
      simp only
      lia
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · obtain hn | ⟨i, hi, hn⟩ := (h κ ν).mem_or ν n (by simpa [ht₀] using hn)
      · exact h₀ hκ.symm hn
      · obtain hn | hn := hn <;> linarith [h₁ hi hn]
    · obtain hn | ⟨i, hi, hn⟩ := (h ν κ).mem_or ν n (by simpa [hs₀] using hn)
      · exact h₀ hκ hn
      · obtain hn | hn := hn <;> linarith [h₂ hi hn]

/-- **Doubling.**  Let `s` and `t` be families of sets of degrees, `{0}` on the diagonal and empty
unless the height `d` goes up, and let the union of the `e η` with `η ∈ m κ μ` be built from the
sums of `s ν κ` and `t ν μ`.  If `o ∈ m κ μ` for `κ = μ` only, every `η` with `e η` not empty is in
some `m κ κ` and the `e η` with `η ≠ o` are positive, then all `s ν κ` and `t ν κ` off the diagonal
are empty. -/
theorem eq_empty_of_isFilteredBy (hs : ∀ ν κ, (s ν κ).Nonempty → ν = κ ∨ d ν < d κ)
    (ht : ∀ ν κ, (t ν κ).Nonempty → ν = κ ∨ d ν < d κ) (hs₀ : ∀ κ, s κ κ = {0})
    (ht₀ : ∀ κ, t κ κ = {0}) (hm : ∀ κ μ, o ∈ m κ μ → κ = μ)
    (hm' : ∀ η, (e η).Nonempty → ∃ κ, η ∈ m κ κ)
    (h : ∀ κ μ, IsFilteredBy (⋃ η ∈ m κ μ, e η) fun ν => s ν κ + t ν μ)
    (he : ∀ η, η ≠ o → ∀ n ∈ e η, 1 ≤ n) {ν κ : ι} (hνκ : ν ≠ κ) : s ν κ = ∅ ∧ t ν κ = ∅ := by
  have hb (b : ℕ) : ∀ η, η ≠ o → ∀ n ∈ e η, (b : ℤ) + 1 ≤ n := by
    induction b with
    | zero => simpa using he
    | succ b ih =>
      intro η hη n hn
      obtain ⟨κ, hκ⟩ := hm' η ⟨n, hn⟩
      obtain ⟨ν, x, hx, y, hy, rfl⟩ := (h κ κ).exists_mem n (Set.mem_biUnion hκ hn)
      obtain rfl | hνκ := eq_or_ne ν κ
      · rw [hs₀, Set.mem_singleton_iff] at hx
        rw [ht₀, Set.mem_singleton_iff] at hy
        have := he η hη _ hn
        simp [hx, hy] at this
      · have h₁ := le_of_forall_le hs ht hs₀ ht₀ hm h (by lia) ih (d ν) ν κ le_rfl hνκ
        have := h₁.1 x hx
        have := h₁.2 y hy
        simp only [Nat.cast_add, Nat.cast_one]
        lia
  have h₁ (b : ℕ) := le_of_forall_le hs ht hs₀ ht₀ hm h (b := b + 1) (by lia) (hb b) (d ν) ν κ
    le_rfl hνκ
  constructor <;> refine Set.eq_empty_of_forall_notMem fun n hn => ?_
  · linarith [(h₁ n.toNat).1 n hn, Int.self_le_toNat n]
  · linarith [(h₁ n.toNat).2 n hn, Int.self_le_toNat n]

end SatakeTheory.MainEquivalence
