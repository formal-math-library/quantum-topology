/-
Lifts of small triangles: the group identities behind them.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Group

/-!
# Lifts of small triangles

In a group with a subgroup `L` let `σ` be a quarter turn of a handle, `A` the twist about its
first circle, so that `B = σ⁻¹ A σ` is the twist about the second, and let `D` be a twist with
`σ⁻¹ D σ = P B P⁻¹`, `P` in `L`.  If `L` contains `A` and `σ⁴` and the half turn `σ²` carries `P`
into `L`, the elements `σ^(-ε) A^e σ^ε'` and `σ^(-ε) D^e σ^ε'`, all exponents signs, lie in
`L σ^(±1) L`.  So the small triangles of the covering close up.

## Main results

* `StableMappingClass.Torelli.exists_turn_eq_of_twist`
* `StableMappingClass.Torelli.exists_turn_eq_of_push`
-/

namespace StableMappingClass.Torelli

variable {G : Type*} [Group G] {L : Subgroup G} {σ A B D P : G}

/-- An odd power of `σ` with exponent at most three is `σ` or `σ⁻¹` up to `σ⁴`. -/
theorem exists_turn_of_odd (h4 : σ ^ 4 ∈ L) {n : ℤ} (hn : n = 1 ∨ n = -1 ∨ n = 3 ∨ n = -3) :
    ∃ l ∈ L, ∃ δ : ℤˣ, σ ^ n = σ ^ (δ : ℤ) * l := by
  have h4' : σ ^ (4 : ℤ) ∈ L := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact h4
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨1, L.one_mem, 1, by simp⟩
  · exact ⟨1, L.one_mem, -1, by simp⟩
  · exact ⟨σ ^ (4 : ℤ), h4', -1, by rw [← zpow_add]; norm_num⟩
  · exact ⟨σ ^ (-4 : ℤ), by rw [zpow_neg]; exact L.inv_mem h4', 1, by rw [← zpow_add]; norm_num⟩

/-- The twist about the second circle, conjugated into `σ`. -/
theorem twist_zpow_eq (hB : B = A⁻¹ * σ * A⁻¹) (e : ℤˣ) :
    B ^ (e : ℤ) = A ^ (-(e : ℤ)) * σ ^ (e : ℤ) * A ^ (-(e : ℤ)) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [hB]
  · simp [hB, mul_assoc]

/-- Turns about the handle carried past a twist of the second circle. -/
theorem exists_turn_eq_of_twist (hA : A ∈ L) (h4 : σ ^ 4 ∈ L) (hσA : Commute (σ ^ 2) A)
    (hAB : σ⁻¹ * A * σ = B) (hB : B = A⁻¹ * σ * A⁻¹) (ε ε' e : ℤˣ) :
    ∃ l ∈ L, ∃ l' ∈ L, ∃ δ : ℤˣ,
      σ ^ (-(ε : ℤ)) * A ^ (e : ℤ) * σ ^ (ε' : ℤ) = l * σ ^ (δ : ℤ) * l' := by
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ -(ε : ℤ) = 2 * j - 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨0, Or.inl rfl, rfl⟩, ⟨1, Or.inr rfl, rfl⟩]
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℤ, (i = 0 ∨ i = -1) ∧ (ε' : ℤ) = 1 + 2 * i := by
    rcases Int.units_eq_one_or ε' with rfl | rfl
    exacts [⟨0, Or.inl rfl, rfl⟩, ⟨-1, Or.inr rfl, rfl⟩]
  have hodd : (e : ℤ) + 2 * j + 2 * i = 1 ∨ (e : ℤ) + 2 * j + 2 * i = -1 ∨
      (e : ℤ) + 2 * j + 2 * i = 3 ∨ (e : ℤ) + 2 * j + 2 * i = -3 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hi with rfl | rfl <;> decide
  obtain ⟨l₀, hl₀, δ, hδ⟩ := exists_turn_of_odd h4 hodd
  have hc : ∀ m n : ℤ, Commute ((σ ^ (2 : ℕ)) ^ m) (A ^ n) := fun m n => hσA.zpow_zpow m n
  have h2 : ∀ m : ℤ, (σ ^ (2 : ℕ)) ^ m = σ ^ (2 * m) := fun m => by
    rw [← zpow_natCast σ 2, ← zpow_mul]; norm_num
  have hconj : (σ⁻¹ * A * σ) ^ (e : ℤ) = σ⁻¹ * A ^ (e : ℤ) * σ := by
    simpa using conj_zpow (a := σ⁻¹) (b := A) (i := (e : ℤ))
  rw [hAB, twist_zpow_eq hB e] at hconj
  refine ⟨A ^ (-(e : ℤ)), L.zpow_mem hA _, l₀ * A ^ (-(e : ℤ)),
    L.mul_mem hl₀ (L.zpow_mem hA _), δ, ?_⟩
  calc σ ^ (-(ε : ℤ)) * A ^ (e : ℤ) * σ ^ (ε' : ℤ)
      = σ ^ (2 * j) * (σ⁻¹ * A ^ (e : ℤ) * σ) * σ ^ (2 * i) := by rw [hj', hi']; group
    _ = (σ ^ (2 * j) * A ^ (-(e : ℤ))) * σ ^ (e : ℤ) * (A ^ (-(e : ℤ)) * σ ^ (2 * i)) := by
        rw [← hconj]; group
    _ = A ^ (-(e : ℤ)) * σ ^ ((e : ℤ) + 2 * j + 2 * i) * A ^ (-(e : ℤ)) := by
        rw [← h2 j, ← h2 i, (hc j _).eq, ← (hc i _).eq, h2, h2]; group
    _ = A ^ (-(e : ℤ)) * σ ^ (δ : ℤ) * (l₀ * A ^ (-(e : ℤ))) := by rw [hδ]; group

/-- Turns about the handle carried past a twist through a neighbouring handle. -/
theorem exists_turn_eq_of_push (hA : A ∈ L) (hP : P ∈ L) (h4 : σ ^ 4 ∈ L)
    (hσA : Commute (σ ^ 2) A) (hJ : σ ^ 2 * P * (σ ^ 2)⁻¹ ∈ L) (hAB : σ⁻¹ * A * σ = B)
    (hB : B = A⁻¹ * σ * A⁻¹) (hD : σ⁻¹ * D * σ = P * B * P⁻¹) (ε ε' e : ℤˣ) :
    ∃ l ∈ L, ∃ l' ∈ L, ∃ δ : ℤˣ,
      σ ^ (-(ε : ℤ)) * D ^ (e : ℤ) * σ ^ (ε' : ℤ) = l * σ ^ (δ : ℤ) * l' := by
  obtain ⟨u, hu, u', hu', δ, hδ⟩ := exists_turn_eq_of_twist hA h4 hσA hAB hB ε ε' e
  have h4' : σ ^ (4 : ℤ) ∈ L := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact h4
  have hJ' : σ ^ (2 : ℤ) * P * σ ^ (-2 : ℤ) ∈ L := by
    rwa [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hJ'' : σ ^ (-2 : ℤ) * P * σ ^ (2 : ℤ) ∈ L := by
    have := L.mul_mem (L.mul_mem (L.inv_mem h4') hJ') h4'
    convert this using 1; group
  -- the conjugates of `P` by the half turns
  have hP' : ∀ c : ℤ, c = 0 ∨ c = 2 ∨ c = -2 → σ ^ c * P * σ ^ (-c) ∈ L := by
    rintro c (rfl | rfl | rfl)
    · simpa using hP
    · exact hJ'
    · simpa using hJ''
  have hconjA : (σ⁻¹ * A * σ) ^ (e : ℤ) = σ⁻¹ * A ^ (e : ℤ) * σ := by
    simpa using conj_zpow (a := σ⁻¹) (b := A) (i := (e : ℤ))
  have hconjD : (σ⁻¹ * D * σ) ^ (e : ℤ) = σ⁻¹ * D ^ (e : ℤ) * σ := by
    simpa using conj_zpow (a := σ⁻¹) (b := D) (i := (e : ℤ))
  rw [hD, conj_zpow, ← hAB, hconjA] at hconjD
  have key : σ ^ (-(ε : ℤ)) * D ^ (e : ℤ) * σ ^ (ε' : ℤ) =
      (σ ^ (1 - (ε : ℤ)) * P * σ ^ (-(1 - (ε : ℤ)))) *
        (σ ^ (-(ε : ℤ)) * A ^ (e : ℤ) * σ ^ (ε' : ℤ)) *
        (σ ^ (1 - (ε' : ℤ)) * P * σ ^ (-(1 - (ε' : ℤ))))⁻¹ := by
    have hDe : D ^ (e : ℤ) = σ * (P * (σ⁻¹ * A ^ (e : ℤ) * σ) * P⁻¹) * σ⁻¹ := by
      rw [hconjD]; group
    rw [hDe]; group
  refine ⟨_, L.mul_mem (hP' (1 - (ε : ℤ)) ?_) hu, _,
    L.mul_mem hu' (L.inv_mem (hP' (1 - (ε' : ℤ)) ?_)), δ, ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp
  · rw [key, hδ]; group

end StableMappingClass.Torelli
