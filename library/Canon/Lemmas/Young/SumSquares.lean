/-
The number of standard tableaux of a Young diagram and the identity `∑ (f^λ)² = m!`.
-/
import Canon.Lemmas.Young.Covers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The sum of the squares of the numbers of standard tableaux

A function `f` on Young diagrams with `f ⊥ = 1` whose value at a non-empty diagram is the sum of
its values at the diagrams with one box removed counts the chains `⊥ ⋖ ⋯ ⋖ μ` of Young's
lattice, that is, the standard tableaux of shape `μ`: the tableau records the order in which
the boxes are added.  Young's lattice is differential (a diagram has one more upper cover
than lower covers, and two different diagrams of equal size have as many common upper as common
lower covers), and this gives the two classical identities below.

## Main definitions

* `YoungDiagram.numStandard μ`: the number of chains `⊥ ⋖ ⋯ ⋖ μ`, that is, of standard
  tableaux of shape `μ`.

## Main results

* `YoungDiagram.sum_upperCovers_eq`: `∑_{ν ⋗ μ} f ν = (|μ| + 1) f μ`.
* `YoungDiagram.sum_sq_eq_factorial`: `∑_{|μ| = m} (f μ)² = m!`.
-/

open Finset

namespace YoungDiagram

variable {f : YoungDiagram → ℕ}

/-- Let `f` be a function on Young diagrams whose value at every non-empty diagram is the sum of
its values at the lower covers.  Then the sum of `f` over the upper covers of `μ` is `|μ| + 1`
times `f μ`. -/
theorem sum_upperCovers_eq (hrec : ∀ ν, ν ≠ ⊥ → f ν = ∑ μ ∈ ν.lowerCovers, f μ)
    (μ : YoungDiagram) : ∑ ρ ∈ μ.upperCovers, f ρ = (μ.card + 1) * f μ := by
  classical
  induction hm : μ.card using Nat.strong_induction_on generalizing μ with
  | _ m ih =>
    -- expand each upper cover over its lower covers and exchange the sums
    have h1 : ∑ ρ ∈ μ.upperCovers, f ρ =
        ∑ ν ∈ ofCard m, (μ.upperCovers ∩ ν.upperCovers).card * f ν := by
      calc ∑ ρ ∈ μ.upperCovers, f ρ
          = ∑ ρ ∈ μ.upperCovers, ∑ ν ∈ ρ.lowerCovers, f ν :=
            Finset.sum_congr rfl fun ρ hρ => hrec ρ (ne_bot_of_mem_upperCovers hρ)
        _ = ∑ ν ∈ ofCard m, ∑ _ρ ∈ μ.upperCovers ∩ ν.upperCovers, f ν := by
            refine Finset.sum_comm' fun ρ ν => ?_
            rw [Finset.mem_inter, mem_ofCard, mem_upperCovers_iff_mem_lowerCovers (μ := ν)]
            constructor
            · rintro ⟨h, h'⟩
              have := (mem_upperCovers.mp h).2
              have := (mem_lowerCovers.mp h').2
              exact ⟨⟨h, h'⟩, by omega⟩
            · rintro ⟨⟨h, h'⟩, -⟩
              exact ⟨h, h'⟩
        _ = ∑ ν ∈ ofCard m, (μ.upperCovers ∩ ν.upperCovers).card * f ν :=
            Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_const, smul_eq_mul]
    -- the same for the lower covers of `μ`
    have h2 : ∑ ν ∈ ofCard m, (μ.lowerCovers ∩ ν.lowerCovers).card * f ν =
        ∑ κ ∈ μ.lowerCovers, ∑ ν ∈ κ.upperCovers, f ν := by
      calc ∑ ν ∈ ofCard m, (μ.lowerCovers ∩ ν.lowerCovers).card * f ν
          = ∑ ν ∈ ofCard m, ∑ _κ ∈ μ.lowerCovers ∩ ν.lowerCovers, f ν :=
            Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ κ ∈ μ.lowerCovers, ∑ ν ∈ κ.upperCovers, f ν := by
            refine Finset.sum_comm' fun ν κ => ?_
            rw [Finset.mem_inter, mem_ofCard, mem_upperCovers_iff_mem_lowerCovers (μ := κ)]
            constructor
            · rintro ⟨-, h, h'⟩
              exact ⟨h', h⟩
            · rintro ⟨h', h⟩
              have := (mem_lowerCovers.mp h).2
              have := (mem_lowerCovers.mp h').2
              exact ⟨by omega, h, h'⟩
    -- the induction hypothesis for the lower covers
    have h3 : ∑ κ ∈ μ.lowerCovers, ∑ ν ∈ κ.upperCovers, f ν = m * f μ := by
      have h4 : ∑ κ ∈ μ.lowerCovers, ∑ ν ∈ κ.upperCovers, f ν =
          ∑ κ ∈ μ.lowerCovers, m * f κ := by
        refine Finset.sum_congr rfl fun κ hκ => ?_
        have hκc := (mem_lowerCovers.mp hκ).2
        rw [ih κ.card (by omega) κ rfl]
        congr 1
        omega
      rw [h4, ← Finset.mul_sum]
      by_cases hμ : μ = ⊥
      · subst hμ
        rw [card_bot] at hm
        rw [← hm, zero_mul, zero_mul]
      · rw [← hrec μ hμ]
    -- split off the term `ν = μ`
    have hμm : μ ∈ ofCard m := mem_ofCard.mpr hm
    have h5 : ∀ ν ∈ (ofCard m).erase μ,
        (μ.upperCovers ∩ ν.upperCovers).card * f ν =
          (μ.lowerCovers ∩ ν.lowerCovers).card * f ν := by
      intro ν hν
      obtain ⟨hne, hνm⟩ := Finset.mem_erase.mp hν
      rw [card_upperCovers_inter (Ne.symm hne) (hm.trans (mem_ofCard.mp hνm).symm)]
    have h6 : ∑ ν ∈ ofCard m, (μ.lowerCovers ∩ ν.lowerCovers).card * f ν =
        μ.lowerCovers.card * f μ +
          ∑ ν ∈ (ofCard m).erase μ, (μ.lowerCovers ∩ ν.lowerCovers).card * f ν := by
      rw [← Finset.add_sum_erase _ _ hμm, Finset.inter_self]
    rw [h1, ← Finset.add_sum_erase _ _ hμm, Finset.sum_congr rfl h5, Finset.inter_self,
      card_upperCovers, add_mul, one_mul, add_right_comm, ← h6, h2, h3]
    ring

/-- Let `f` be a function on Young diagrams whose value at every non-empty diagram is the sum of
its values at the lower covers.  Then the sum of the squares of `f` over the diagrams with
`m + 1` boxes is `m + 1` times the sum over the diagrams with `m` boxes. -/
theorem sum_sq_ofCard_succ (hrec : ∀ ν, ν ≠ ⊥ → f ν = ∑ μ ∈ ν.lowerCovers, f μ) (m : ℕ) :
    ∑ ρ ∈ ofCard (m + 1), f ρ ^ 2 = (m + 1) * ∑ μ ∈ ofCard m, f μ ^ 2 := by
  calc ∑ ρ ∈ ofCard (m + 1), f ρ ^ 2
      = ∑ ρ ∈ ofCard (m + 1), ∑ μ ∈ ρ.lowerCovers, f ρ * f μ := by
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρ' : ρ ≠ ⊥ := by
          rintro rfl
          rw [mem_ofCard, card_bot] at hρ
          omega
        rw [← Finset.mul_sum, ← hrec ρ hρ', sq]
    _ = ∑ μ ∈ ofCard m, ∑ ρ ∈ μ.upperCovers, f ρ * f μ := by
        refine Finset.sum_comm' fun ρ μ => ?_
        rw [mem_ofCard, mem_ofCard, mem_upperCovers_iff_mem_lowerCovers]
        constructor
        · rintro ⟨h, h'⟩
          have := (mem_lowerCovers.mp h').2
          exact ⟨h', by omega⟩
        · rintro ⟨h', h⟩
          have := (mem_lowerCovers.mp h').2
          exact ⟨by omega, h'⟩
    _ = ∑ μ ∈ ofCard m, (m + 1) * f μ ^ 2 := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [← Finset.sum_mul, sum_upperCovers_eq hrec, mem_ofCard.mp hμ, sq, mul_assoc]
    _ = (m + 1) * ∑ μ ∈ ofCard m, f μ ^ 2 := by rw [Finset.mul_sum]

/-- Let `f` be a function on Young diagrams with `f ⊥ = 1` whose value at every non-empty
diagram is the sum of its values at the lower covers, so that `f μ` is the number of standard
tableaux of shape `μ`.  Then the squares of the values of `f` at the diagrams with `m` boxes
add up to `m!`. -/
theorem sum_sq_eq_factorial (h0 : f ⊥ = 1)
    (hrec : ∀ ν, ν ≠ ⊥ → f ν = ∑ μ ∈ ν.lowerCovers, f μ) (m : ℕ) :
    ∑ μ ∈ ofCard m, f μ ^ 2 = m.factorial := by
  induction m with
  | zero => rw [ofCard_zero, Finset.sum_singleton, h0, one_pow, Nat.factorial_zero]
  | succ m ih => rw [sum_sq_ofCard_succ hrec, ih, Nat.factorial_succ]

/-- The number of chains of length `m` in Young's lattice from the empty diagram to `μ`, each
step adding one box; it is zero unless `μ` has `m` boxes. -/
noncomputable def numChains : ℕ → YoungDiagram → ℕ
  | 0, μ => by classical exact if μ = ⊥ then 1 else 0
  | m + 1, μ => ∑ κ ∈ μ.lowerCovers, numChains m κ

/-- The number of standard tableaux of shape `μ`: the number of chains
`⊥ ⋖ μ₁ ⋖ ⋯ ⋖ μ` in Young's lattice, a standard tableau being the record of the order in
which the boxes of `μ` are added. -/
noncomputable def numStandard (μ : YoungDiagram) : ℕ :=
  numChains μ.card μ

/-- The empty diagram has one standard tableau. -/
@[simp]
theorem numStandard_bot : numStandard ⊥ = 1 := by
  simp [numStandard, numChains]

/-- The number of standard tableaux of a non-empty shape is the sum of the numbers of standard
tableaux of the shapes with one box removed (remove the box with the largest entry). -/
theorem numStandard_eq_sum {ν : YoungDiagram} (hν : ν ≠ ⊥) :
    numStandard ν = ∑ μ ∈ ν.lowerCovers, numStandard μ := by
  obtain ⟨m, hm⟩ : ∃ m, ν.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hν (eq_bot_of_card_eq_zero h)
  rw [numStandard, hm, numChains]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have := (mem_lowerCovers.mp hμ).2
  rw [numStandard, show μ.card = m by omega]

/-- The squares of the numbers of standard tableaux of the shapes with `m` boxes add up to
`m!`. -/
theorem sum_numStandard_sq (m : ℕ) : ∑ μ ∈ ofCard m, numStandard μ ^ 2 = m.factorial :=
  sum_sq_eq_factorial numStandard_bot (fun _ hν => numStandard_eq_sum hν) m

end YoungDiagram
