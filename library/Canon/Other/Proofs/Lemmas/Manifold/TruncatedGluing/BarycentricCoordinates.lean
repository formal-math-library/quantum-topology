import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Coordinates in the barycentric subdivision of a truncated tetrahedron

Sort the barycentric coordinates of a point decreasingly, `z 0 ≥ z 1 ≥ z 2 ≥ z 3`. Its coordinates
at the centres of the simplices on the first `j + 1` vertices are `(j + 1) (z j - z (j + 1))`. The
plane at `2/3` of the first corner in the subdivision is `z 0 - z 1 = 2/3`; moving along the rays
from that corner, only where `z 0 > 1/2`, carries it onto the plane `z 0 = 2/3`. With
`s = 1 - z 0` and `μ = z 1` it multiplies all coordinates but the first by
`1 + μ (1 - 2s) / (s (s + 3μ))`.

## Main definitions

* `Canon.BarycentricChamber.IsSorted`, `Canon.BarycentricChamber.toCentred`,
  `Canon.BarycentricChamber.ofCentred`;
* `Canon.BarycentricChamber.push`, `Canon.BarycentricChamber.pull`.

## Main results

* `Canon.BarycentricChamber.push_spec`, `Canon.BarycentricChamber.pull_spec`;
* `Canon.BarycentricChamber.eq_of_antitone`: a function of orders that no transposition of
  neighbours with equal coordinates changes is the same at all decreasing orders.
-/

noncomputable section

open scoped Classical
open Finset

namespace Canon.BarycentricChamber

/-- Barycentric coordinates listed decreasingly. -/
def IsSorted (z : Fin 4 → ℝ) : Prop :=
  0 ≤ z 3 ∧ z 3 ≤ z 2 ∧ z 2 ≤ z 1 ∧ z 1 ≤ z 0 ∧ z 0 + z 1 + z 2 + z 3 = 1

theorem isSorted_iff {z : Fin 4 → ℝ} : IsSorted z ↔ z ∈ stdSimplex ℝ (Fin 4) ∧ Antitone z := by
  constructor
  · rintro ⟨h3, h2, h1, h0, hs⟩
    refine ⟨⟨fun j ↦ ?_, by rw [Fin.sum_univ_four, hs]⟩, Fin.antitone_iff_succ_le.2 fun j ↦ ?_⟩ <;>
      fin_cases j <;> simp <;> linarith
  · rintro ⟨⟨h, hs⟩, ha⟩
    rw [Fin.sum_univ_four] at hs
    exact ⟨h 3, ha (by decide), ha (by decide), ha (by decide), hs⟩

/-- The coordinates at the centres of the point with sorted coordinates `z`. -/
def toCentred (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![z 0 - z 1, 2 * (z 1 - z 2), 3 * (z 2 - z 3), 4 * z 3]

/-- The sorted coordinates of the point with coordinates `x` at the centres. -/
def ofCentred (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + x 1 / 2 + x 2 / 3 + x 3 / 4, x 1 / 2 + x 2 / 3 + x 3 / 4, x 2 / 3 + x 3 / 4, x 3 / 4]

theorem toCentred_ofCentred (x : Fin 4 → ℝ) : toCentred (ofCentred x) = x := by
  funext j
  fin_cases j <;> simp [toCentred, ofCentred] <;> ring

theorem ofCentred_toCentred (z : Fin 4 → ℝ) : ofCentred (toCentred z) = z := by
  funext j
  fin_cases j <;> simp [toCentred, ofCentred]

theorem isSorted_ofCentred {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    IsSorted (ofCentred x) := by
  have h := hx.1
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [ofCentred] <;> linarith [h 0, h 1, h 2, h 3]

theorem toCentred_mem {z : Fin 4 → ℝ} (hz : IsSorted z) : toCentred z ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨h3, h2, h1, h0, hs⟩ := hz
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [toCentred] <;> linarith
  · rw [Fin.sum_univ_four]
    simp [toCentred]
    linarith

/-! ### Moving along the rays from the first corner -/

/-- The rate of pushing, at an ideal corner when `P`. -/
def pushRate (P : Prop) (z : Fin 4 → ℝ) : ℝ :=
  if P then z 1 * max 0 (2 * z 0 - 1) / ((1 - z 0) * (1 - z 0 + 3 * z 1)) else 0

/-- The rate of pulling, at an ideal corner when `P`. -/
def pullRate (P : Prop) (z : Fin 4 → ℝ) : ℝ :=
  if P then -(z 1 * max 0 (2 * z 0 - 1)) / ((1 - z 0) * (1 - z 0 + z 1)) else 0

/-- The point moved along the ray from the first corner at the rate `r`. -/
def dilate (r : ℝ) (z : Fin 4 → ℝ) (j : Fin 4) : ℝ := (1 + r) * z j - if j = 0 then r else 0

/-- The push from the truncation of the subdivision onto that of the tetrahedron. -/
def push (P : Prop) (z : Fin 4 → ℝ) : Fin 4 → ℝ := dilate (pushRate P z) z

/-- The pull back onto the truncation of the subdivision. -/
def pull (P : Prop) (z : Fin 4 → ℝ) : Fin 4 → ℝ := dilate (pullRate P z) z

theorem dilate_zero (z : Fin 4 → ℝ) : dilate 0 z = z := by
  funext j
  simp [dilate]

theorem dilate_dilate {r r' : ℝ} (h : (1 + r') * (1 + r) = 1) (z : Fin 4 → ℝ) :
    dilate r' (dilate r z) = z := by
  funext j
  simp only [dilate]
  linear_combination (z j - if j = 0 then 1 else 0) * h + (by split_ifs <;> ring :
    (if j = 0 then (1 : ℝ) else 0) * ((1 + r') * (1 + r) - 1) -
      ((1 + r') * (if j = 0 then r else 0) + if j = 0 then r' else 0) = 0)

theorem push_eq_self {P : Prop} {z : Fin 4 → ℝ} (h : P → z 0 ≤ 1 / 2) : push P z = z := by
  have : pushRate P z = 0 := by
    unfold pushRate
    split_ifs with hP
    · rw [max_eq_left (by linarith [h hP])]; simp
    · rfl
  rw [push, this, dilate_zero]

theorem pull_eq_self {P : Prop} {z : Fin 4 → ℝ} (h : P → z 0 ≤ 1 / 2) : pull P z = z := by
  have : pullRate P z = 0 := by
    unfold pullRate
    split_ifs with hP
    · rw [max_eq_left (by linarith [h hP])]; simp
    · rfl
  rw [pull, this, dilate_zero]

theorem isSorted_dilate {z : Fin 4 → ℝ} {r : ℝ} (hz : IsSorted z) (hc : 0 < 1 + r)
    (hs : (1 - z 0) * (1 + r) < 1 / 2) :
    IsSorted (dilate r z) ∧ dilate r z 0 = 1 - (1 - z 0) * (1 + r) ∧
      dilate r z 1 = (1 + r) * z 1 := by
  obtain ⟨h3, h2, h1, h0, hsum⟩ := hz
  have e (j : Fin 4) (hj : j ≠ 0) : dilate r z j = (1 + r) * z j := by simp [dilate, hj]
  have e0 : dilate r z 0 = 1 - (1 - z 0) * (1 + r) := by simp [dilate]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, e0, e 1 (by decide)⟩
  · rw [e 3 (by decide)]; positivity
  · rw [e 3 (by decide), e 2 (by decide)]; gcongr
  · rw [e 2 (by decide), e 1 (by decide)]; gcongr
  · rw [e 1 (by decide), e0]; nlinarith
  · rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    linear_combination (1 + r) * hsum

theorem pushFactor {s μ c : ℝ} (hμ : 0 ≤ μ) (hμs : μ ≤ s) (hs : s < 1 / 2)
    (hd : 1 ≤ 3 * (s + μ)) (hc : c = 1 + μ * (1 - 2 * s) / (s * (s + 3 * μ))) :
    0 < c ∧ s * c < 1 / 2 ∧ 1 / 3 ≤ s * c ∧ (s * c = 1 / 3 ↔ 3 * (s + μ) = 1) ∧
      (1 + -(μ * c * (1 - 2 * (s * c))) / (s * c * (s * c + μ * c))) * c = 1 := by
  have h0 : 0 < s := by linarith
  have hden : 0 < s + 3 * μ := by linarith
  have hN : 0 < s ^ 2 + s * μ + μ := by positivity
  have hc' : c = (s ^ 2 + s * μ + μ) / (s * (s + 3 * μ)) := by
    rw [hc]; field_simp; ring
  have hcpos : 0 < c := hc' ▸ div_pos hN (mul_pos h0 hden)
  have hsc : s * c = (s ^ 2 + s * μ + μ) / (s + 3 * μ) := by
    rw [hc']; field_simp
  refine ⟨hcpos, ?_, ?_, ?_, ?_⟩
  · rw [hsc, div_lt_iff₀ hden]; nlinarith
  · rw [hsc, le_div_iff₀ hden]; nlinarith
  · rw [hsc, div_eq_iff hden.ne']
    constructor <;> intro h
    · have : s * (3 * (s + μ) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h' <;> linarith
    · linear_combination (s / 3) * h
  · rw [hc']
    field_simp
    ring

theorem pullFactor {s μ c : ℝ} (hμ : 0 ≤ μ) (hs : s < 1 / 2) (hd : 1 / 3 ≤ s)
    (hc : c = 1 + -(μ * (1 - 2 * s)) / (s * (s + μ))) :
    0 < c ∧ s * c < 1 / 2 ∧ 1 ≤ 3 * (s * c + μ * c) ∧
      (1 + μ * c * (1 - 2 * (s * c)) / (s * c * (s * c + 3 * (μ * c)))) * c = 1 := by
  have h0 : 0 < s := by linarith
  have hden : 0 < s + μ := by linarith
  have hN : 0 < s ^ 2 + 3 * s * μ - μ := by nlinarith
  have hc' : c = (s ^ 2 + 3 * s * μ - μ) / (s * (s + μ)) := by
    rw [hc]; field_simp; ring
  have hcpos : 0 < c := hc' ▸ div_pos hN (mul_pos h0 hden)
  have hsc : s * c = (s ^ 2 + 3 * s * μ - μ) / (s + μ) := by
    rw [hc']; field_simp
  refine ⟨hcpos, ?_, ?_, ?_⟩
  · rw [hsc, div_lt_iff₀ hden]; nlinarith
  · have : s * c + μ * c = (s ^ 2 + 3 * s * μ - μ) / s := by
      rw [hc']; field_simp
    rw [this, ← mul_div_assoc, le_div_iff₀ h0]
    nlinarith
  · set N := s ^ 2 + 3 * s * μ - μ with hNdef
    have : (0 : ℝ) < s + 3 * μ := by linarith
    rw [hsc, hc', show N / (s + μ) + 3 * (μ * (N / (s * (s + μ)))) =
      N * (s + 3 * μ) / (s * (s + μ)) by field_simp]
    field_simp
    rw [hNdef]
    ring

/-- The push keeps the order, takes cut to cut and is undone by the pull. -/
theorem push_spec {P : Prop} {z : Fin 4 → ℝ} (hz : IsSorted z) (hT : P → z 0 - z 1 ≤ 2 / 3) :
    IsSorted (push P z) ∧ (P → push P z 0 ≤ 2 / 3) ∧ pull P (push P z) = z ∧
      (P → (push P z 0 = 2 / 3 ↔ z 0 - z 1 = 2 / 3)) := by
  obtain ⟨h3, h2, h1, h0, hsum⟩ := hz
  by_cases h : P → z 0 ≤ 1 / 2
  · rw [push_eq_self h]
    exact ⟨⟨h3, h2, h1, h0, hsum⟩, fun hP ↦ by linarith [h hP], pull_eq_self h,
      fun hP ↦ iff_of_false (by linarith [h hP]) (by linarith [h hP])⟩
  obtain ⟨hP, hw⟩ := Classical.not_imp.1 h
  rw [not_le] at hw
  obtain ⟨hc, hs, hs3, heq, hinv⟩ := pushFactor (s := 1 - z 0) (μ := z 1)
    (c := 1 + pushRate P z) (by linarith) (by linarith) (by linarith) (by linarith [hT hP]) (by
      rw [pushRate, if_pos hP, max_eq_right (by linarith)]
      congr 2
      ring)
  obtain ⟨hsort, e0, e1⟩ := isSorted_dilate ⟨h3, h2, h1, h0, hsum⟩ hc hs
  refine ⟨hsort, fun _ ↦ by rw [push, e0]; linarith, dilate_dilate ?_ z, fun _ ↦ ?_⟩
  · rw [pullRate, if_pos hP, push, e0, e1, max_eq_right (by linarith)]
    convert hinv using 4 <;> ring
  · rw [push, e0]
    exact ⟨fun h ↦ by linarith [heq.1 (by linarith)], fun h ↦ by linarith [heq.2 (by linarith)]⟩

/-- The pull keeps the order and is undone by the push. -/
theorem pull_spec {P : Prop} {z : Fin 4 → ℝ} (hz : IsSorted z) (hT : P → z 0 ≤ 2 / 3) :
    IsSorted (pull P z) ∧ (P → pull P z 0 - pull P z 1 ≤ 2 / 3) ∧ push P (pull P z) = z := by
  obtain ⟨h3, h2, h1, h0, hsum⟩ := hz
  by_cases h : P → z 0 ≤ 1 / 2
  · rw [pull_eq_self h]
    exact ⟨⟨h3, h2, h1, h0, hsum⟩, fun hP ↦ by linarith [h hP], push_eq_self h⟩
  obtain ⟨hP, hw⟩ := Classical.not_imp.1 h
  rw [not_le] at hw
  obtain ⟨hc, hs, hd, hinv⟩ := pullFactor (s := 1 - z 0) (μ := z 1)
    (c := 1 + pullRate P z) (by linarith) (by linarith) (by linarith [hT hP]) (by
      rw [pullRate, if_pos hP, max_eq_right (by linarith)]
      congr 2
      ring)
  obtain ⟨hsort, e0, e1⟩ := isSorted_dilate ⟨h3, h2, h1, h0, hsum⟩ hc hs
  refine ⟨hsort, fun _ ↦ by rw [pull, e0, e1]; linarith, dilate_dilate ?_ z⟩
  rw [pushRate, if_pos hP, pull, e0, e1, max_eq_right (by linarith)]
  convert hinv using 4 <;> ring

theorem push_apply_three {P : Prop} {z : Fin 4 → ℝ} (h : z 3 = 0) : push P z 3 = 0 := by
  simp [push, dilate, h]

theorem pull_apply_three {P : Prop} {z : Fin 4 → ℝ} (h : z 3 = 0) : pull P z 3 = 0 := by
  simp [pull, dilate, h]

theorem succ_spec : ∀ {j : Fin 4}, j ≠ 3 → j + 1 ≠ 0 ∧ j ≤ j + 1 := by decide

/-- With equal coordinates in the places `j`, `j + 1` the rates do not see the truncation at
either, and both coordinates are moved alike. -/
theorem push_comp_swap {P : Prop} {z : Fin 4 → ℝ} (hz : IsSorted z) {j : Fin 4} (hj : j ≠ 3)
    (h : z j = z (j + 1)) : push P z j = push P z (j + 1) := by
  obtain ⟨h3, h2, h1, h0, hsum⟩ := hz
  rcases eq_or_ne j 0 with rfl | hj0
  · have h' : z 0 = z 1 := h
    rw [push_eq_self fun _ ↦ by linarith]
    exact h
  · have := (succ_spec hj).1
    simp [push, dilate, hj0, this, h]

theorem pull_comp_swap {P : Prop} {z : Fin 4 → ℝ} (hz : IsSorted z) {j : Fin 4} (hj : j ≠ 3)
    (h : z j = z (j + 1)) : pull P z j = pull P z (j + 1) := by
  obtain ⟨h3, h2, h1, h0, hsum⟩ := hz
  rcases eq_or_ne j 0 with rfl | hj0
  · have h' : z 0 = z 1 := h
    rw [pull_eq_self fun _ ↦ by linarith]
    exact h
  · have := (succ_spec hj).1
    simp [pull, dilate, hj0, this, h]

/-! ### Decreasing orders of the same point -/

theorem comp_swap_of_eq {β : Type*} {z : Fin 4 → β} {a b : Fin 4} (h : z a = z b) :
    z ∘ Equiv.swap a b = z := by
  rw [Equiv.comp_swap_eq_update, h, Function.update_eq_self, ← h, Function.update_eq_self]

/-- A function of the orders that is not changed by transposing neighbours with equal coordinates
is the same at any two orders which list the coordinates decreasingly. -/
theorem eq_of_antitone {α : Type*} {y : Fin 4 → ℝ} {π π' : Equiv.Perm (Fin 4)}
    (hπ : Antitone (y ∘ π)) (hπ' : Antitone (y ∘ π')) (Q : Equiv.Perm (Fin 4) → α)
    (hQ : ∀ ρ : Equiv.Perm (Fin 4), Antitone (y ∘ ρ) → ∀ j : Fin 4, j ≠ 3 →
      y (ρ j) = y (ρ (j + 1)) → Q (ρ * Equiv.swap j (j + 1)) = Q ρ) : Q π = Q π' := by
  suffices H : ∀ n (σ : Equiv.Perm (Fin 4)),
      3 * (σ 0 : ℕ) + 2 * (σ 1 : ℕ) + (σ 2 : ℕ) ≤ n →
        Antitone (y ∘ (π' * σ : Equiv.Perm (Fin 4))) → Q (π' * σ) = Q π' by
    have := H _ (π'⁻¹ * π) le_rfl (by rwa [mul_inv_cancel_left])
    rwa [mul_inv_cancel_left] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hn hσ
    by_cases hd : ∃ j : Fin 4, j ≠ 3 ∧ σ (j + 1) < σ j
    · obtain ⟨j, hj, hlt⟩ := hd
      have hle := (succ_spec hj).2
      have he : y ((π' * σ) j) = y ((π' * σ) (j + 1)) :=
        le_antisymm (hπ' hlt.le) (hσ hle)
      rw [← hQ _ hσ j hj he, mul_assoc]
      refine ih _ (lt_of_lt_of_le ?_ hn) _ le_rfl ?_
      · have hlt' : (σ (j + 1) : ℕ) < σ j := hlt
        revert hlt'
        revert hj
        fin_cases j <;> intro hj hlt' <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hj hlt' ⊢ <;> omega
      · convert hσ using 1
        rw [← mul_assoc, Equiv.Perm.coe_mul, ← Function.comp_assoc]
        exact comp_swap_of_eq he
    · push Not at hd
      have : σ = 1 := by
        have h01 := hd 0 (by decide)
        have h12 := hd 1 (by decide)
        have h23 := hd 2 (by decide)
        have n01 : (σ 0 : ℕ) ≠ σ 1 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
        have n12 : (σ 1 : ℕ) ≠ σ 2 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
        have n23 : (σ 2 : ℕ) ≠ σ 3 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
        simp only [Fin.le_def] at h01 h12 h23
        have := (σ 3).2
        ext j
        fin_cases j <;> simp at * <;> omega
      rw [this, mul_one]

theorem exists_antitone (y : Fin 4 → ℝ) : ∃ π : Equiv.Perm (Fin 4), Antitone (y ∘ π) :=
  ⟨Tuple.sort (OrderDual.toDual ∘ y), fun _ _ h ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ y) h⟩

theorem exists_antitone_last {y : Fin 4 → ℝ} (hy : ∀ v, 0 ≤ y v) {i : Fin 4} (hi : y i = 0) :
    ∃ π : Equiv.Perm (Fin 4), Antitone (y ∘ π) ∧ π 3 = i := by
  obtain ⟨π, hπ⟩ := exists_antitone y
  have h : y (π 3) = y i := by
    refine le_antisymm ?_ (hi ▸ hy _)
    simpa using hπ (show π.symm i ≤ 3 from Fin.le_last _)
  refine ⟨Equiv.swap (π 3) i * π, ?_, by simp⟩
  rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc, comp_swap_of_eq h]

end Canon.BarycentricChamber
