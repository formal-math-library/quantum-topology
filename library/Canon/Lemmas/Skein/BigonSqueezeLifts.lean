/-
The two halves of the bigon and the flat parallel arcs: lemmas for the lifts of a squeezed
tangle.
-/
import Canon.Lemmas.Skein.BigonBasis

/-!
# The halves of the bigon and the flat parallel arcs

A collared stated tangle of the bigon is squeezed into one half of the strip; the other half
then carries flat parallel arcs.  This file has what the two squeezings share: the bands and the
ends of the flat parallel arcs, the points of the two halves that lie on the boundary of the
strip, and the points of the two halves that are glued to each other.

## Main results

* `Skein.Bigon.mem_arcs_tangle_one_bands`, `Skein.Bigon.mem_arcs_tangle_one_ends`: the points
  and the stated ends of the flat parallel arcs.
* `Skein.Bigon.half_zero_mem_boundary_iff`, `Skein.Bigon.half_one_mem_boundary_iff`: the points
  of a half on the boundary of the strip.
* `Skein.Bigon.half_zero_eq_half_one_iff`: the points of the two halves that are glued.
* `Skein.Bigon.arcs_tangle_one_right_injective`: flat parallel arcs determine the states of
  their right ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Bigon

/-! ### The flat parallel arcs -/

/-- The points of the flat parallel arcs: those over a point `(x, k)`, `k < N`, at a height
within `1 / 4` of `k`. -/
theorem mem_arcs_tangle_one_bands {N : ℕ} (η μ : Fin N → ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle 1 η μ).1.1 ↔ ∃ k : ℕ, k < N ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4 := by
  rw [mem_arcs_bands]
  constructor
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j, j.2, hj, ?_⟩
    simpa using hj'
  · rintro ⟨k, hk, hq, hq'⟩
    refine ⟨⟨k, hk⟩, hq, ?_⟩
    simpa using hq'

/-- The ends with the state `l` of the flat parallel arcs with the states `η` on the left and
`μ` on the right. -/
theorem mem_arcs_tangle_one_ends {N : ℕ} (η μ : Fin N → ℤˣ) (l : ℤˣ)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle 1 η μ).1.2 l ↔
      ∃ j : Fin N, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧
        ((η j = l ∧ (q.1.1 : ℝ) = 0) ∨ (μ j = l ∧ (q.1.1 : ℝ) = 1)) := by
  rw [mem_arcs_ends]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  simp only [Units.val_one, Int.cast_one, one_mul]
  tauto

/-- The flat parallel arcs determine the states of their right ends. -/
theorem arcs_tangle_one_right_injective {N : ℕ} (η : Fin N → ℤˣ) :
    Function.Injective fun ν : Fin N → ℤˣ => arcs.tangle 1 η ν := by
  intro ν ν' h
  funext j
  have hx : (((rightPoint j j).1.1 : Icc (0 : ℝ) 1) : ℝ) = 1 := rightPoint_fst_coe _ _
  have h1 : rightPoint j j ∈ (arcs.tangle 1 η ν).1.2 (ν j) :=
    (mem_arcs_tangle_one_ends η ν _ _).2 ⟨j, rfl, by simp [rightPoint], Or.inr ⟨rfl, hx⟩⟩
  have h2 : rightPoint j j ∈ (arcs.tangle 1 η ν').1.2 (ν j) := by
    have e : arcs.tangle 1 η ν = arcs.tangle 1 η ν' := h
    rw [← e]
    exact h1
  obtain ⟨k, hk, -, ⟨-, h0⟩ | ⟨hkl, -⟩⟩ := (mem_arcs_tangle_one_ends η ν' _ _).1 h2
  · rw [hx] at h0
    norm_num at h0
  · obtain rfl : j = k := Fin.ext (Nat.cast_injective (R := ℝ) hk)
    exact hkl.symm

/-! ### The two halves of the strip -/

/-- A point of the strip goes to the boundary under the left half exactly when it lies on the
left boundary line. -/
theorem half_zero_mem_boundary_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    IsCoproduct.half 0 z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      (z.1 : ℝ) = 0 := by
  have h1 := z.1.2.2
  rw [mem_boundary_strip_iff, half_zero_fst]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    left
    linarith

/-- A point of the strip goes to the boundary under the right half exactly when it lies on the
right boundary line. -/
theorem half_one_mem_boundary_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    IsCoproduct.half 1 z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      (z.1 : ℝ) = 1 := by
  have h0 := z.1.2.1
  rw [mem_boundary_strip_iff, half_one_fst]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    right
    linarith

/-- The left half fixes the points of the left boundary line. -/
theorem half_zero_eq_self {z : Icc (0 : ℝ) 1 × ℝ} (h : (z.1 : ℝ) = 0) :
    IsCoproduct.half 0 z = z :=
  Prod.ext (Subtype.ext (by rw [half_zero_fst, h]; norm_num)) rfl

/-- The right half fixes the points of the right boundary line. -/
theorem half_one_eq_self {z : Icc (0 : ℝ) 1 × ℝ} (h : (z.1 : ℝ) = 1) :
    IsCoproduct.half 1 z = z :=
  Prod.ext (Subtype.ext (by rw [half_one_fst, h]; norm_num)) rfl

/-- Two points of the two halves are glued exactly when the first lies on the right boundary
line, the second on the left one, at the same level. -/
theorem half_zero_eq_half_one_iff (z w : Icc (0 : ℝ) 1 × ℝ) :
    IsCoproduct.half 0 z = IsCoproduct.half 1 w ↔
      (z.1 : ℝ) = 1 ∧ (w.1 : ℝ) = 0 ∧ z.2 = w.2 := by
  have h1 := z.1.2.2
  have h0 := w.1.2.1
  constructor
  · intro h
    have e1 : ((IsCoproduct.half 0 z).1 : ℝ) = ((IsCoproduct.half 1 w).1 : ℝ) := by rw [h]
    have e2 : (IsCoproduct.half 0 z).2 = (IsCoproduct.half 1 w).2 := by rw [h]
    rw [half_zero_fst, half_one_fst] at e1
    exact ⟨by linarith, by linarith, e2⟩
  · rintro ⟨hz, hw, hzw⟩
    exact Prod.ext (Subtype.ext (by rw [half_zero_fst, half_one_fst, hz, hw]; norm_num)) hzw

end Skein.Bigon
