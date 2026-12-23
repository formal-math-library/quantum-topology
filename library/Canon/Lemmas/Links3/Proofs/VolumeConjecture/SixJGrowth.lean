/-
The growth rate of the quantum 6j-symbols in terms of signed angles.
-/
import Canon.Lemmas.VolumeConjecture.SixjPhase
import Canon.Published3.VolumeConjecture.SixJGrowth

/-!
# The growth rate of the quantum 6j-symbols in terms of signed angles

The proofs write the six angles of a quantum `6j`-symbol as `π + α`, with the signed angles `α`, and
the summation variable as `2π - y`.  The function `VolumeConjecture.sixjTotal` of `α` is then the
official growth rate `Published3.sixJGrowth` of `π + α`.

## Main results

* `Published3.Links.SixJGrowth.sixJGrowth_pi_add`.
-/

open Real (quantumSixjVolumeTerm)
open Hyperbolic VolumeConjecture
open scoped Real

namespace Published3.Links.SixJGrowth

variable (α : Fin 6 → ℝ)

/-- The half sums over the triangles. -/
theorem triangleHalfSum_pi_add (j : Fin 4) :
    triangleHalfSum (fun i => π + α i) j = 3 / 2 * π + triadHalfSum α j := by
  fin_cases j <;> simp [triangleHalfSum, triadHalfSum] <;> ring

/-- The half sums over the quadrilaterals. -/
theorem quadrilateralHalfSum_pi_add (i : Fin 3) :
    quadrilateralHalfSum (fun i => π + α i) i = 2 * π + quadHalfSum α i := by
  fin_cases i <;> simp [quadrilateralHalfSum, quadHalfSum] <;> ring

/-- The growth rate of a summand. -/
theorem sixJPhase_two_pi_sub (y : ℝ) :
    sixJPhase (fun i => π + α i) (2 * π - y) = sixjPhase α y := by
  have h : lobachevsky (2 * π - y) = -lobachevsky y := by
    rw [show 2 * π - y = -y + π + π by ring, lobachevsky_add_pi, lobachevsky_add_pi,
      lobachevsky_neg]
  have h₁ : ∀ j, 2 * π - y - (3 / 2 * π + triadHalfSum α j) = π / 2 - y - triadHalfSum α j :=
    fun j => by ring
  have h₂ : ∀ i, 2 * π + quadHalfSum α i - (2 * π - y) = y + quadHalfSum α i := fun i => by ring
  simp only [sixJPhase, sixjPhase, triangleHalfSum_pi_add, quadrilateralHalfSum_pi_add, h, h₁, h₂,
    sub_neg_eq_add]

/-- The term of a triangle. -/
theorem trianglePhase_pi_add (x y z : ℝ) : trianglePhase (π + x) (π + y) (π + z) =
    quantumSixjVolumeTerm (π / 2 + x / 2) (π / 2 + y / 2) (π / 2 + z / 2) := by
  have e : ∀ u, Real.lobachevsky u = lobachevsky u := fun u => rfl
  simp only [trianglePhase, quantumSixjVolumeTerm, e]
  ring_nf

/-- **The growth rate at the signed angles `α` is the official one at the angles `π + α`.** -/
theorem sixJGrowth_pi_add : sixJGrowth (fun i => π + α i) = sixjTotal α := by
  have hset : sixJPhase (fun i => π + α i) '' {Z | (∀ i, triangleHalfSum (fun i => π + α i) i ≤ Z) ∧
      (∀ j, Z ≤ quadrilateralHalfSum (fun i => π + α i) j) ∧ Z ≤ 2 * π} =
      sixjPhase α '' Set.Icc (phaseLower α) (phaseUpper α) := by
    ext x
    constructor
    · rintro ⟨Z, ⟨h₁, h₂, h₃⟩, rfl⟩
      refine ⟨2 * π - Z, mem_phaseIcc.2 ⟨⟨by linarith, fun i => ?_⟩, fun j => ?_⟩, ?_⟩
      · linarith [h₂ i, quadrilateralHalfSum_pi_add α i]
      · linarith [h₁ j, triangleHalfSum_pi_add α j]
      · rw [← sixJPhase_two_pi_sub, sub_sub_cancel]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_phaseIcc.1 hy
      refine ⟨2 * π - y, ⟨fun j => ?_, fun i => ?_, by linarith⟩, sixJPhase_two_pi_sub α y⟩
      · linarith [h₃ j, triangleHalfSum_pi_add α j]
      · linarith [h₂ i, quadrilateralHalfSum_pi_add α i]
  rw [sixJGrowth, hset, sixjTotal, sixjMax, sixjVolumeSum]
  simp only [trianglePhase_pi_add, quantumSixjVolumeTerm]
  ring_nf

end Published3.Links.SixJGrowth
