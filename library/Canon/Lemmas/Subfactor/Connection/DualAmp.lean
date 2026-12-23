/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Ops

/-!
# The transfer matrix of the conjugate connection

The cells of the conjugate connection `α.dual` are the cells of `α` read from the right, and the
renormalisation axiom `Subfactor.Connection.flip` expresses a cell read from the right as the
conjugate of the cell read from the left, up to a square root of weights.  Along a row of cells
these square roots telescope: the amplitude of the transfer matrix of `α.dual` is the conjugate
of the amplitude of the transfer matrix of `α`, up to the square root of the weights of the two
vertical edges at the ends of the row (`Subfactor.Connection.amp_dual`).
-/

open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph}

/-- The weight factors of the renormalisation of two adjacent cells multiply to the weight factor
of the row. -/
private theorem sqrt_weights_mul (α : Connection K L) (e f ê : α.E) :
    Real.sqrt (K.μ (α.s e) * L.μ (α.t f) / (K.μ (α.s f) * L.μ (α.t e))) *
        Real.sqrt (K.μ (α.s f) * L.μ (α.t ê) / (K.μ (α.s ê) * L.μ (α.t f))) =
      Real.sqrt (K.μ (α.s e) * L.μ (α.t ê) / (K.μ (α.s ê) * L.μ (α.t e))) := by
  have h1 := K.μ_pos (α.s e)
  have h2 := K.μ_pos (α.s f)
  have h3 := K.μ_pos (α.s ê)
  have h4 := L.μ_pos (α.t e)
  have h5 := L.μ_pos (α.t f)
  have h6 := L.μ_pos (α.t ê)
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- **The transfer matrix of the conjugate connection.**  The amplitude of the conjugate
connection is the conjugate of the amplitude of the connection, with the horizontal paths
exchanged, times the square root of the weights of the two vertical edges. -/
theorem amp_dual (α : Connection K L) : ∀ {n : ℕ} (η : L.Path n) (ξ : K.Path n) (e ê : α.E),
    α.dual.amp η ξ e ê =
      (Real.sqrt (K.μ (α.s e) * L.μ (α.t ê) / (K.μ (α.s ê) * L.μ (α.t e))) : ℂ) *
        conj (α.amp ξ η e ê)
  | 0, η, ξ, e, ê => by
    rw [amp_zero, amp_zero]
    by_cases h : e = ê ∧ α.s e = ξ.last ∧ α.t e = η.last
    · rw [if_pos h, if_pos ⟨h.1, h.2.2, h.2.1⟩]
      obtain ⟨rfl, -, -⟩ := h
      have h1 := K.μ_pos (α.s e)
      have h4 := L.μ_pos (α.t e)
      rw [div_self (by positivity), Real.sqrt_one]
      simp
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.2, h'.2.1⟩]
      simp
  | n + 1, η, ξ, e, ê => by
    rw [amp_succ, amp_succ]
    by_cases h : α.s ê = ξ.last ∧ α.t ê = η.last
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [amp_dual α η.init ξ.init e f, map_mul]
      change _ * α.W ê f = _
      rw [α.flip f ê, ← sqrt_weights_mul α e f ê]
      push_cast
      ring
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]
      simp

end Connection

end Subfactor
