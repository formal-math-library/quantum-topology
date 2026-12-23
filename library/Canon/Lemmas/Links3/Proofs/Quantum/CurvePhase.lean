/-
The phase of a closed curve and the Bargmann invariant.
-/
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Phase
import Canon.Published3.Quantum.BargmannInvariant

/-!
# The phase of a closed curve

A proof on surgery takes the trace of a composite of projections to the spinors of a sequence of
vectors `v₀, …, v_m`.  Its projections are those of a spin one half times `2 |v_j|`, so the trace is
the Bargmann invariant of the directions of `v_m, …, v₀`, times a positive factor if no vector is
zero.

## Main results

* `Published3.Links.CurvePhase.phase_eq`
-/

open Matrix PoleDegree FurtherProofs.SurgeryFrame

noncomputable section

namespace Published3.Links.CurvePhase

/-- The direction of a vector `(z, x + i y)` of the proof, as the unit vector in the direction of
`(x, y, z)`. -/
def direction (v : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (len v)⁻¹ • !₂[v.2.re, v.2.im, v.1]

/-- A projection of the proof is `2 |v|` times the projector to the spinors of the direction. -/
theorem project_eq (v : ℝ × ℂ) (s : ℂ × ℂ) : ![(project v s).1, (project v s).2] =
    (2 * len v : ℂ) • (spinProjector (direction v) *ᵥ ![s.1, s.2]) := by
  rcases eq_or_ne (len v) 0 with h | h
  · have h0 := (Real.sqrt_eq_zero (by positivity)).1 h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖]
    have h2 : v.2 = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖])
    simp [project, h, h1, h2]
  · have hc : (len v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
    have h' : (starRingEnd ℂ) v.2 = v.2.re - v.2.im * Complex.I := by
      apply Complex.ext <;> simp
    ext i
    fin_cases i <;>
      simp [project, spinProjector, direction, SU2Rep.pauliMatrix, Fin.sum_univ_three, h',
        field]
    all_goals ring

/-- **The phase of a closed curve** is the Bargmann invariant of the directions, in the opposite
order, times `2 |v_j|` for each vector. -/
theorem phase_eq (v : ℕ → ℝ × ℂ) (m : ℕ) :
    phase v m = (∏ j ∈ Finset.range (m + 1), (2 * len (v j) : ℂ)) *
      bargmannInvariant ((List.range (m + 1)).map fun j => direction (v j)).reverse := by
  have h (n : ℕ) (s : ℂ × ℂ) : ![(transport v n s).1, (transport v n s).2] =
      (∏ j ∈ Finset.range n, (2 * len (v j) : ℂ)) •
        ((((List.range n).map fun j => direction (v j)).reverse.map spinProjector).prod *ᵥ
          ![s.1, s.2]) := by
    induction n with
    | zero => simp [transport]
    | succ n ih =>
      have hn : (((List.range (n + 1)).map fun j => direction (v j)).reverse.map
          spinProjector).prod = spinProjector (direction (v n)) *
            (((List.range n).map fun j => direction (v j)).reverse.map spinProjector).prod := by
        simp [List.range_succ]
      rw [transport, project_eq, ih, mulVec_smul, mulVec_mulVec, smul_smul, hn,
        Finset.prod_range_succ, mul_comm]
  have h1 := congrFun (h (m + 1) (1, 0)) 0
  have h2 := congrFun (h (m + 1) (0, 1)) 1
  rw [phase, bargmannInvariant, Matrix.trace_fin_two, mul_add]
  simpa using congrArg₂ (· + ·) h1 h2

end Published3.Links.CurvePhase
