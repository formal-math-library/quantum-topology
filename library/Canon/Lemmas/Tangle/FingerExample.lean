/-
A strand pushed across another strand: a family of tangles used as an example.
-/
import Canon.Lemmas.Tangle.GraphTangle
import Canon.Lemmas.Tangle.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A finger pushed across a strand

The smooth family `TangleB.fingerStrands` of tangles with two strands and fixed end points: a
vertical strand, and in front of it a strand that is straight at the time `0` and is pushed to the
right across the vertical strand at the time `1`.  Its first member has a diagram without
crossings and its last member a diagram with two crossings, so the family is an isotopy of
tangles that is not an isotopy of plane diagrams.
-/

open Set
open scoped ContDiff

namespace TangleB

/-! ### A finger pushed across a strand -/

/-- The `x`-coordinates of two strands: the first is bent to the right by the amount
`16 / 3 * u * (t * (1 - t))` at the height `t`, the second is the vertical line `x = 2`. -/
noncomputable def fingerX (u : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then 1 + 16 / 3 * u * (t * (1 - t)) else 2

/-- The `y`-coordinates of two strands: the first passes in front of the plane `y = 0`, which
contains the second. -/
def fingerY (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then -(t * (1 - t)) else 0

/-- Two strands in the box of width `3` and height `1`: a vertical strand over the point `x = 2`
in the plane `y = 0`, and in front of it a strand from `(1, 0, 0)` to `(1, 0, 1)` bent to the
right by an amount that grows smoothly from `0` at `s ≤ 0` to its full size at `s ≥ 1`, when it
reaches across the vertical strand. -/
noncomputable def fingerStrands (s : ℝ) : TangleB 2 0 :=
  ofGraphs 3 (by norm_num) (fingerX (Real.smoothTransition s)) fingerY
    (fun i => by unfold fingerX; split_ifs <;> fun_prop)
    (fun i => by unfold fingerY; split_ifs <;> fun_prop)
    (fun i j t _ hx hy => by
      have key : ∀ i j : Fin 2, i = 0 → j ≠ 0 →
          fingerX (Real.smoothTransition s) i t = fingerX (Real.smoothTransition s) j t →
          fingerY i t = fingerY j t → False := by
        intro i j hi hj hx hy
        simp only [fingerX, fingerY, hi, hj, if_true, if_false] at hx hy
        have h0 : t * (1 - t) = 0 := by linarith
        rw [h0] at hx
        norm_num at hx
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [hi, hj]
      · exact (key i j hi hj hx hy).elim
      · exact (key j i hj hi hx.symm hy.symm).elim
      · omega)
    (fun i t ht => by
      have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
      have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have h2 := Real.smoothTransition.nonneg s
      have h3 := Real.smoothTransition.le_one s
      have h4 : 0 ≤ Real.smoothTransition s * (t * (1 - t)) := mul_nonneg h2 h0
      have h5 : Real.smoothTransition s * (t * (1 - t)) ≤ 1 * (1 / 4) :=
        mul_le_mul h3 h1 h0 zero_le_one
      unfold fingerX fingerY
      split_ifs
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
    (fun i => by unfold fingerY; split_ifs <;> simp)

/-- The strands of the finger family are graphs over the height. -/
theorem fingerStrands_isGraphOf (s : ℝ) :
    (fingerStrands s).IsGraphOf (fingerX (Real.smoothTransition s)) fingerY :=
  isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-- The first strand of the finger family. -/
theorem fingerStrands_arc_zero (s t : ℝ) : (fingerStrands s).arc 0 t =
    (1 + 16 / 3 * Real.smoothTransition s * (t * (1 - t)), -(t * (1 - t)), t) := by
  show ((fingerX (Real.smoothTransition s) 0 t, fingerY 0 t, t) : ℝ × ℝ × ℝ) = _
  simp [fingerX, fingerY]

/-- The second strand of the finger family. -/
theorem fingerStrands_arc_one (s t : ℝ) : (fingerStrands s).arc 1 t = (2, 0, t) := by
  show ((fingerX (Real.smoothTransition s) 1 t, fingerY 1 t, t) : ℝ × ℝ × ℝ) = _
  simp [fingerX, fingerY]

/-- The finger family is a smooth family. -/
theorem isSmoothFamily_fingerStrands : IsSmoothFamily fingerStrands := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun i => ?_, fun j => j.elim0⟩
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst
  by_cases hi : i = 0
  · subst hi
    have e : (fun p : ℝ × ℝ => (fingerStrands p.1).arc 0 p.2) = fun p : ℝ × ℝ =>
        ((1 + 16 / 3 * Real.smoothTransition p.1 * (p.2 * (1 - p.2)), -(p.2 * (1 - p.2)), p.2) :
          ℝ × ℝ × ℝ) := funext fun p => fingerStrands_arc_zero p.1 p.2
    rw [e]
    fun_prop
  · obtain rfl : i = 1 := by omega
    have e : (fun p : ℝ × ℝ => (fingerStrands p.1).arc 1 p.2) = fun p : ℝ × ℝ =>
        (((2 : ℝ), (0 : ℝ), p.2) : ℝ × ℝ × ℝ) := funext fun p => fingerStrands_arc_one p.1 p.2
    rw [e]
    fun_prop

/-- The end points of the strands of the finger family do not move. -/
theorem hasFixedEnds_fingerStrands : HasFixedEnds fingerStrands := by
  intro s i
  by_cases hi : i = 0
  · subst hi
    simp [fingerStrands_arc_zero]
  · obtain rfl : i = 1 := by omega
    simp [fingerStrands_arc_one]

end TangleB
