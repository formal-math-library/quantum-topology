import Canon.Lemmas.Port.Knot.LinkIsotopy
import Canon.Lemmas.Port.Knot.IsotopyExtension
import Canon.Lemmas.Port.Knot.Move
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Moves and bump functions for the cap normal form

The isotopies and real functions with which a knot is brought to the form in which it has a
standard planar cap.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Function

namespace Port

namespace CapMoves

/-- Translation by a multiple of a fixed vector. -/
def translate (c : EuclideanSpace ℝ (Fin 3)) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun u p => p + u • c)
    (contDiff_snd.add (contDiff_fst.smul contDiff_const))
    (fun x => by simp)
    (fun s t x => by simp [add_smul]; abel)

lemma translate_apply (c p : EuclideanSpace ℝ (Fin 3)) : (translate c).toFun 1 p = p + c := by
  simp [translate, AmbientIsotopy.ofFlow]

/-- Rotation about the first axis, by the angle `φ` at time one. -/
def rotate (φ : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun u p => !₂[p 0, cos (φ * u) * p 1 - sin (φ * u) * p 2,
      sin (φ * u) * p 1 + cos (φ * u) * p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [mul_add, cos_add, sin_add] <;> ring)

lemma rotate_apply (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (rotate φ).toFun 1 p =
      !₂[p 0, cos φ * p 1 - sin φ * p 2, sin φ * p 1 + cos φ * p 2] := by
  simp [rotate, AmbientIsotopy.ofFlow]

/-- The bend `(x, y, z) ↦ (x - u (y² + z²), y, z)`. -/
def bend : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (fun u p => !₂[p 0 - u * (p 1 ^ 2 + p 2 ^ 2), p 1, p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp; ring)

/-- Stretching the two horizontal axes by positive factors. -/
def stretch (a b : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun u p => !₂[exp (u * log a) * p 0, exp (u * log b) * p 1, p 2])
    (contDiff_euclidean.2 fun j => by fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by ext j; fin_cases j <;> simp [add_mul, exp_add] <;> ring)

/-- The half turn about the vertical axis, as the end of a rotation. -/
def halfTurn : AmbientIsotopy :=
  AmbientIsotopy.ofFlow
    (fun t p => !₂[cos (π * t) * p 0 - sin (π * t) * p 1,
      sin (π * t) * p 0 + cos (π * t) * p 1, p 2])
    (contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp [uncurry] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp)
    (fun s t x => by
      ext j; fin_cases j <;> simp [mul_add, cos_add, sin_add] <;> ring)

/-- An even function that is `1` on `[-1/2, 1/2]` and vanishes outside `(-1, 1)`. -/
def bump (s : ℝ) : ℝ := 1 - smoothTransition ((s ^ 2 - 1 / 4) / (3 / 4))

lemma bump_eq_zero {s : ℝ} (h : 1 ≤ |s|) : bump s = 0 := by
  have : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
  rw [bump, smoothTransition.one_of_one_le (by rw [le_div_iff₀] <;> linarith), sub_self]

/-- The weight with which the parabola replaces the cosine in the cap. -/
def capBlend (s : ℝ) : ℝ := smoothTransition ((s ^ 2 - 4 / 25) / (9 / 100))

/-- An even function that is `cos (2π s)` for `|s| ≤ 2/5`, is at most `cos (4π/5)` further out,
falls strictly away from zero and is at least `-2` on `[-1, 1]`. -/
def capTarget (s : ℝ) : ℝ :=
  (1 - capBlend s) * cos (2 * π * s) - capBlend s * (1 + s ^ 2)

/-- A smooth staircase: it is `n` on `[n - 2/5, n + 2/5]` and rises from `n` to `n + 1` on the
rest. -/
def stair (t : ℝ) : ℝ := ⌊t⌋ + smoothTransition ((Int.fract t - 2 / 5) * 5)

end CapMoves

end Port

end
