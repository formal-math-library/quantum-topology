/-
Elementary lemmas on the structure `TangleB`: extensionality, injectivity of closed components up
to the period, derivatives of maps that agree on the parameter interval.
-/
import Canon.Tangle.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Floor.Ring

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- Two tangles with the same box and the same component maps are equal. -/
theorem ext_of {T T' : TangleB a c} (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i t, T.arc i t = T'.arc i t) (hcirc : ∀ j t, T.circle j t = T'.circle j t) :
    T = T' := by
  obtain ⟨w, h, _, _, arc, circle, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T
  obtain ⟨w', h', _, _, arc', circle', _, _, _, _, _, _, _, _, _, _, _, _⟩ := T'
  simp only at hw hh
  subst hw hh
  have h1 : arc = arc' := funext fun i => funext fun t => harc i t
  have h2 : circle = circle' := funext fun j => funext fun t => hcirc j t
  subst h1 h2
  rfl

/-- A closed component takes the same value at two parameters only if these differ by an
integer, and distinct closed components are disjoint. -/
theorem circle_eq_imp (T : TangleB a c) {j j' : Fin c} {x y : ℝ}
    (h : T.circle j x = T.circle j' y) : j = j' ∧ ∃ n : ℤ, x - y = n := by
  have key : ∀ (k : Fin c) (x : ℝ), T.circle k (Int.fract x) = T.circle k x := by
    intro k x
    have h1 := (T.circle_periodic k).sub_int_mul_eq (x := x) ⌊x⌋
    rw [mul_one] at h1
    exact h1
  have hx := key j x
  have hy := key j' y
  have h' : T.circle j (Int.fract x) = T.circle j' (Int.fract y) := by rw [hx, hy, h]
  obtain ⟨hj, hf⟩ := T.circle_injective j j' (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ h'
  refine ⟨hj, ⌊x⌋ - ⌊y⌋, ?_⟩
  have h1 := Int.fract_add_floor x
  have h2 := Int.fract_add_floor y
  push_cast
  linarith

/-- Two maps that are differentiable at a point of `[0, 1]` and agree on `[0, 1]` have the same
derivative there. -/
theorem deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (h : EqOn f g (Icc (0 : ℝ) 1)) : deriv f t = deriv g t := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  rw [← hf.derivWithin hu, ← hg.derivWithin hu]
  exact derivWithin_congr h (h ht)

end TangleB
