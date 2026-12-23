import Canon.Models.Trefoil.R3.Raw
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The smooth trefoil, parametrised by the circle

We show that distinct points of the circle have distinct images under the trefoil
parametrisation. We also introduce a predicate for those self-maps of the circle, of prescribed
degree, which lift to a smooth function on the line whose derivative never changes sign.
-/

noncomputable section

open Function Set Real
open scoped ContDiff

local notation "ℝ³" =>
  EuclideanSpace ℝ (Fin 3)

namespace TrefoilR3

/-- The circle map `g` lifts to a smooth function of the line whose derivative is nowhere zero
and has the sign of `ε`, and which advances by `ε` full turns in each period. -/
def IsRawDiffeoOfDegree
    (ε : ℤˣ) (g : Circle → Circle) : Prop :=
  ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ t, 0 < ((ε : ℤ) : ℝ) * deriv F t) ∧
    (∀ t, F (t + 2 * π) = F t + (ε : ℤ) * (2 * π)) ∧
    ∀ t, g (Circle.exp t) = Circle.exp (F t)

/-- The trefoil parametrisation is injective. The distance of an image point from the vertical
axis is `2 + Re z³`, and its height gives `Im z³`; so the point fixes `z³`, after which its
horizontal part fixes `z²`, and the quotient of the two is `z`. -/
theorem trefoilR3_injective :
    Injective trefoilR3 := by
  intro x y hxy
  have unit (u : Circle) : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 :=
    (Complex.normSq_apply _).symm.trans (Circle.normSq_coe u)
  -- The distance from the axis is never zero.
  have radius (u : Circle) : 0 < 2 + (u : ℂ).re := by
    have low := neg_le_of_abs_le
      ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
    linarith
  -- A positive multiple of a unit vector determines the factor.
  have radii {A B p q r s : ℝ} (hA : 0 < A) (hB : 0 < B) (hpq : p * p + q * q = 1)
      (hrs : r * r + s * s = 1) (e₁ : A * p = B * r) (e₂ : A * q = B * s) : A = B := by
    refine (sq_eq_sq₀ hA.le hB.le).mp ?_
    calc
      A ^ 2 = (A * p) ^ 2 + (A * q) ^ 2 := by linear_combination -A ^ 2 * hpq
      _ = (B * r) ^ 2 + (B * s) ^ 2 := by rw [e₁, e₂]
      _ = B ^ 2 := by linear_combination B ^ 2 * hrs
  have coord (i : Fin 3) : trefoilR3 x i = trefoilR3 y i := by rw [hxy]
  have first : (2 + ((x ^ 3 : Circle) : ℂ).re) * ((x ^ 2 : Circle) : ℂ).re =
      (2 + ((y ^ 3 : Circle) : ℂ).re) * ((y ^ 2 : Circle) : ℂ).re := by
    have c := coord 0
    simp [-Circle.coe_pow, trefoilR3] at c
    exact c
  have second : (2 + ((x ^ 3 : Circle) : ℂ).re) * ((x ^ 2 : Circle) : ℂ).im =
      (2 + ((y ^ 3 : Circle) : ℂ).re) * ((y ^ 2 : Circle) : ℂ).im := by
    have c := coord 1
    simp [-Circle.coe_pow, trefoilR3] at c
    exact c
  have third : ((x ^ 3 : Circle) : ℂ).im = ((y ^ 3 : Circle) : ℂ).im := by
    simpa [trefoilR3] using coord 2
  have cube_eq : x ^ 3 = y ^ 3 :=
    Circle.ext (Complex.ext
      (add_left_cancel (radii (radius (x ^ 3)) (radius (y ^ 3))
        (unit (x ^ 2)) (unit (y ^ 2)) first second))
      third)
  rw [← cube_eq] at first second
  have square_eq : x ^ 2 = y ^ 2 :=
    Circle.ext (Complex.ext (mul_left_cancel₀ (radius (x ^ 3)).ne' first)
      (mul_left_cancel₀ (radius (x ^ 3)).ne' second))
  have peel (u : Circle) : u ^ 2 * u = u ^ 3 := (pow_succ u 2).symm
  refine mul_left_cancel (?_ : x ^ 2 * x = x ^ 2 * y)
  rw [peel, cube_eq, ← peel, square_eq]

end TrefoilR3
