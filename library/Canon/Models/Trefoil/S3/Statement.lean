/-
Knottedness of the trefoil in the 3-sphere, the common ground: complex coordinates, the family of
cubic polynomials with its space of roots, and the statements left to the neighbouring files.
-/
import Canon.Models.Trefoil.S3.Curve
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.LinearCombination

/-!
# Cubic polynomials over the complement of the trefoil

A point of the 3-sphere is a pair `(a, b)` of complex numbers with `|a|² + |b|² = 1`.  Put
`k = 1 / √2`.  The curve `TrefoilKnotTube.trefoil` is cut out of the sphere by `a³ = k b²`, and
this equation says precisely that `t³ - 3 a t + 2 √k b` has a multiple root.  Away from the
trefoil there are thus three distinct roots, which make up a covering space.  Loops permute the
roots, and some of these permutations fail to commute.  In the complement of a great circle, on
the other hand, any two loops commute.

## Main definitions

* `TrefoilComplement.LoopsCommute`: loops with a common base point commute up to homotopy.
* `TrefoilComplement.coordA`, `TrefoilComplement.coordB`: the complex coordinates of a point.
* `TrefoilComplement.cubic`, `TrefoilComplement.D`, `TrefoilComplement.E`,
  `TrefoilComplement.rootCover`: the cubic, the parameters for which its roots are distinct, the
  space of roots, and its projection to the parameters.
* `TrefoilComplement.owed_invariance` and five more propositions named `owed_…`: the statements
  established in `Small`, `Unknot`, `Covering` and `Loops`.  They are put together in
  `TrefoilComplement.goal_of_pieces`.
-/

noncomputable section

open Complex
open scoped Real

local notation "𝕊³" =>
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilComplement

/-! ### Complex coordinates on the sphere -/

/-- The complex number whose real and imaginary parts are the entries `0` and `1`. -/
def coordA (w : 𝕊³) : ℂ where
  re := w.1 0
  im := w.1 1

/-- The complex number whose real and imaginary parts are the entries `2` and `3`. -/
def coordB (w : 𝕊³) : ℂ where
  re := w.1 2
  im := w.1 3

/-- `coordA` depends continuously on the point. -/
theorem continuous_coordA :
    Continuous coordA := by
  have expand : coordA = fun w : 𝕊³ => ((w.1 0 : ℂ) + (w.1 1 : ℂ) * I) :=
    funext fun w => Complex.ext (by simp [coordA]) (by simp [coordA])
  rw [expand]
  fun_prop

/-- `coordB` depends continuously on the point. -/
theorem continuous_coordB :
    Continuous coordB := by
  have expand : coordB = fun w : 𝕊³ => ((w.1 2 : ℂ) + (w.1 3 : ℂ) * I) :=
    funext fun w => Complex.ext (by simp [coordB]) (by simp [coordB])
  rw [expand]
  fun_prop

/-- `coordA` recovers the first of the two numbers from which a point is assembled. -/
theorem coordA_mk (a b : ℂ)
    (hab : TrefoilKnotTube.pt a b ∈ 𝕊³) :
    coordA ⟨TrefoilKnotTube.pt a b, hab⟩ = a := by
  apply Complex.ext <;> simp [coordA, TrefoilKnotTube.pt]

/-- `coordB` recovers the second of the two numbers from which a point is assembled. -/
theorem coordB_mk (a b : ℂ)
    (hab : TrefoilKnotTube.pt a b ∈ 𝕊³) :
    coordB ⟨TrefoilKnotTube.pt a b, hab⟩ = b := by
  apply Complex.ext <;> simp [coordB, TrefoilKnotTube.pt]

/-- The equation of the unit sphere in complex coordinates. -/
theorem norm_coordA_sq_add (w : 𝕊³) :
    ‖coordA w‖ ^ 2 + ‖coordB w‖ ^ 2 = 1 := by
  have len : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have parts : w.1 = TrefoilKnotTube.pt (coordA w) (coordB w) := by
    ext j
    fin_cases j <;> simp [coordA, coordB, TrefoilKnotTube.pt]
  calc ‖coordA w‖ ^ 2 + ‖coordB w‖ ^ 2
      = ‖TrefoilKnotTube.pt (coordA w) (coordB w)‖ ^ 2 := by
        rw [TrefoilKnotTube.norm_pt_sq]
    _ = ‖w.1‖ ^ 2 := by rw [← parts]
    _ = 1 := by rw [len, one_pow]

/-- Every point of the trefoil solves `a³ = k b²`. -/
theorem coord_trefoil (ζ : Circle) :
    coordA (TrefoilKnotTube.trefoil ζ) ^ 3
      = TrefoilKnotTube.k
        * coordB (TrefoilKnotTube.trefoil ζ) ^ 2 := by
  rw [TrefoilKnotTube.trefoil, coordA_mk, coordB_mk]
  ring

/-! ### The constant `k` and its root -/

/-- The constant `k = 1 / √2` is greater than zero. -/
theorem k_pos : 0 < TrefoilKnotTube.k :=
  have root_two : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  inv_pos.2 root_two

/-- The number `√k`, which enters the constant term of the cubic. -/
def mu : ℝ :=
  √TrefoilKnotTube.k

/-- The number `√k` is greater than zero. -/
theorem mu_pos : 0 < mu := Real.sqrt_pos.2 k_pos

/-- Squaring `√k` gives `k`. -/
theorem mu_sq : mu ^ 2 = TrefoilKnotTube.k := Real.sq_sqrt k_pos.le

/-- Squaring `√k` gives `k`, read in the complex numbers. -/
theorem mu_sq_complex : (mu : ℂ) ^ 2 = (TrefoilKnotTube.k : ℂ) := by
  rw [← ofReal_pow, mu_sq]

/-! ### The cubic and its roots -/

/-- The polynomial `t³ - 3 a t + 2 √k b`, evaluated at `t`. -/
def cubic (p q x : ℂ) : ℂ :=
  x ^ 3 - 3 * p * x + 2 * mu * q

/-- The pairs `(a, b)` with `a³ ≠ k b²`, that is, those whose cubic has no multiple root. -/
def D : Set (ℂ × ℂ) := {w | w.1 ^ 3 ≠ TrefoilKnotTube.k * w.2 ^ 2}

/-- The set `D` is open in the plane of parameters. -/
theorem isOpen_D : IsOpen D := by
  have opened : IsOpen {w : ℂ × ℂ | w.1 ^ 3 ≠ (TrefoilKnotTube.k : ℂ) * w.2 ^ 2} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact opened

/-- The space of roots: a parameter in `D` together with a zero of the cubic belonging to it. -/
def E : Set (↥D × ℂ) := {r | cubic r.1.1.1 r.1.1.2 r.2 = 0}

/-- The projection of the space of roots to the parameters. -/
def rootCover (r : E) : D :=
  r.val.fst

/-- The projection of the space of roots is continuous. -/
theorem continuous_rootCover :
    Continuous rootCover := by
  have proj : Continuous fun r : ↥E => r.1.1 := by fun_prop
  exact proj

/-- If a root `t` is also a zero of the derivative `3 (t² - a)`, then the parameter lies on the
discriminant curve. -/
theorem eq_of_double_root {p q x : ℂ}
    (root : cubic p q x = 0) (crit : x ^ 2 = p) :
    p ^ 3 =
      TrefoilKnotTube.k * q ^ 2 := by
  subst crit
  unfold cubic at root
  -- factor `t⁶ - k b²` as a difference of squares
  linear_combination (-1 / 2 : ℂ) * (x ^ 3 + (mu : ℂ) * q) * root + q ^ 2 * mu_sq_complex

/-- The pair `(1, 0)` is off the discriminant curve. -/
theorem x0_mem : ((1, 0) : ℂ × ℂ) ∈ D := by
  intro bad
  have bad' : (1 : ℂ) ^ 3 = (TrefoilKnotTube.k : ℂ) * 0 ^ 2 := bad
  simp at bad'

/-- The pair `(0, i)` is off the discriminant curve. -/
theorem y0_mem :
    ((0, I) : ℂ × ℂ) ∈ D := by
  intro bad
  have bad' : (0 : ℂ) ^ 3 = (TrefoilKnotTube.k : ℂ) * I ^ 2 := bad
  have vanish : (TrefoilKnotTube.k : ℂ) = 0 := by
    linear_combination bad' + (TrefoilKnotTube.k : ℂ) * I_sq
  exact k_pos.ne' (ofReal_eq_zero.1 vanish)

/-- The parameter `(1, 0)` as a base point; its cubic is `t³ - 3 t`. -/
def x0 : ↥D := ⟨(1, 0), x0_mem⟩

/-- The parameter `(0, i)` as a base point; its cubic is `t³ + 2 √k i`. -/
def y0 : ↥D := ⟨(0, I), y0_mem⟩

/-- The polynomial `t³ - 3 t` vanishes exactly at `0`, `√3` and `-√3`. -/
theorem cubic_one_zero_eq_zero_iff (x : ℂ) :
    cubic 1 0 x = 0 ↔
      x = 0 ∨ x = (√3 : ℝ) ∨ x = -((√3 : ℝ) : ℂ) := by
  have real3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have cplx3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast real3
  have factored : cubic 1 0 x = x * ((x - ((√3 : ℝ) : ℂ)) * (x + ((√3 : ℝ) : ℂ))) := by
    unfold cubic
    linear_combination x * cplx3
  rw [factored, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Along the circle `(exp (θ i), 0)` this is a choice of root; a full turn replaces it by its
negative. -/
theorem cubic_coreA (s : ℝ) :
    cubic (exp (s * I)) 0
      ((√3 : ℝ) * exp (s * I / 2)) = 0 := by
  have real3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have cplx3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast real3
  have halved : exp (s * I) = exp (s * I / 2) ^ 2 := by
    rw [sq, ← exp_add, add_halves]
  rw [cubic, halved]
  linear_combination (((√3 : ℝ) : ℂ) * exp (s * I / 2) ^ 3) * cplx3

/-- Along the circle `(0, i exp (θ i))` this is a choice of root; a full turn multiplies it by a
cube root of unity. -/
theorem cubic_coreB (s : ℝ) {c : ℂ}
    (hc : c ^ 3 = -2 * mu * I) :
    cubic 0 (I * exp (s * I))
      (c * exp (s * I / 3)) = 0 := by
  have thirds : exp (s * I / 3) ^ 3 = exp (s * I) := by
    rw [← exp_nat_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [cubic]
  linear_combination exp (s * I / 3) ^ 3 * hc - 2 * (mu : ℂ) * I * thirds

/-- The path `(cos φ, i sin φ)`, for `φ` from `0` to `π / 2`, connects the base points inside
`D`. -/
theorem arc_mem_D (s : ℝ) (range : s ∈ Set.Icc (0 : ℝ) (π / 2)) :
    ((Real.cos s : ℂ), I * (Real.sin s : ℂ)) ∈ D := by
  intro bad
  have onCurve : ((Real.cos s : ℝ) : ℂ) ^ 3 =
      (TrefoilKnotTube.k : ℂ) * (I * ((Real.sin s : ℝ) : ℂ)) ^ 2 := bad
  have signed : ((Real.cos s : ℝ) : ℂ) ^ 3 =
      -((TrefoilKnotTube.k : ℂ) * ((Real.sin s : ℝ) : ℂ) ^ 2) := by
    linear_combination onCurve + (TrefoilKnotTube.k : ℂ) * ((Real.sin s : ℝ) : ℂ) ^ 2 * I_sq
  have real : Real.cos s ^ 3 = -(TrefoilKnotTube.k * Real.sin s ^ 2) := by
    exact_mod_cast signed
  have cos_nn : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, range.1], range.2⟩
  have sin_nn : 0 ≤ TrefoilKnotTube.k * Real.sin s ^ 2 :=
    mul_nonneg k_pos.le (sq_nonneg _)
  -- by the signs of the two sides the cosine vanishes, so the sine cannot
  have cube_zero : Real.cos s ^ 3 = 0 :=
    le_antisymm (by linarith) (pow_nonneg cos_nn 3)
  have cos_zero : Real.cos s = 0 := (pow_eq_zero_iff three_ne_zero).1 cube_zero
  have sin_one : Real.sin s ^ 2 = 1 := by
    have pyth := Real.sin_sq_add_cos_sq s
    rw [cos_zero] at pyth
    linarith
  rw [cos_zero, sin_one] at real
  linarith [k_pos]

/-! ### The statements to be proved and their combination -/

/-- In `X`, the two products of any pair of loops at a common point are homotopic with fixed
ends. -/
def LoopsCommute
    (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ (o : S) (f g : Path o o),
    Path.Homotopic (f.trans g) (g.trans f)

/-- If loops commute in the target of a homeomorphism, they commute in its source. -/
def owed_invariance : Prop :=
  ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T],
    (S ≃ₜ T) → LoopsCommute T → LoopsCommute S

/-- Removing the great circle from the sphere leaves an open solid torus. -/
def owed_unknot_homeomorph :
    Prop :=
  Nonempty
    (↥(Set.range TrefoilKnotTube.greatCircle)ᶜ
      ≃ₜ Circle × ℂ)

/-- Loops commute in the open solid torus. -/
def owed_loopsCommute_circle_prod : Prop := LoopsCommute (Circle × ℂ)

/-- The projection from the space of roots to `D` is a covering map. -/
def owed_isCoveringMap_rootCover : Prop := IsCoveringMap rootCover

/-- The points of the sphere with `a³ = k b²` are exactly those of the trefoil. -/
def owed_range_trefoil : Prop :=
  Set.range TrefoilKnotTube.trefoil =
    {w | coordA w ^ 3 = TrefoilKnotTube.k * coordB w ^ 2}

/-- Given the covering and the equation of the trefoil, loops in the complement of the trefoil do
not all commute. -/
def owed_not_loopsCommute_of_covering :
    Prop :=
  owed_isCoveringMap_rootCover →
    owed_range_trefoil →
      ¬LoopsCommute (↥(Set.range TrefoilKnotTube.trefoil)ᶜ)

/-- From the six statements it follows that no homeomorphism exists between the complements of
the trefoil and of the great circle. -/
theorem goal_of_pieces
    (transfer : owed_invariance) (solid : owed_unknot_homeomorph)
    (torus : owed_loopsCommute_circle_prod) (cover : owed_isCoveringMap_rootCover)
    (curve : owed_range_trefoil) (twist : owed_not_loopsCommute_of_covering) :
    IsEmpty
      (↥(Set.range TrefoilKnotTube.trefoil)ᶜ
        ≃ₜ ↥(Set.range TrefoilKnotTube.greatCircle)ᶜ) := by
  obtain ⟨toTorus⟩ := solid
  exact ⟨fun e => twist cover curve (transfer (e.trans toTorus) torus)⟩

end TrefoilComplement
