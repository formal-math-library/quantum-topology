/-
Walker's correction terms of the lens spaces `L(p, p - 1)` of odd order.
-/
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.LensSpace.SolidTorus

/-!
# The correction terms of a lens space of odd order

Let `p = 2 m + 1`.  The lens space `L(p, p - 1)` is the union of two solid tori.  The two generators
`c 0`, `c 1` of the punctured torus between them are homotopic to the powers `-(m + 1)` and `m` of
the core in the first one, and to the powers `m` and `-(m + 1)` of the core in the second one.  The
characters of `H₁ = ℤ/p` are the powers `ξ ^ l` of one of them with `-m ≤ l ≤ m`.  For `l = 0` the
correction term is `0`, and for `l = ± j`, where `1 ≤ j ≤ m`, it is `(1 - 4 j + 8 j² / p) / 2`: the
relative first Chern number is `1 - 4 j`, and the arcs have the intersection number `j² / p`.  The
sum of all these numbers is `-(p - 1) (p - 2) / 6`.

In the coordinates of `Torus.hermitianForm_frame` the Lagrangian line of a solid torus is spanned by
a vector of two quotients of sines.  The sum and the difference of these components are the
functions `sin (p x) / sin x` and `cos (p x) / cos x` of half the angle.  They show how often the
line turns.

## Main results

* `OddLensSpace.isChernNumber`: the relative first Chern number of the `j`-th character.
* `OddLensSpace.meetCleanly`: the two sets of representations meet cleanly at all characters.
* `OddLensSpace.exists_isCorrectionTerm`: the correction terms of all characters, and their sum.
-/

open Matrix Set unitInterval
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker.OddLensSpace

open Torus

section Turning

variable (m : ℕ)

/-- The sum of two consecutive quotients of sines. -/
theorem add_mul_sin (x : ℝ) :
    (sineRatio (m + 1) (2 * x) + sineRatio m (2 * x)) * Real.sin x =
      Real.sin ((2 * m + 1) * x) := by
  have h := sineRatio_mul_sin m (2 * x)
  rw [sineRatio_add_one, show (2 * m + 1) * x = (m : ℤ) * (2 * x) + x by push_cast; ring,
    Real.sin_add, ← h, Real.cos_two_mul, Real.sin_two_mul]
  ring

/-- The difference of two consecutive quotients of sines. -/
theorem sub_mul_cos (x : ℝ) :
    (sineRatio (m + 1) (2 * x) - sineRatio m (2 * x)) * Real.cos x =
      Real.cos ((2 * m + 1) * x) := by
  have h := sineRatio_mul_sin m (2 * x)
  rw [sineRatio_add_one, show (2 * m + 1) * x = (m : ℤ) * (2 * x) + x by push_cast; ring,
    Real.cos_add, ← h, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination Real.cos x * sineRatio m (2 * x) * Real.sin_sq_add_cos_sq x

/-- The function `sin (p x) / (p sin x)`, where `p = 2 m + 1`. -/
def abscissa (x : ℝ) : ℝ := (sineRatio (m + 1) (2 * x) + sineRatio m (2 * x)) / (2 * m + 1)

/-- The function `cos (p x) / cos x`, where `p = 2 m + 1`. -/
def ordinate (x : ℝ) : ℝ := sineRatio (m + 1) (2 * x) - sineRatio m (2 * x)

/-- The vector with the components `abscissa m x` and `ordinate m x`, turned by the angle
`p x - π / 2`. -/
def direction (x : ℝ) : ℂ :=
  ⟨abscissa m x * Real.sin ((2 * m + 1) * x) + ordinate m x * Real.cos ((2 * m + 1) * x),
    ordinate m x * Real.sin ((2 * m + 1) * x) - abscissa m x * Real.cos ((2 * m + 1) * x)⟩

/-- The turned vector lies in the right half plane. -/
theorem direction_re_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : 0 < (direction m x).re := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have h2 : Real.sin ((2 * m + 1) * x) = (2 * m + 1) * (abscissa m x * Real.sin x) := by
    rw [← add_mul_sin, abscissa]
    field_simp
  have h3 : Real.cos ((2 * m + 1) * x) = ordinate m x * Real.cos x := (sub_mul_cos m x).symm
  have h4 := Real.sin_sq_add_cos_sq ((2 * m + 1) * x)
  show 0 < abscissa m x * Real.sin ((2 * m + 1) * x) + ordinate m x * Real.cos ((2 * m + 1) * x)
  rw [h2, h3] at h4 ⊢
  have h5 : 0 ≤ (2 * m + 1) * Real.sin x * abscissa m x ^ 2 := by positivity
  have h6 : 0 ≤ Real.cos x * ordinate m x ^ 2 := by positivity
  by_contra h
  have h7 : (2 * m + 1) * Real.sin x * abscissa m x ^ 2 = 0 := by linarith
  have h8 : Real.cos x * ordinate m x ^ 2 = 0 := by linarith
  have : (1 : ℝ) = 0 := by
    linear_combination -h4 + (2 * m + 1) * Real.sin x * h7 + Real.cos x * h8
  exact one_ne_zero this

/-- The angle of the vector with the components `abscissa m x` and `ordinate m x`, a continuous
function of `x`. -/
def angle (x : ℝ) : ℝ := (direction m x).arg + π / 2 - (2 * m + 1) * x

/-- The angle starts at `π / 4`. -/
theorem angle_zero : angle m 0 = π / 4 := by
  have h1 (n : ℤ) : sineRatio n (2 * 0) = n := by rw [mul_zero, sineRatio_zero_right]
  have h2 : direction m 0 = ⟨1, -1⟩ := by
    have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    have ha : abscissa m 0 = 1 := by
      rw [abscissa, h1, h1, div_eq_one_iff_eq hp]
      push_cast
      ring
    have ho : ordinate m 0 = 1 := by
      rw [ordinate, h1, h1]
      push_cast
      ring
    simp [direction, ha, ho]
  have h3 : direction m 0 = ((√2 : ℝ) : ℂ) *
      (Complex.cos ((-(π / 4) : ℝ) : ℂ) + Complex.sin ((-(π / 4) : ℝ) : ℂ) * Complex.I) := by
    have h4 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, h2]
    apply Complex.ext <;> simp <;> linear_combination (-1 / 2) * h4
  rw [angle, h3, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  · ring
  · constructor <;> linarith [Real.pi_pos]

/-- The components of the line in terms of its angle. -/
theorem exists_norm {x : ℝ} (h0 : 0 ≤ x) (h1 : x < π / 2) : ∃ R : ℂ, R ≠ 0 ∧
    (sineRatio (m + 1) (2 * x) : ℂ) = R * (Circle.exp (angle m x) * (2 * m + 1 - Complex.I) +
      (Circle.exp (angle m x) : ℂ)⁻¹ * (2 * m + 1 + Complex.I)) ∧
    (sineRatio m (2 * x) : ℂ) = R * (Circle.exp (angle m x) * (2 * m + 1 + Complex.I) +
      (Circle.exp (angle m x) : ℂ)⁻¹ * (2 * m + 1 - Complex.I)) := by
  have hd : direction m x ≠ 0 := fun h => by
    have := direction_re_pos m h0 h1
    simp [h] at this
  have hre : ‖direction m x‖ * Real.cos (direction m x).arg =
      abscissa m x * Real.sin ((2 * m + 1) * x) + ordinate m x * Real.cos ((2 * m + 1) * x) :=
    Complex.norm_mul_cos_arg _
  have him : ‖direction m x‖ * Real.sin (direction m x).arg =
      ordinate m x * Real.sin ((2 * m + 1) * x) - abscissa m x * Real.cos ((2 * m + 1) * x) :=
    Complex.norm_mul_sin_arg _
  have hsc := Real.sin_sq_add_cos_sq ((2 * m + 1) * x)
  have ha : abscissa m x = ‖direction m x‖ * Real.cos (angle m x) := by
    rw [angle, add_sub_right_comm, Real.cos_add_pi_div_two, Real.sin_sub]
    linear_combination (-abscissa m x) * hsc - Real.sin ((2 * m + 1) * x) * hre +
      Real.cos ((2 * m + 1) * x) * him
  have ho : ordinate m x = ‖direction m x‖ * Real.sin (angle m x) := by
    rw [angle, add_sub_right_comm, Real.sin_add_pi_div_two, Real.cos_sub]
    linear_combination (-ordinate m x) * hsc - Real.cos ((2 * m + 1) * x) * hre -
      Real.sin ((2 * m + 1) * x) * him
  have hsum : sineRatio (m + 1) (2 * x) + sineRatio m (2 * x) = (2 * m + 1) * abscissa m x := by
    rw [abscissa]
    field_simp
  have hsub : sineRatio (m + 1) (2 * x) - sineRatio m (2 * x) = ordinate m x := rfl
  have hu : (Circle.exp (angle m x) : ℂ) =
      Real.cos (angle m x) + Real.sin (angle m x) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hu' : (Circle.exp (angle m x) : ℂ)⁻¹ =
      Real.cos (angle m x) - Real.sin (angle m x) * Complex.I := by
    rw [← circle_conj, hu]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  refine ⟨‖direction m x‖ / 4, div_ne_zero (by simpa using hd) (by norm_num), ?_, ?_⟩
  · have h : sineRatio (m + 1) (2 * x) = ((2 * m + 1) * (‖direction m x‖ * Real.cos (angle m x)) +
        ‖direction m x‖ * Real.sin (angle m x)) / 2 := by
      rw [← ha, ← ho]
      linear_combination (hsum + hsub) / 2
    rw [hu', hu, h]
    push_cast
    linear_combination (‖direction m x‖ * Complex.sin (angle m x) / 2) * Complex.I_sq
  · have h : sineRatio m (2 * x) = ((2 * m + 1) * (‖direction m x‖ * Real.cos (angle m x)) -
        ‖direction m x‖ * Real.sin (angle m x)) / 2 := by
      rw [← ha, ← ho]
      linear_combination (hsum - hsub) / 2
    rw [hu', hu, h]
    push_cast
    linear_combination (-‖direction m x‖ * Complex.sin (angle m x) / 2) * Complex.I_sq

variable (j : ℕ)

/-- The angle of the line at the parameter `r` of the arc from the trivial character, `r = 0`, to
the `j`-th one, `r = 1`. -/
def arcAngle (r : ℝ) : ℝ := angle m (π * j / (2 * m + 1) * r)

variable {m j}

/-- Half the angle of the value at the core along the arc. -/
theorem arc_bounds {r : ℝ} (hjm : j ≤ m) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ π * j / (2 * m + 1) * r ∧ π * j / (2 * m + 1) * r < π / 2 := by
  have hp : (0 : ℝ) < 2 * m + 1 := by positivity
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have h1 : π * j / (2 * m + 1) < π / 2 := by
    rw [div_lt_div_iff₀ hp two_pos, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have h0 : 0 ≤ π * j / (2 * m + 1) := by positivity
  exact ⟨mul_nonneg h0 hr.1, (mul_le_of_le_one_right h0 hr.2).trans_lt h1⟩

/-- The angle is continuous along the arc. -/
theorem continuous_arcAngle (hjm : j ≤ m) {P : Type*} [TopologicalSpace P] {f : P → ℝ}
    (hf : Continuous f) (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Continuous fun x => arcAngle m j (f x) := by
  have hd : Continuous fun x => direction m (π * j / (2 * m + 1) * f x) := by
    have h1 := continuous_sineRatio (m + 1)
    have h2 := continuous_sineRatio m
    simp only [direction, abscissa, ordinate, Complex.mk_eq_add_mul_I]
    fun_prop
  have harg : Continuous fun x => (direction m (π * j / (2 * m + 1) * f x)).arg :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (Or.inl (direction_re_pos m (arc_bounds hjm (h x)).1
        (arc_bounds hjm (h x)).2))) hd.continuousAt
  unfold arcAngle angle
  fun_prop

/-- The angle starts at `π / 4`. -/
theorem arcAngle_zero : arcAngle m j 0 = π / 4 := by rw [arcAngle, mul_zero, angle_zero]

/-- The angle ends at `π / 2 - π j`, if `j` is positive. -/
theorem arcAngle_one (hj : 0 < j) (hjm : j ≤ m) : arcAngle m j 1 = π / 2 - π * j := by
  have hp : (0 : ℝ) < 2 * m + 1 := by positivity
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨h0, h1⟩ := arc_bounds hjm ⟨zero_le_one (α := ℝ), le_rfl⟩
  have h2 : (2 * m + 1) * (π * j / (2 * m + 1) * 1) = j * π := by
    field_simp
  have hs : Real.sin (π * j / (2 * m + 1) * 1) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have ha : abscissa m (π * j / (2 * m + 1) * 1) = 0 := by
    have h := add_mul_sin m (π * j / (2 * m + 1) * 1)
    rw [h2, Real.sin_nat_mul_pi] at h
    rw [abscissa, (mul_eq_zero.1 h).resolve_right hs, zero_div]
  have harg : (direction m (π * j / (2 * m + 1) * 1)).arg = 0 :=
    Complex.arg_eq_zero_iff.2 ⟨(direction_re_pos m h0 h1).le, by
      simp only [direction, ha, h2, Real.sin_nat_mul_pi]
      ring⟩
  rw [arcAngle, angle, harg, h2]
  ring

end Turning

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F) (m : ℕ)

/-- The inverse of `c 0 * c 1` is homotopic to the core of the first solid torus. -/
theorem lift_core_first (C : specialUnitaryGroup (Fin 2) ℂ) :
    c.lift (fun k => C ^ (![-(m + 1), m] : Fin (2 * 1) → ℤ) k) (c 0 * c 1)⁻¹ = C := by
  rw [map_inv, map_mul, lift_basis, lift_basis]
  simp only [cons_val_zero, cons_val_one]
  group

/-- The inverse of `c 0 * c 1` is homotopic to the core of the second solid torus. -/
theorem lift_core_second (C : specialUnitaryGroup (Fin 2) ℂ) :
    c.lift (fun k => C ^ (![m, -(m + 1)] : Fin (2 * 1) → ℤ) k) (c 0 * c 1)⁻¹ = C := by
  rw [map_inv, map_mul, lift_basis, lift_basis]
  simp only [cons_val_zero, cons_val_one]
  group

section Square

variable (j : ℕ)

/-- The logarithm of the `j`-th character along the first solid torus. -/
def firstLog : Additive F →+ ℝ :=
  logarithm c ((m + 1) * (j / (2 * m + 1))) (-m * (j / (2 * m + 1)))

/-- The logarithm of the `j`-th character along the second solid torus. -/
def secondLog : Additive F →+ ℝ :=
  logarithm c (-m * (j / (2 * m + 1))) ((m + 1) * (j / (2 * m + 1)))

/-- The first logarithm is a multiple of the exponents. -/
theorem firstLog_apply (k : Fin (2 * 1)) : firstLog c m j (Additive.ofMul (c k)) =
    (![-(m + 1), m] : Fin (2 * 1) → ℤ) k * -(j / (2 * m + 1)) := by
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [firstLog, logarithm_zero, cons_val_zero]
    push_cast
    ring
  · simp only [firstLog, logarithm_one, cons_val_one, cons_val_zero]
    push_cast
    ring

/-- The second logarithm is a multiple of the exponents. -/
theorem secondLog_apply (k : Fin (2 * 1)) : secondLog c m j (Additive.ofMul (c k)) =
    (![m, -(m + 1)] : Fin (2 * 1) → ℤ) k * -(j / (2 * m + 1)) := by
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [secondLog, logarithm_zero, cons_val_zero]
    push_cast
    ring
  · simp only [secondLog, logarithm_one, cons_val_one, cons_val_zero]
    push_cast
    ring

/-- The two logarithms differ by an integer. -/
theorem exists_firstLog_eq (k : Fin (2 * 1)) : ∃ l : ℤ, firstLog c m j (Additive.ofMul (c k)) =
    secondLog c m j (Additive.ofMul (c k)) + l := by
  have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  revert k
  refine Fin.forall_fin_two.2 ⟨⟨j, ?_⟩, ⟨-j, ?_⟩⟩
  · simp only [firstLog, secondLog, logarithm_zero]
    push_cast
    field_simp
    ring
  · simp only [firstLog, secondLog, logarithm_one]
    push_cast
    field_simp
    ring

/-- The characters of the square between the two arcs. -/
def squareChar (s t : ℝ) : F →* Circle := character (s • firstLog c m j - t • secondLog c m j)

/-- The number `exp (i (α + β) / 2)`, for the character with the values `exp (i α)`, `exp (i β)`. -/
def halfSum (s t : ℝ) : Circle := Circle.exp (π * j / (2 * m + 1) * (s - t))

/-- The number `exp (i (α - β) / 2)`, for the character with the values `exp (i α)`, `exp (i β)`. -/
def halfDifference (s t : ℝ) : Circle := Circle.exp (π * j * (s + t))

/-- The values of the characters of the square. -/
theorem squareChar_apply (s t : ℝ) (γ : F) : squareChar c m j s t γ =
    Circle.exp (2 * π * (s * firstLog c m j (Additive.ofMul γ) -
      t * secondLog c m j (Additive.ofMul γ))) := rfl

/-- The value at the first generator. -/
theorem squareChar_zero (s t : ℝ) :
    squareChar c m j s t (c 0) = halfSum m j s t * halfDifference j s t := by
  have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  rw [halfSum, halfDifference, ← Circle.exp_add, squareChar_apply, firstLog, secondLog,
    logarithm_zero, logarithm_zero]
  congr 1
  field_simp
  ring

/-- The value at the second generator. -/
theorem squareChar_one (s t : ℝ) :
    squareChar c m j s t (c 1) = halfSum m j s t * (halfDifference j s t)⁻¹ := by
  have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  rw [halfSum, halfDifference, ← Circle.exp_neg, ← Circle.exp_add, squareChar_apply, firstLog,
    secondLog, logarithm_one, logarithm_one]
  congr 1
  field_simp
  ring

variable {m j} in
/-- The coordinates are defined on the whole square. -/
theorem halfSum_sq_add_one (hjm : j ≤ m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : (halfSum m j s t : ℂ) ^ 2 + 1 ≠ 0 := by
  intro h
  have h1 : (halfSum m j s t : ℂ) + (halfSum m j s t : ℂ)⁻¹ = 0 := by
    have h0 : (halfSum m j s t : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
    linear_combination h
  rw [← circle_conj, Complex.add_conj, halfSum, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_eq_zero] at h1
  have h2 : 0 < Real.cos (π * j / (2 * m + 1) * (s - t)) := by
    obtain ⟨h3, h4⟩ := arc_bounds hjm ⟨zero_le_one (α := ℝ), le_rfl⟩
    rw [mul_one] at h3 h4
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  linarith

/-- The unitary frame over the square, in which the Lagrangian line of the second solid torus is the
graph of `1` for `s = 0` and `s = 1`. -/
def frame (s t : ℝ) : Fin 1 ⊕ Fin 1 → F → ℂ :=
  let u : ℂ := Circle.exp (arcAngle m j (s + t - 2 * s * t))
  Sum.elim
    (fun _ => coordinateVector c (squareChar c m j s t) (halfSum m j s t) (halfDifference j s t)
      (-(u * (2 * m + 1 + Complex.I)) / (2 * √(2 * m + 1)))
      (u * (2 * m + 1 - Complex.I) / (2 * √(2 * m + 1))))
    (fun _ => coordinateVector c (squareChar c m j s t) (halfSum m j s t) (halfDifference j s t)
      (-(u⁻¹ * (2 * m + 1 - Complex.I)) / (2 * √(2 * m + 1)))
      (u⁻¹ * (2 * m + 1 + Complex.I) / (2 * √(2 * m + 1))))

/-- The vectors of the frame are crossed homomorphisms. -/
theorem isCrossed_frame (s t : ℝ) (k : Fin 1 ⊕ Fin 1) :
    IsCrossed (squareChar c m j s t) (frame c m j s t k) := by
  rcases k with k | k <;> exact crossed_mul c _ _ _

/-- The square root of `p` is not zero. -/
theorem sqrt_ne_zero : (√(2 * m + 1) : ℂ) ≠ 0 := by
  have hp : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero hp.le]
  exact hp.ne'

variable {m j}

/-- The frame is unitary on the square. -/
theorem isUnitaryFrame_frame (hjm : j ≤ m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : IsUnitaryFrame (fun _ : Fin 1 => c 0) (fun _ => c 1)
      (squareChar c m j s t) (frame c m j s t) := by
  refine ⟨isCrossed_frame c m j s t, ?_⟩
  have hsq : (√(2 * m + 1) : ℂ) ^ 2 = 2 * m + 1 := by
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m + 1)
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  have h6 := sqrt_ne_zero m
  have hf := hermitianForm_frame c (halfSum_sq_add_one hjm hs ht) (squareChar_zero c m j s t)
    (squareChar_one c m j s t)
  have h0 : (Circle.exp (arcAngle m j (s + t - 2 * s * t)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  ext (k | k) (l | l) <;> obtain rfl := Subsingleton.elim k l
  all_goals
    simp only [of_apply, frame, Sum.elim_inl, Sum.elim_inr, coordinateVector, hf,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply_eq,
      Matrix.zero_apply, Matrix.neg_apply, map_div₀, map_mul, map_add, map_sub, map_neg, map_inv₀,
      circle_conj, Complex.conj_ofReal, Complex.conj_I, _root_.map_one, map_ofNat, map_natCast]
    field_simp
  · linear_combination (-4 * (2 * m + 1)) * Complex.I_sq - 4 * hsq
  · ring
  · ring
  · linear_combination 4 * (2 * m + 1) * Complex.I_sq + 4 * hsq

/-- The parameter of the angle in the square. -/
theorem add_sub_mem_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    s + t - 2 * s * t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  constructor <;> nlinarith

/-- The frame is continuous on the square. -/
theorem continuous_frame (hjm : j ≤ m) : Continuous fun p : I × I => frame c m j p.1 p.2 := by
  have hχ : ∀ γ, Continuous fun p : I × I => (squareChar c m j p.1 p.2 γ : ℂ) := by
    intro γ
    simp only [squareChar_apply]
    fun_prop
  have hp : Continuous fun p : I × I => halfSum m j p.1 p.2 := by
    unfold halfSum
    fun_prop
  have hq : Continuous fun p : I × I => halfDifference j p.1 p.2 := by
    unfold halfDifference
    fun_prop
  have hn : ∀ p : I × I, (halfSum m j p.1 p.2 : ℂ) ^ 2 + 1 ≠ 0 := fun p =>
    halfSum_sq_add_one hjm p.1.2 p.2.2
  have ha : Continuous fun p : I × I => arcAngle m j ((p.1 : ℝ) + p.2 - 2 * p.1 * p.2) :=
    continuous_arcAngle hjm (by fun_prop) fun p => add_sub_mem_Icc p.1.2 p.2.2
  have h6 : (2 * √(2 * m + 1) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (sqrt_ne_zero m)
  refine continuous_pi fun k => continuous_of_isCrossed c hχ
    (fun p => isCrossed_frame c m j _ _ k) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  all_goals
    rcases k with k | k <;>
    simp only [frame, Sum.elim_inl, Sum.elim_inr, coordinateVector, crossed_zero, crossed_one,
      ← Circle.coe_inv]
  · exact continuous_frameZero hp hq (by fun_prop) (by fun_prop) hn
  · exact continuous_frameZero hp hq (by fun_prop) (by fun_prop) hn
  · exact continuous_frameOne hp hq (by fun_prop) (by fun_prop) hn
  · exact continuous_frameOne hp hq (by fun_prop) (by fun_prop) hn

/-- The Lagrangian line of the first solid torus, where the value at the core is `exp (i θ)`. -/
theorem isGraph_first (hjm : j ≤ m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : |θ| = 2 * (π * j / (2 * m + 1) * (s + t - 2 * s * t)))
    (hχ : ∀ k, squareChar c m j s t (c k) =
      Circle.exp ((![-(m + 1), m] : Fin (2 * 1) → ℤ) k * θ)) :
    IsGraph (frame c m j s t)
      (unitaryOne (Circle.exp (4 * arcAngle m j (s + t - 2 * s * t))))
      (normalVectors (solidTorus c ![-(m + 1), m]) (squareChar c m j s t)) := by
  have hb := arc_bounds hjm (add_sub_mem_Icc hs ht)
  obtain ⟨R, hR, h1, h2⟩ := exists_norm m hb.1 hb.2
  have hu : (Circle.exp (4 * arcAngle m j (s + t - 2 * s * t)) : ℂ) =
      Circle.exp (arcAngle m j (s + t - 2 * s * t)) ^ 4 := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul]
    rfl
  have h6 := sqrt_ne_zero m
  have h0 : (Circle.exp (arcAngle m j (s + t - 2 * s * t)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  refine isGraph_solidTorus (lift_core_first c m) hχ (halfSum_sq_add_one hjm hs ht)
    (squareChar_zero c m j s t) (squareChar_one c m j s t) rfl rfl
    (μ := Circle.exp (arcAngle m j (s + t - 2 * s * t)) ^ 2 / (2 * √(2 * m + 1) * R)) ?_ ?_ ?_
  · exact div_ne_zero (pow_ne_zero _ h0) (mul_ne_zero (mul_ne_zero two_ne_zero h6) hR)
  · rw [← sineRatio_abs, hθ, cons_val_zero, sineRatio_neg, Complex.ofReal_neg, h1, hu, ← arcAngle]
    field_simp
    ring
  · rw [← sineRatio_abs, hθ, cons_val_one, cons_val_zero, h2, hu, ← arcAngle]
    field_simp
    ring

/-- The Lagrangian line of the second solid torus, where the value at the core is `exp (i θ)`. -/
theorem isGraph_second (hjm : j ≤ m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : |θ| = 2 * (π * j / (2 * m + 1) * (s + t - 2 * s * t)))
    (hχ : ∀ k, squareChar c m j s t (c k) =
      Circle.exp ((![m, -(m + 1)] : Fin (2 * 1) → ℤ) k * θ)) :
    IsGraph (frame c m j s t) 1
      (normalVectors (solidTorus c ![m, -(m + 1)]) (squareChar c m j s t)) := by
  have hb := arc_bounds hjm (add_sub_mem_Icc hs ht)
  obtain ⟨R, hR, h1, h2⟩ := exists_norm m hb.1 hb.2
  have h6 := sqrt_ne_zero m
  have h0 : (Circle.exp (arcAngle m j (s + t - 2 * s * t)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← unitaryOne_one]
  refine isGraph_solidTorus (lift_core_second c m) hχ (halfSum_sq_add_one hjm hs ht)
    (squareChar_zero c m j s t) (squareChar_one c m j s t) rfl rfl
    (μ := -1 / (2 * √(2 * m + 1) * R)) ?_ ?_ ?_
  · exact div_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero (mul_ne_zero two_ne_zero h6) hR)
  · rw [← sineRatio_abs, hθ, cons_val_zero, h2, Circle.coe_one, ← arcAngle]
    field_simp
    ring
  · rw [← sineRatio_abs, hθ, cons_val_one, cons_val_zero, sineRatio_neg, Complex.ofReal_neg, h1,
      Circle.coe_one, ← arcAngle]
    field_simp

/-- The relative first Chern number is `1 - 4 j`, if `j` is positive, and `0` for `j = 0`. -/
theorem isChernNumber (hjm : j ≤ m) :
    IsChernNumber (fun _ : Fin 1 => c 0) (fun _ => c 1) (fun _ => solidTorus c ![-(m + 1), m])
      (solidTorus c ![m, -(m + 1)]) (firstLog c m j) (secondLog c m j)
      (if j = 0 then 0 else 1 - 4 * j) := by
  have hπ := Real.pi_pos
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstart : Circle.exp (4 * arcAngle m j 0) ^ 2 = 1 := by
    rw [arcAngle_zero, pow_two, ← Circle.exp_add, ← Circle.exp_two_pi]
    congr 1
    ring
  have hend : Circle.exp (4 * arcAngle m j 1) ^ 2 = 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← hstart, arcAngle, arcAngle, Nat.cast_zero, mul_zero, zero_div, zero_mul, zero_mul]
    · rw [pow_two, ← Circle.exp_add, arcAngle_one hj hjm, ← Circle.exp_two_pi_mul_int (2 - 4 * j)]
      congr 1
      push_cast
      ring
  have ha : Continuous fun s : I => arcAngle m j s :=
    continuous_arcAngle hjm continuous_subtype_val fun s => s.2
  have ha' : Continuous fun s : I => arcAngle m j (1 - s) :=
    continuous_arcAngle hjm (by fun_prop) fun s => ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  refine ⟨⟨fun p => frame c m j p.1 p.2, continuous_frame c hjm⟩,
    ⟨fun s => unitaryOne (Circle.exp (4 * arcAngle m j s)),
      continuous_unitaryOne.comp (by fun_prop)⟩,
    ⟨fun s => unitaryOne (Circle.exp (4 * arcAngle m j (1 - s))),
      continuous_unitaryOne.comp (by fun_prop)⟩,
    ⟨fun s => 2 / π * (arcAngle m j s - arcAngle m j (1 - s)), by fun_prop⟩,
    fun s t => isUnitaryFrame_frame c hjm s.2 t.2, fun t => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, fun s => ?_, ?_⟩
  · show IsGraph (frame c m j 0 t) 1 (normalVectors _ (squareChar c m j 0 t))
    refine isGraph_second c hjm h01 t.2 (θ := 2 * (π * j / (2 * m + 1) * t)) ?_ fun k => ?_
    · rw [abs_of_nonneg (mul_nonneg two_pos.le (arc_bounds hjm t.2).1)]
      ring
    · rw [squareChar_apply, secondLog_apply]
      congr 1
      ring
  · show IsGraph (frame c m j 1 t) 1 (normalVectors _ (squareChar c m j 1 t))
    have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    refine isGraph_second c hjm h11 t.2 (θ := -(2 * (π * j / (2 * m + 1) * (1 - t)))) ?_ fun k => ?_
    · rw [abs_neg, abs_of_nonneg (mul_nonneg two_pos.le (arc_bounds hjm ht).1)]
      ring
    · obtain ⟨l, hl⟩ := exists_firstLog_eq c m j k
      rw [squareChar_apply, hl, secondLog_apply, Circle.exp_eq_exp]
      exact ⟨l, by ring⟩
  · show IsGraph (frame c m j s 0) _ (normalVectors _ (squareChar c m j s 0))
    have hp : (s : ℝ) + 0 - 2 * s * 0 = s := by ring
    have h := isGraph_first c hjm s.2 h01 (θ := -(2 * (π * j / (2 * m + 1) * s))) ?_ fun k => ?_
    · rwa [hp] at h
    · rw [abs_neg, abs_of_nonneg (mul_nonneg two_pos.le (arc_bounds hjm s.2).1), hp]
    · rw [squareChar_apply, firstLog_apply]
      congr 1
      ring
  · show IsGraph (frame c m j s 1) _ (normalVectors _ (squareChar c m j s 1))
    have hp : (s : ℝ) + 1 - 2 * s * 1 = 1 - s := by ring
    have hs : 1 - (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
    have h := isGraph_first c hjm s.2 h11 (θ := 2 * (π * j / (2 * m + 1) * (1 - s))) ?_
      fun k => ?_
    · rwa [hp] at h
    · rw [abs_of_nonneg (mul_nonneg two_pos.le (arc_bounds hjm hs).1), hp]
    · obtain ⟨l, hl⟩ := exists_firstLog_eq c m j k
      rw [squareChar_apply, eq_sub_iff_add_eq.2 hl.symm, firstLog_apply, Circle.exp_eq_exp]
      exact ⟨l, by ring⟩
  · exact unitaryOne_sq _ hstart
  · exact unitaryOne_sq _ hend
  · refine unitaryOne_sq _ ?_
    rw [Icc.coe_zero, sub_zero, hend]
  · refine unitaryOne_sq _ ?_
    rw [Icc.coe_one, sub_self, hstart]
  · simp only [ContinuousMap.coe_mk, unitaryOne_det, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    field_simp
    ring
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, sub_self, sub_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [arcAngle]
    · rw [if_neg hj.ne', arcAngle_one hj hjm, arcAngle_zero]
      push_cast
      field_simp
      ring

end Square

section Values

variable {m}

/-- The arc of characters that extend to the first solid torus. -/
theorem smul_mem_first (j : ℕ) (s : ℝ) : abelianRep (character (s • firstLog c m j)) ∈
    solidTorus c ![-(m + 1), m] := by
  refine ⟨_, abelianRep_apply_basis (θ := -(2 * π * (s * (j / (2 * m + 1))))) fun k => ?_⟩
  rw [LensSpace.character_apply, AddMonoidHom.smul_apply, firstLog_apply, smul_eq_mul]
  congr 1
  ring

/-- The arc of characters that extend to the second solid torus. -/
theorem smul_mem_second (j : ℕ) (s : ℝ) : abelianRep (character (s • secondLog c m j)) ∈
    solidTorus c ![m, -(m + 1)] := by
  refine ⟨_, abelianRep_apply_basis (θ := -(2 * π * (s * (j / (2 * m + 1))))) fun k => ?_⟩
  rw [LensSpace.character_apply, AddMonoidHom.smul_apply, secondLog_apply, smul_eq_mul]
  congr 1
  ring

/-- The two arcs end at the same character. -/
theorem character_secondLog (j : ℕ) :
    character (secondLog c m j) = character (firstLog c m j) := by
  refine c.ext_hom _ _ fun k => ?_
  obtain ⟨l, hl⟩ := exists_firstLog_eq c m j k
  rw [LensSpace.character_apply, LensSpace.character_apply, hl, eq_comm, Circle.exp_eq_exp]
  exact ⟨l, by ring⟩

/-- The correction term of the `j`-th character. -/
theorem isCorrectionTerm {j : ℕ} (hjm : j ≤ m) :
    IsCorrectionTerm c (fun _ => solidTorus c ![-(m + 1), m]) (solidTorus c ![m, -(m + 1)])
      (character (firstLog c m j))
      (if j = 0 then 0 else (1 - 4 * j + 8 * j ^ 2 / (2 * m + 1)) / 2) := by
  have hform : intersectionForm (fun _ : Fin 1 => c 0) (fun _ => c 1) (firstLog c m j)
      (secondLog c m j) = j ^ 2 / (2 * m + 1) := by
    have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    simp only [intersectionForm, Fin.sum_univ_one, firstLog, secondLog, logarithm_zero,
      logarithm_one]
    field_simp
    ring
  simp only [IsCorrectionTerm, LensSpace.evenTerms_eq, LensSpace.oddTerms_eq]
  refine ⟨_, _, _, smul_mem_first c j, rfl, smul_mem_second c j, character_secondLog c j,
    isChernNumber c hjm, ?_⟩
  rw [hform]
  split_ifs with hj
  · simp [hj]
  · push_cast
    ring

/-- The `j`-th character is a power of the first one. -/
theorem character_firstLog (j : ℕ) :
    character (firstLog c m j) = character (firstLog c m 1) ^ j := by
  refine c.ext_hom _ _ fun k => ?_
  rw [MonoidHom.pow_apply, LensSpace.character_apply, LensSpace.character_apply, firstLog_apply,
    firstLog_apply, ← Circle.exp_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- The value of the first character at the inverse of the core. -/
theorem character_firstLog_core : character (firstLog c m 1) (c 0 * c 1) =
    Circle.exp (2 * π / (2 * m + 1 : ℕ)) := by
  rw [map_mul, LensSpace.character_apply, LensSpace.character_apply, ← Circle.exp_add,
    firstLog_apply, firstLog_apply]
  congr 1
  simp only [cons_val_zero, cons_val_one]
  push_cast
  ring

/-- The characters that extend to both solid tori are the powers of the first one. -/
theorem mem_iff {χ : F →* Circle} :
    abelianRep χ ∈ solidTorus c ![-(m + 1), m] ∩ solidTorus c ![m, -(m + 1)] ↔
      ∃ l ∈ Icc (-m : ℤ) m, character (firstLog c m 1) ^ l = χ := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := character_apply_eq_zpow (lift_core_first c m) h1
    have e2 := character_apply_eq_zpow (lift_core_second c m) h2
    have hκ : χ (c 0 * c 1) ^ (2 * m + 1) = 1 := by
      have h := (e1 0).symm.trans (e2 0)
      simp only [cons_val_zero, map_inv, _root_.inv_zpow', neg_neg] at h
      rw [← zpow_natCast, show ((2 * m + 1 : ℕ) : ℤ) = m + (m + 1) by push_cast; ring,
        _root_.zpow_add, h, _root_.zpow_neg, mul_inv_cancel]
    obtain ⟨k, hk⟩ := Circle.exists_zpow_exp_two_pi_div_eq (n := 2 * m + 1) (by omega) hκ
    have hl := Int.bmod_add_bdiv k (2 * m + 1)
    have hl1 := Int.le_bmod (x := k) (m := 2 * m + 1) (by omega)
    have hl2 := Int.bmod_le (x := k) (m := 2 * m + 1) (by omega)
    refine ⟨k.bmod (2 * m + 1), ⟨by omega, by omega⟩, c.ext_hom _ _ fun i => ?_⟩
    have h1 := smul_mem_first c (m := m) 1 1
    rw [one_smul] at h1
    rw [e1, map_inv, ← hk, MonoidHom.zpow_apply, character_apply_eq_zpow (lift_core_first c m) h1,
      map_inv, character_firstLog_core, ← hl, _root_.zpow_add, _root_.zpow_mul, zpow_natCast,
      Circle.exp_two_pi_div_pow_self, _root_.one_zpow, mul_one, hl, ← _root_.inv_zpow,
      ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (k.bmod _)]
  · rintro ⟨l, -, rfl⟩
    constructor
    · refine ⟨_, abelianRep_apply_basis (θ := -(l * (2 * π / (2 * m + 1)))) fun k => ?_⟩
      rw [MonoidHom.zpow_apply, LensSpace.character_apply, firstLog_apply, ← Circle.exp_zsmul,
        zsmul_eq_mul]
      congr 1
      push_cast
      ring
    · refine ⟨_, abelianRep_apply_basis (θ := -(l * (2 * π / (2 * m + 1)))) fun k => ?_⟩
      rw [← character_secondLog, MonoidHom.zpow_apply, LensSpace.character_apply, secondLog_apply,
        ← Circle.exp_zsmul, zsmul_eq_mul]
      congr 1
      push_cast
      ring

/-- These powers are different. -/
theorem injOn_zpow : InjOn (fun l : ℤ => character (firstLog c m 1) ^ l) (Icc (-m : ℤ) m) := by
  intro l hl l' hl' h
  have h1 := DFunLike.congr_fun h (c 0 * c 1)
  simp only [MonoidHom.zpow_apply, character_firstLog_core] at h1
  rw [← mul_inv_eq_one, ← _root_.zpow_sub,
    Circle.exp_two_pi_div_zpow_eq_one_iff (Nat.succ_ne_zero _)] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by
    rw [abs_lt]
    push_cast
    constructor <;> linarith [hl.1, hl.2, hl'.1, hl'.2])
  linarith

/-- The two sets of representations meet cleanly at every common character. -/
theorem meetCleanly {χ : F →* Circle} (h₁ : abelianRep χ ∈ solidTorus c ![-(m + 1), m])
    (h₂ : abelianRep χ ∈ solidTorus c ![m, -(m + 1)]) :
    MeetCleanly (solidTorus c ![-(m + 1), m]) (solidTorus c ![m, -(m + 1)]) χ := by
  have e1 := character_apply_eq_zpow (lift_core_first c m) h₁
  have e2 := character_apply_eq_zpow (lift_core_second c m) h₂
  have hcob (x : ℂ) : IsCrossed χ fun γ => x * ((χ γ : ℂ) ^ 2 - 1) := by
    intro γ δ
    simp only [map_mul, Circle.coe_mul]
    ring
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_normalVectors_solidTorus_iff (lift_core_first c m) h₁] at h1
    rw [mem_normalVectors_solidTorus_iff (lift_core_second c m) h₂] at h2
    obtain ⟨hz, h1⟩ := h1
    by_cases hκ : (χ (c 0 * c 1)⁻¹ : ℂ) ^ 2 = 1
    · have hone : χ (c 0 * c 1)⁻¹ = Circle.exp 0 := by
        have h := (e1 0).symm.trans (e2 0)
        have hκ' : χ (c 0 * c 1)⁻¹ ^ (2 : ℤ) = 1 := by
          rw [zpow_ofNat]
          exact Circle.ext (by rw [Circle.coe_pow, hκ, Circle.coe_one])
        simp only [cons_val_zero] at h
        rw [Circle.exp_zero, ← zpow_one (χ (c 0 * c 1)⁻¹),
          show (1 : ℤ) = m + (m + 1) + 2 * -m by ring, _root_.zpow_add, _root_.zpow_add, ← h,
          _root_.zpow_mul, hκ', _root_.one_zpow, _root_.zpow_neg, inv_mul_cancel, mul_one]
      have h3 := (h1 0).symm.trans (h2.2 0)
      rw [apply_zpow hz hone, apply_zpow hz hone, sineRatio_zero_right, sineRatio_zero_right] at h3
      have h4 : z (c 0 * c 1)⁻¹ = 0 := by
        have hp : (2 * m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m)
        refine (mul_eq_zero.1 ?_).resolve_left hp
        simp only [cons_val_zero, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul] at h3
        push_cast at h3
        linear_combination -h3
      refine ⟨0, (isCrossed_ext c hz (hcob 0) fun k => ?_).symm⟩
      rw [h1, apply_zpow hz hone, h4, zero_mul, zero_mul]
    · obtain ⟨x, hx⟩ : ∃ x, z (c 0 * c 1)⁻¹ = x * ((χ (c 0 * c 1)⁻¹ : ℂ) ^ 2 - 1) :=
        ⟨_, (div_mul_cancel₀ _ (sub_ne_zero.2 hκ)).symm⟩
      refine ⟨x, (isCrossed_ext c hz (hcob x) fun k => ?_).symm⟩
      rw [h1, e1, ← map_zpow]
      exact zpow_mem (K := equalizer (w := fun γ => x * ((χ γ : ℂ) ^ 2 - 1)) hz (hcob x)) hx _
  · rintro ⟨x, rfl⟩
    constructor
    · rw [mem_normalVectors_solidTorus_iff (lift_core_first c m) h₁]
      refine ⟨hcob x, fun k => ?_⟩
      simp only [map_zpow, e1 k]
    · rw [mem_normalVectors_solidTorus_iff (lift_core_second c m) h₂]
      refine ⟨hcob x, fun k => ?_⟩
      simp only [map_zpow, e2 k]

variable (m) in
/-- The correction term of the character `ξ ^ l`, for the first character `ξ`. -/
def value (l : ℤ) : ℝ := if l = 0 then 0 else (1 - 4 * |l| + 8 * l ^ 2 / (2 * m + 1)) / 2

/-- The correction terms of the powers of the first character. -/
theorem isCorrectionTerm_zpow {l : ℤ} (hl : l ∈ Icc (-m : ℤ) m) :
    IsCorrectionTerm c (fun _ => solidTorus c ![-(m + 1), m]) (solidTorus c ![m, -(m + 1)])
      (character (firstLog c m 1) ^ l) (value m l) := by
  have h {j : ℕ} (hj : j ≤ m) : IsCorrectionTerm c (fun _ => solidTorus c ![-(m + 1), m])
      (solidTorus c ![m, -(m + 1)]) (character (firstLog c m 1) ^ j) (value m j) := by
    rw [← character_firstLog]
    convert isCorrectionTerm c hj using 1
    simp [value]
  obtain ⟨j, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [zpow_natCast]
    exact h (by exact_mod_cast hl.2)
  · rw [_root_.zpow_neg, zpow_natCast]
    convert (h (j := j) (by linarith [hl.1])).inv (fun _ g _ => conj_mem_solidTorus g)
      (fun g _ => conj_mem_solidTorus g) using 1
    simp [value]

/-- The sum of the correction terms of the characters `ξ ^ l` with `|l| ≤ n`. -/
theorem sum_value (n : ℕ) : ∑ l ∈ Finset.Icc (-n : ℤ) n, value m l =
    n - 2 * n * (n + 1) + 4 * n * (n + 1) * (2 * n + 1) / (3 * (2 * m + 1)) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h : Finset.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) =
        insert (-(n + 1 : ℤ)) (insert (n + 1 : ℤ) (Finset.Icc (-n : ℤ) n)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    have hv : value m (n + 1) = (1 - 4 * (n + 1) + 8 * (n + 1) ^ 2 / (2 * m + 1)) / 2 := by
      rw [value, if_neg (by omega)]
      push_cast
      rw [abs_of_nonneg (by positivity)]
    have hv' : value m (-(n + 1)) = value m (n + 1) := by
      simp only [value, neg_eq_zero]
      push_cast
      rw [abs_neg, neg_sq]
    rw [h, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, hv', hv]
    push_cast
    field_simp
    ring

/-- A sum over the common characters of the two solid tori. -/
theorem finsum_eq_sum (f : (F →* Circle) → ℝ) :
    ∑ᶠ χ ∈ {χ | abelianRep χ ∈ solidTorus c ![-(m + 1), m] ∩ solidTorus c ![m, -(m + 1)]}, f χ =
      ∑ l ∈ Finset.Icc (-m : ℤ) m, f (character (firstLog c m 1) ^ l) := by
  have h : {χ | abelianRep χ ∈ solidTorus c ![-(m + 1), m] ∩ solidTorus c ![m, -(m + 1)]} =
      (fun l : ℤ => character (firstLog c m 1) ^ l) '' Icc (-m : ℤ) m := by
    ext χ
    exact mem_iff c
  rw [h, finsum_mem_image (injOn_zpow c), ← Finset.coe_Icc, finsum_mem_coe_finset]

/-- **The correction terms of a lens space of odd order.**  Every common character of the two solid
tori has a correction term, and their sum is `-(p - 1) (p - 2) / 6`, where `p = 2 m + 1`. -/
theorem exists_isCorrectionTerm : ∃ r : (F →* Circle) → ℝ,
    (∀ χ, abelianRep χ ∈ solidTorus c ![-(m + 1), m] ∩ solidTorus c ![m, -(m + 1)] →
      IsCorrectionTerm c (fun _ => solidTorus c ![-(m + 1), m]) (solidTorus c ![m, -(m + 1)]) χ
        (r χ)) ∧
    ∑ᶠ χ ∈ {χ | abelianRep χ ∈ solidTorus c ![-(m + 1), m] ∩ solidTorus c ![m, -(m + 1)]}, r χ =
      -(m * (2 * m - 1) / 3) := by
  obtain ⟨J, hJ⟩ : ∃ J : (F →* Circle) → ℤ, ∀ l ∈ Icc (-m : ℤ) m,
      J (character (firstLog c m 1) ^ l) = l := ⟨_, (injOn_zpow c).leftInvOn_invFunOn⟩
  refine ⟨fun χ => value m (J χ), fun χ hχ => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (mem_iff c).1 hχ
    beta_reduce
    rw [hJ l hl]
    exact isCorrectionTerm_zpow c hl
  · have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    rw [finsum_eq_sum, Finset.sum_congr rfl fun l hl => by rw [hJ l (Finset.mem_Icc.1 hl)],
      sum_value]
    field_simp
    ring

end Values

end ComparisonTheorems.Walker.OddLensSpace
