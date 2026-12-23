import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Real numbers modulo `1`

Elementary facts on the classes in `UnitAddCircle = ℝ ⧸ ℤ` of real numbers, used to compute in the
torus `UnitAddCircle × UnitAddCircle` presented as the unit square with its opposite sides
identified.
-/

namespace UnitAddCircle

/-- Two real numbers have the same class modulo `1` exactly when they differ by an integer. -/
theorem coe_eq_coe_iff_exists_int {x y : ℝ} :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ m : ℤ, x - y = m := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    linarith

/-- Two real numbers at distance less than `1` have the same class modulo `1` only if they are
equal. -/
theorem coe_eq_coe_iff_of_abs_sub_lt_one {x y : ℝ} (h : |x - y| < 1) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ x = y := by
  refine ⟨fun hxy => ?_, fun hxy => by rw [hxy]⟩
  obtain ⟨m, hm⟩ := coe_eq_coe_iff_exists_int.1 hxy
  rw [hm] at h
  have hm0 : m = 0 := by
    have h1 : |m| < 1 := by exact_mod_cast h
    exact Int.abs_lt_one_iff.1 h1
  rw [hm0, Int.cast_zero, sub_eq_zero] at hm
  exact hm

/-- The class modulo `1` of a real number `x` with `0 < x < 1` is not the class of `0`. -/
theorem coe_ne_coe_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (x : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) := by
  intro h
  have h1 : |x - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  exact hx.1.ne' ((coe_eq_coe_iff_of_abs_sub_lt_one h1).1 h)

/-- The class modulo `1` of `1/2` is not the class of `0`. -/
theorem coe_one_half_ne_coe_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ ((0 : ℝ) : UnitAddCircle) :=
  coe_ne_coe_zero_of_mem_Ioo ⟨by norm_num, by norm_num⟩

/-- Every class modulo `1` is the class of a real number in `[0, 1)`. -/
theorem exists_mem_Ico_coe_eq (a : UnitAddCircle) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, (x : UnitAddCircle) = a := by
  have h : a ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  obtain ⟨x, hx, rfl⟩ := h
  rw [zero_add] at hx
  exact ⟨x, hx, rfl⟩

end UnitAddCircle

/-- A point of the unit circle in the plane is `(cos θ, sin θ)` for some angle `θ`. -/
theorem Real.exists_cos_eq_sin_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hs : Real.sqrt (1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg (not_le.1 hb), neg_neg]

/-- The coordinates of a point of the closed disc of radius `1/4` around the origin are at most
`1/4` in absolute value. -/
theorem abs_le_quarter_of_sq_add_sq_le {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 16) :
    |x| ≤ 1 / 4 ∧ |y| ≤ 1 / 4 :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) (by norm_num),
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) (by norm_num)⟩

/-- The closed disc of radius `1/4` around the origin of the plane is compact. -/
theorem isCompact_closedDisc_quarter :
    IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 16} := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4)).prod
      (isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4)))
    (isClosed_le (by fun_prop) continuous_const) ?_
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy⟩ := abs_le_quarter_of_sq_add_sq_le h
  rw [abs_le] at hx hy
  exact ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hy.1], hy.2⟩⟩
