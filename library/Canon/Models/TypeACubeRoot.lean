import Mathlib.RingTheory.RootsOfUnity.Complex

namespace TypeACubeRoot

/-- `ζ = exp(2πi/3)` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The primitive cube root of unity `ζ = exp(2πi/3)` as a unit of `ℂ`. -/
noncomputable def zeta : ℂˣ :=
  (isPrimitiveRoot_zeta.isUnit (by norm_num)).unit

/-- The unit `ζ` is a primitive cube root of unity in `ℂˣ`. -/
theorem zeta_isPrimitiveRoot : IsPrimitiveRoot zeta 3 :=
  isPrimitiveRoot_zeta.isUnit_unit (by norm_num)

/-- `ζ³ = 1`. -/
theorem zeta_pow_three : zeta ^ 3 = 1 :=
  zeta_isPrimitiveRoot.pow_eq_one

/-- `ζ ≠ 1`. -/
theorem zeta_ne_one : zeta ≠ 1 :=
  zeta_isPrimitiveRoot.ne_one (by norm_num)

/-- `ζ² ≠ 1`: the order of `ζ` is `3`, which does not divide `2`. -/
theorem zeta_sq_ne_one : zeta ^ 2 ≠ 1 := fun h => by
  have := (zeta_isPrimitiveRoot.pow_eq_one_iff_dvd 2).1 h
  norm_num at this

/-- The value of `ζ` in `ℂ` is `exp(2πi/3)`. -/
theorem coe_zeta : ((zeta : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) :=
  IsUnit.unit_spec _

/-- The braiding scalars of type `A_2`: `q_ii = ζ`, `q_01 = ζ⁻¹`, `q_10 = 1`. -/
noncomputable def typeATwoScalar (i j : Fin 2) : ℂˣ :=
  if i = j then zeta else if i < j then zeta⁻¹ else 1

/-- Every scalar of type `A_2` is a cube root of unity. -/
theorem typeATwoScalar_pow_three (i j : Fin 2) : typeATwoScalar i j ^ 3 = 1 := by
  fin_cases i <;> fin_cases j <;> simp [typeATwoScalar, zeta_pow_three, inv_pow]

/-- `q_ii = ζ` on `Fin 2`. -/
theorem typeATwoScalar_self (i : Fin 2) : typeATwoScalar i i = zeta := by
  simp [typeATwoScalar]

/-- `q_ij q_ji = ζ⁻¹` for adjacent `i < j` in `Fin 2`. -/
theorem typeATwoScalar_mul_adjacent (i j : Fin 2) (h : (i : ℕ) + 1 = j) :
    typeATwoScalar i j * typeATwoScalar j i = zeta⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp_all [typeATwoScalar]

/-- `q_ij q_ji = 1` for `i + 1 < j` in `Fin 2` (there is no such pair). -/
theorem typeATwoScalar_mul_far (i j : Fin 2) (h : (i : ℕ) + 1 < j) :
    typeATwoScalar i j * typeATwoScalar j i = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The braiding scalars of type `A_3`: `q_ii = ζ`, `q_01 = q_12 = ζ⁻¹`, `q_10 = q_21 = 1`,
`q_02 = ζ`, `q_20 = ζ⁻¹`. -/
noncomputable def typeAThreeScalar (i j : Fin 3) : ℂˣ :=
  if i = j then zeta
  else if (i : ℕ) + 1 = j then zeta⁻¹
  else if (j : ℕ) + 1 = i then 1
  else if i < j then zeta else zeta⁻¹

/-- Every scalar of type `A_3` is a cube root of unity. -/
theorem typeAThreeScalar_pow_three (i j : Fin 3) : typeAThreeScalar i j ^ 3 = 1 := by
  fin_cases i <;> fin_cases j <;> simp [typeAThreeScalar, zeta_pow_three, inv_pow]

/-- `q_ii = ζ` on `Fin 3`. -/
theorem typeAThreeScalar_self (i : Fin 3) : typeAThreeScalar i i = zeta := by
  simp [typeAThreeScalar]

/-- `q_ij q_ji = ζ⁻¹` for adjacent `i < j` in `Fin 3`. -/
theorem typeAThreeScalar_mul_adjacent (i j : Fin 3) (h : (i : ℕ) + 1 = j) :
    typeAThreeScalar i j * typeAThreeScalar j i = zeta⁻¹ := by
  fin_cases i <;> fin_cases j <;> simp_all [typeAThreeScalar]

/-- `q_ij q_ji = 1` for `i + 1 < j` in `Fin 3`: the pair `(0, 2)`, with `q_02 q_20 = ζ ζ⁻¹`. -/
theorem typeAThreeScalar_mul_far (i j : Fin 3) (h : (i : ℕ) + 1 < j) :
    typeAThreeScalar i j * typeAThreeScalar j i = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [typeAThreeScalar]

/-- The far scalar `q_02` of type `A_3` is `ζ`, not `1`. -/
theorem typeAThreeScalar_zero_two : typeAThreeScalar 0 2 = zeta := by
  simp [typeAThreeScalar]

/-- In a commutative group, a `3 × 3` array `a b c / d e f / g h i` with diagonal `q`, adjacent
products `b d = f h = q⁻¹` and far product `c g = 1` has total product `q`. -/
theorem prod_nine_eq {G : Type*} [CommGroup G] {q a b c d e f g h i : G} (ha : a = q)
    (he : e = q) (hi : i = q) (hbd : b * d = q⁻¹) (hfh : f * h = q⁻¹) (hcg : c * g = 1) :
    a * b * c * (d * e * f) * (g * h * i) = q := by
  calc _ = a * e * i * (b * d) * (f * h) * (c * g) := by ac_rfl
    _ = q := by rw [ha, he, hi, hbd, hfh, hcg]; group

end TypeACubeRoot
