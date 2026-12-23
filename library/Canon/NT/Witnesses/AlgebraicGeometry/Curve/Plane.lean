import Canon.AlgebraicGeometry.Curve.Plane

open MvPolynomial

namespace NT.Witnesses.AlgebraicGeometry.Curve.Plane

/-- The affine cubic `Y² = X³ − X` over `ℚ` (the elliptic curve of conductor `32`, affine
part). -/
noncomputable def cubicA : AffinePlaneCurve ℚ :=
  ⟨X 1 ^ 2 - (X 0 ^ 3 - X 0), fun h => by simpa using congrArg (eval ![0, 1]) h⟩

/-- `(0, 0)` and `(1, 0)` lie on `Y² = X³ − X`, and `(0, 1)` does not. -/
theorem cubicA_points : (![0, 0] : Fin 2 → ℚ) ∈ cubicA.points ℚ ∧
    (![1, 0] : Fin 2 → ℚ) ∈ cubicA.points ℚ ∧
    (![0, 1] : Fin 2 → ℚ) ∉ cubicA.points ℚ := by
  simp [AffinePlaneCurve.points, cubicA]

/-- The affine cubic `Y² = X³ − X` is nonsingular: `f`, `∂f/∂X = 1 − 3X²` and `∂f/∂Y = 2Y` have
no common zero over `ℚ̄`. -/
theorem cubicA_isNonsingular : cubicA.IsNonsingular := by
  rintro x ⟨hf, hd⟩
  have h0 := hd 0
  have h1 := hd 1
  simp [cubicA, pderiv_X] at hf h0 h1
  rw [h1] at hf
  have : (2 : AlgebraicClosure ℚ) = 0 := by
    linear_combination (9 * x 0) * hf + (2 - 3 * x 0 ^ 2) * h0
  exact two_ne_zero this

/-- The cubic form `Y²Z − (X³ − XZ²)` is homogeneous of degree `3`. -/
theorem cubicForm_isHomogeneous :
    IsHomogeneous (X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2) : MvPolynomial (Fin 3) ℚ) 3 := by
  apply IsHomogeneous.sub
  · simpa using ((isHomogeneous_X (R := ℚ) (1 : Fin 3)).pow 2).mul
      (isHomogeneous_X (R := ℚ) (2 : Fin 3))
  · apply IsHomogeneous.sub
    · simpa using (isHomogeneous_X (R := ℚ) (0 : Fin 3)).pow 3
    · simpa using (isHomogeneous_X (R := ℚ) (0 : Fin 3)).mul
        ((isHomogeneous_X (R := ℚ) (2 : Fin 3)).pow 2)

/-- The cubic form `Y²Z − (X³ − XZ²)` has total degree `3`. -/
theorem cubicForm_totalDegree :
    (X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2) : MvPolynomial (Fin 3) ℚ).totalDegree = 3 :=
  cubicForm_isHomogeneous.totalDegree (fun h => by simpa using congrArg (eval ![1, 0, 0]) h)

/-- The projective cubic `Y²Z = X³ − XZ²` over `ℚ`, the projective closure of `cubicA`. -/
noncomputable def cubicP : ProjectivePlaneCurve ℚ where
  eqn := X 1 ^ 2 * X 2 - (X 0 ^ 3 - X 0 * X 2 ^ 2)
  isHomogeneous := by rw [cubicForm_totalDegree]; exact cubicForm_isHomogeneous
  totalDegree_pos := by rw [cubicForm_totalDegree]; norm_num

/-- The point at infinity `(0 : 1 : 0)` lies on `Y²Z = X³ − XZ²`. -/
theorem cubicP_point_infinity :
    Projectivization.mk ℚ (![0, 1, 0] : Fin 3 → ℚ) (fun h => by simpa using congrFun h 1) ∈
      cubicP.points ℚ := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℚ (![0, 1, 0] : Fin 3 → ℚ)
    (fun h => by simpa using congrFun h 1)
  simp only [ProjectivePlaneCurve.points, Set.mem_ofPred_eq, ← ha]
  simp [cubicP, Units.smul_def]

/-- The projective cubic `Y²Z = X³ − XZ²` is nonsingular: its three partial derivatives
`Z² − 3X²`, `2YZ`, `Y² + 2XZ` have no common nonzero zero over `ℚ̄`. -/
theorem cubicP_isNonsingular : cubicP.IsNonsingular := by
  rintro v ⟨hv, -, hd⟩
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  simp [cubicP, pderiv_X] at h0 h1 h2
  apply hv
  have hX : v 0 = 0 ∧ v 2 = 0 := by
    rcases h1 with hZ | hY
    · have h3 : (3 : AlgebraicClosure ℚ) * v 0 ^ 2 = 0 := by
        linear_combination -h0 + v 2 * hZ
      exact ⟨by simpa using h3, hZ⟩
    · have hXZ : v 0 * (2 * v 2) = 0 := by linear_combination h2 - v 1 * hY
      have h6 : (6 : AlgebraicClosure ℚ) * v 0 ^ 3 = 0 := by
        linear_combination v 2 * hXZ - 2 * v 0 * h0
      have hX : v 0 = 0 := by simpa using h6
      have hZ : v 2 ^ 2 = 0 := by linear_combination h0 + 3 * v 0 * hX
      exact ⟨hX, pow_eq_zero_iff two_ne_zero |>.mp hZ⟩
  have hY : v 1 ^ 2 = 0 := by linear_combination h2 - 2 * v 0 * hX.2
  have hY' := pow_eq_zero_iff two_ne_zero |>.mp hY
  funext i
  fin_cases i <;> simp [hX.1, hX.2, hY']

end NT.Witnesses.AlgebraicGeometry.Curve.Plane
