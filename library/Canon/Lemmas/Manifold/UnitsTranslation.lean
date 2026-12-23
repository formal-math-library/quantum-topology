import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Derivatives of translations and of conjugation in the group of units of a normed algebra

The group of units `Rˣ` of a complete normed algebra `R` is a Lie group modelled on `R`, with the
inclusion into `R` as its only chart, so that its tangent spaces are `R` itself.

* `Units.hasMFDerivAt_of_hasFDerivAt`: a map of `Rˣ` to itself is differentiable as soon as it is
  so when read in `R`.
* `Units.hasMFDerivAt_mul_right`, `Units.hasMFDerivAt_mul_left`, `Units.mfderiv_mul_right_apply`,
  `Units.mfderiv_mul_left_apply`: the derivative of the right translation by `g` is `v ↦ v * g`
  and that of the left translation is `v ↦ g * v`.
* `Units.mfderiv_mul_inv_right_apply`: the derivative of
  `a ↦ a * g⁻¹` is `v ↦ v * g⁻¹`.
* `Units.hasMFDerivAt_conj_one`, `Units.mfderiv_conj_one_apply`: the derivative at the identity
  of the conjugation `a ↦ a * g * a⁻¹` is `v ↦ v * g - g * v`.
* `Units.mulInvariantVectorField_apply`: the left-invariant vector field of `x` is `g ↦ g * x`.
* `Quaternion.unitJ`: the quaternion `j` as a unit of the real quaternions, with the products
  `i * j = k`, `j * i = -k` and `i * j⁻¹ = -k` in coordinates, where the quaternion with
  coordinates `(a, b, c, d)` is written `(Quaternion.equivTuple ℝ).symm ![a, b, c, d]`.
-/

open scoped Manifold

namespace Units

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAlgebra 𝕜 R]

/-- The inverse of the chart of the units sends a unit, seen in the algebra, to itself. -/
theorem chart_symm_val (u : Rˣ) :
    (Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : Rˣ → R)).symm (u : R) = u := by
  have := (Units.isOpenEmbedding_val.toOpenPartialHomeomorph (Units.val : Rˣ → R)).left_inv
    (x := u) (by simp)
  simpa using this

/-- A map of the units to themselves which, read in the algebra, has derivative `L` at `h` has
derivative `L` at `h` as a map of manifolds. -/
theorem hasMFDerivAt_of_hasFDerivAt {f : Rˣ → Rˣ} {h : Rˣ} {L : R →L[𝕜] R}
    (hc : ContinuousAt f h)
    (hf : HasFDerivAt (fun r : R => ((f ((Units.isOpenEmbedding_val.toOpenPartialHomeomorph
      (Units.val : Rˣ → R)).symm r) : Rˣ) : R)) L (h : R)) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) f h L := by
  refine ⟨hc, ?_⟩
  refine (hf.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards with r
  simp [writtenInExtChartAt, extChartAt]

/-- The derivative of the right translation by `g` in the units is `v ↦ v * g`. -/
theorem hasMFDerivAt_mul_right (g h : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g) h
      ((ContinuousLinearMap.mul 𝕜 R).flip (g : R)) := by
  refine hasMFDerivAt_of_hasFDerivAt (continuous_mul_const g).continuousAt ?_
  have key : HasFDerivAt (fun r : R => r * (g : R)) ((ContinuousLinearMap.mul 𝕜 R).flip (g : R))
      (h : R) := ((ContinuousLinearMap.mul 𝕜 R).flip (g : R)).hasFDerivAt
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨h, rfl⟩] with r hr
  obtain ⟨u, rfl⟩ := hr
  simp [chart_symm_val]

/-- The derivative of the left translation by `g` in the units is `v ↦ g * v`. -/
theorem hasMFDerivAt_mul_left (g h : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => g * a) h
      (ContinuousLinearMap.mul 𝕜 R (g : R)) := by
  refine hasMFDerivAt_of_hasFDerivAt (continuous_const_mul g).continuousAt ?_
  have key : HasFDerivAt (fun r : R => (g : R) * r) (ContinuousLinearMap.mul 𝕜 R (g : R))
      (h : R) := (ContinuousLinearMap.mul 𝕜 R (g : R)).hasFDerivAt
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨h, rfl⟩] with r hr
  obtain ⟨u, rfl⟩ := hr
  simp [chart_symm_val]

/-- The derivative of the right translation by `g` in the units sends `v` to `v * g`. -/
theorem mfderiv_mul_right_apply (g h : Rˣ) (v : R) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g) h v : R) = v * (g : R) := by
  rw [(hasMFDerivAt_mul_right (𝕜 := 𝕜) g h).mfderiv]
  rfl

/-- The derivative of the left translation by `g` in the units sends `v` to `g * v`. -/
theorem mfderiv_mul_left_apply (g h : Rˣ) (v : R) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => g * a) h v : R) = (g : R) * v := by
  rw [(hasMFDerivAt_mul_left (𝕜 := 𝕜) g h).mfderiv]
  rfl

/-- The derivative of `a ↦ a * g⁻¹` in the units sends `v` to `v * g⁻¹`. -/
theorem mfderiv_mul_inv_right_apply (g h : Rˣ) (v : R) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g⁻¹) h v : R) = v * ((g⁻¹ : Rˣ) : R) :=
  mfderiv_mul_right_apply g⁻¹ h v

/-- The derivative at the identity of the conjugation `a ↦ a * g * a⁻¹` of the units is
`v ↦ v * g - g * v`. -/
theorem hasMFDerivAt_conj_one (g : Rˣ) :
    HasMFDerivAt 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g * a⁻¹) 1
      ((ContinuousLinearMap.mul 𝕜 R).flip (g : R) - ContinuousLinearMap.mul 𝕜 R (g : R)) := by
  refine hasMFDerivAt_of_hasFDerivAt
    ((continuous_mul_const g).mul continuous_inv).continuousAt ?_
  have ha : HasFDerivAt (fun r : R => r * (g : R)) ((ContinuousLinearMap.mul 𝕜 R).flip (g : R))
      ((1 : Rˣ) : R) := ((ContinuousLinearMap.mul 𝕜 R).flip (g : R)).hasFDerivAt
  have hb := hasFDerivAt_ringInverse (𝕜 := 𝕜) (1 : Rˣ)
  have key := ha.mul' hb
  refine (key.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [sub_eq_add_neg, add_comm]
  · filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, rfl⟩] with r hr
    obtain ⟨u, rfl⟩ := hr
    simp [chart_symm_val]

/-- The derivative at the identity of the conjugation `a ↦ a * g * a⁻¹` of the units sends `v` to
`v * g - g * v`. -/
theorem mfderiv_conj_one_apply (g : Rˣ) (v : R) :
    (mfderiv 𝓘(𝕜, R) 𝓘(𝕜, R) (fun a : Rˣ => a * g * a⁻¹) 1 v : R) = v * (g : R) - (g : R) * v := by
  rw [(hasMFDerivAt_conj_one (𝕜 := 𝕜) g).mfderiv]
  rfl

/-- In the units of a complete normed algebra the left-invariant vector field of `x` is
`g ↦ g * x`. -/
theorem mulInvariantVectorField_apply (x : R) (g : Rˣ) :
    (mulInvariantVectorField (I := 𝓘(𝕜, R)) (G := Rˣ) x g : R) = (g : R) * x :=
  mfderiv_mul_left_apply g 1 x

end Units

namespace Quaternion

theorem equivTuple_symm_re (v : Fin 4 → ℝ) : ((equivTuple ℝ).symm v).re = v 0 := rfl

theorem equivTuple_symm_imI (v : Fin 4 → ℝ) : ((equivTuple ℝ).symm v).imI = v 1 := rfl

theorem equivTuple_symm_imJ (v : Fin 4 → ℝ) : ((equivTuple ℝ).symm v).imJ = v 2 := rfl

theorem equivTuple_symm_imK (v : Fin 4 → ℝ) : ((equivTuple ℝ).symm v).imK = v 3 := rfl

/-- The quaternion `j`, as a unit of the real quaternions. -/
noncomputable def unitJ : (ℍ[ℝ])ˣ := Units.mk0 ((equivTuple ℝ).symm ![0, 0, 1, 0]) (by
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  simp [-equivTuple_symm_apply, equivTuple_symm_imJ] at this)

theorem unitJ_val : ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = (equivTuple ℝ).symm ![0, 0, 1, 0] := rfl

theorem unitJ_inv_val :
    ((unitJ⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) = (equivTuple ℝ).symm ![0, 0, -1, 0] := by
  have h : (unitJ : (ℍ[ℝ])ˣ) * Units.mk0 ((equivTuple ℝ).symm ![0, 0, -1, 0]) (by
      intro h
      have := congrArg (fun q : ℍ[ℝ] => q.imJ) h
      simp [-equivTuple_symm_apply, equivTuple_symm_imJ] at this) = 1 := by
    ext <;> simp [-equivTuple_symm_apply, unitJ, equivTuple_symm_re, equivTuple_symm_imI,
      equivTuple_symm_imJ, equivTuple_symm_imK]
  exact (congrArg Units.val (eq_inv_of_mul_eq_one_right h)).symm

/-- `i * j = k`. -/
theorem i_mul_unitJ :
    (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) =
      (equivTuple ℝ).symm ![0, 0, 0, 1] := by
  rw [unitJ_val]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- `j * i = -k`. -/
theorem unitJ_mul_i :
    ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 1, 0, 0] =
      (equivTuple ℝ).symm ![0, 0, 0, -1] := by
  rw [unitJ_val]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- `i * j⁻¹ = -k`. -/
theorem i_mul_unitJ_inv :
    (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ⁻¹ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) =
      (equivTuple ℝ).symm ![0, 0, 0, -1] := by
  rw [unitJ_inv_val]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- `i * j - j * i = 2k`. -/
theorem i_mul_unitJ_sub :
    (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) -
      ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 1, 0, 0] =
      (equivTuple ℝ).symm ![0, 0, 0, 2] := by
  rw [i_mul_unitJ, unitJ_mul_i]
  have h2 : (1 : ℝ) + 1 = 2 := one_add_one_eq_two
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK, h2]

/-- `j * i - i * j = -2k`. -/
theorem unitJ_mul_i_sub :
    ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 1, 0, 0] -
      (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) =
      (equivTuple ℝ).symm ![0, 0, 0, -2] := by
  have h2 : (-1 : ℝ) - 1 = -2 := by norm_num
  rw [i_mul_unitJ, unitJ_mul_i]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK, h2]

/-- `i * j + j * i = 0`. -/
theorem i_mul_unitJ_add :
    (equivTuple ℝ).symm ![0, 1, 0, 0] * ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) +
      ((unitJ : (ℍ[ℝ])ˣ) : ℍ[ℝ]) * (equivTuple ℝ).symm ![0, 1, 0, 0] =
      (equivTuple ℝ).symm ![0, 0, 0, 0] := by
  rw [i_mul_unitJ, unitJ_mul_i]
  ext <;> simp [-equivTuple_symm_apply, equivTuple_symm_re, equivTuple_symm_imI,
    equivTuple_symm_imJ, equivTuple_symm_imK]

/-- Quaternions with different coefficients of `k` are different. -/
theorem equivTuple_symm_ne_of_imK {a b : Fin 4 → ℝ} (h : a 3 ≠ b 3) :
    (equivTuple ℝ).symm a ≠ (equivTuple ℝ).symm b :=
  fun e => h (congrArg (fun q : ℍ[ℝ] => q.imK) e)

/-- A quaternion with a non-zero coefficient of `k` is not zero. -/
theorem equivTuple_symm_ne_zero_of_imK {a : Fin 4 → ℝ} (h : a 3 ≠ 0) :
    (equivTuple ℝ).symm a ≠ 0 :=
  fun e => h (congrArg (fun q : ℍ[ℝ] => q.imK) e)

end Quaternion
