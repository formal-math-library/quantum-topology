/-
The index of a unitary matrix at a crossing is the average of those on the two sides.
-/
import Canon.Lemmas.Walker.Turning.Angle
import Canon.Lemmas.Walker.Turning.Meet
import Canon.Lemmas.Walker.Turning.Transvection

/-!
# The index at a crossing

A unitary matrix `U` with one fixed vector `v` is multiplied by the reflections that turn a vector
`d` by `exp (2πi t)`.  If `d` is not orthogonal to `v`, the product has no fixed vectors for
`0 < t < 1`.  Its index is larger by `1 / 2` than that of `U`, and for `-1 < t < 0` it is smaller by
`1 / 2`.

## Main results

* `ComparisonTheorems.Walker.isFixedProjection_unitaryReflection_mul`
* `ComparisonTheorems.Walker.add_cornerAngle_unitaryReflection_mul`
-/

open Matrix
open scoped unitInterval ComplexOrder

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n] {U : unitaryGroup n ℂ} {v d : n → ℂ}

/-- When a vector that is not orthogonal to the only fixed vector is turned, no fixed vector is
left. -/
theorem isFixedProjection_unitaryReflection_mul (h : IsFixedProjection U.1 (lineProjection v))
    (hd : d ≠ 0) (hvd : star v ⬝ᵥ d ≠ 0) {z : Circle} (hz : z ≠ 1) :
    IsFixedProjection (unitaryReflection d hd z * U).1 0 := by
  have hUv : U.1 *ᵥ v = v := by
    rw [← lineProjection_mulVec_self v, mulVec_mulVec, h.2.2.1]
  refine ⟨isHermitian_zero, mul_zero _, mul_zero _, ?_⟩
  rw [add_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨y, hy, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hdd : star d ⬝ᵥ d ≠ 0 := mt dotProduct_star_self_eq_zero.1 hd
  have hz1 : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hz (Subtype.ext h)
  -- the vector `U y` differs from `y` by a multiple of `d`
  have h2 : U.1 *ᵥ y + (((z : ℂ) - 1) / (star d ⬝ᵥ d) * (star d ⬝ᵥ (U.1 *ᵥ y))) • d = y := by
    have h3 : (complexReflection d z * U.1) *ᵥ y = y := by
      rw [← sub_eq_zero, ← h1, sub_mulVec, one_mulVec]
      rfl
    rw [← mulVec_mulVec, complexReflection, add_mulVec, one_mulVec, smul_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, smul_smul] at h3
    exact h3
  -- the multiple is zero
  have hv : star v ⬝ᵥ (U.1 *ᵥ y) = star v ⬝ᵥ y := by
    have hU : (U.1)ᴴ * U.1 = 1 := (mem_unitaryGroup_iff').1 U.2
    conv_lhs => rw [← hUv]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  have h4 : star d ⬝ᵥ (U.1 *ᵥ y) = 0 := by
    have h5 := congrArg (star v ⬝ᵥ ·) h2
    simp only [dotProduct_add, dotProduct_smul, hv, smul_eq_mul, add_eq_left, mul_eq_zero,
      div_eq_zero_iff, hz1, hdd, hvd, or_false, false_or] at h5
    exact h5
  rw [h4, mul_zero, zero_smul, add_zero] at h2
  obtain ⟨c, rfl⟩ := (isFixedProjection_lineProjection_iff hUv).1 h y h2
  rw [h2, dotProduct_smul, smul_eq_mul, mul_eq_zero, star_dotProduct, star_eq_zero] at h4
  exact hy (by rw [h4.resolve_right hvd, zero_smul])

/-- When the vector is turned by half a turn, the angle at the corner does not change. -/
theorem cornerAngle_unitaryReflection_neg_one_mul
    (h : IsFixedProjection U.1 (lineProjection v)) (hd : d ≠ 0) (hvd : star v ⬝ᵥ d ≠ 0) :
    cornerAngle (unitaryReflection d hd (-1) * U) 0 = cornerAngle U (lineProjection v) := by
  have hv : star v ⬝ᵥ v ≠ 0 := by
    rintro h0
    rw [dotProduct_star_self_eq_zero.1 h0, star_zero, zero_dotProduct] at hvd
    exact hvd rfl
  -- the vector moves to a multiple of `v`, and the matrix to an involution
  let e : I → n → ℂ := fun s =>
    ((1 - s : ℝ) : ℂ) • d + (((s : ℝ) : ℂ) * (star v ⬝ᵥ d / star v ⬝ᵥ v)) • v
  have hve (s) : star v ⬝ᵥ e s = star v ⬝ᵥ d := by
    simp only [e, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_assoc, div_mul_cancel₀ _ hv]
    push_cast
    ring
  have he (s) : e s ≠ 0 := fun h0 => hvd (by rw [← hve s, h0, dotProduct_zero])
  have hec : Continuous e := by fun_prop
  let k : I → selfAdjoint (Matrix n n ℂ) := fun r => (r : ℝ) • fixedShift U.1 (lineProjection v)
  have hk : Continuous k := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun r : I => (r : ℝ) • (fixedShift U.1 (lineProjection v)).1
    fun_prop
  have hk0 : k 0 = 0 := zero_smul ℝ _
  have hk1 : k 1 = fixedShift U.1 (lineProjection v) := one_smul ℝ _
  let V : I → unitaryGroup n ℂ := fun r => shiftBack (k r) U
  have hV : Continuous V := continuous_shiftBack.comp₂ hk continuous_const
  have hV0 : V 0 = U := by simp [V, hk0]
  have hV1 : (V 1).1 = 2 • lineProjection v - 1 := by
    simp only [V, hk1, shiftBack_fixedShift h]
  have hVP (r) : IsFixedProjection (V r).1 (lineProjection v) := h.shiftBack _
  have hne : (-1 : Circle) ≠ 1 := fun h0 => by
    have h1 := congrArg Subtype.val h0
    norm_num at h1
  let W : I → unitaryGroup n ℂ := fun r => unitaryReflection (e r) (he r) (-1) * V r
  have hW : Continuous W := by
    refine Continuous.mul (Continuous.subtype_mk ?_ _) hV
    have h1 (s) : star (e s) ⬝ᵥ e s ≠ 0 := mt dotProduct_star_self_eq_zero.1 (he s)
    unfold complexReflection
    fun_prop (disch := assumption)
  have hWP (r) : IsFixedProjection (W r).1 0 :=
    isFixedProjection_unitaryReflection_mul (hVP r) (he r) (by rwa [hve]) hne
  have hc : cornerAngle (W 0) 0 - cornerAngle (V 0) (lineProjection v) =
      cornerAngle (W 1) 0 - cornerAngle (V 1) (lineProjection v) :=
    (isLocallyConstant_of_exp_sq_eq_one (f := fun r => cornerAngle (W r) 0 -
      cornerAngle (V r) (lineProjection v)) ((continuous_cornerAngle hW continuous_const hWP).sub
        (continuous_cornerAngle hV continuous_const hVP)) fun r => ?_).apply_eq_of_preconnectedSpace
          0 1
  · have h1 : (V 1).1 * (V 1).1 = 1 := by
      rw [hV1]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
        lineProjection_mul_self]
      module
    have h2 : (W 1).1 = -1 := by
      have h3 : complexReflection (e 1) ((-1 : Circle) : ℂ) = -(V 1).1 := by
        have h4 : e 1 = (star v ⬝ᵥ d / star v ⬝ᵥ v) • v := by simp [e]
        have h5 : star v ⬝ᵥ d / star v ⬝ᵥ v ≠ 0 := div_ne_zero hvd hv
        have h6 : star (star v ⬝ᵥ d / star v ⬝ᵥ v) ≠ 0 := star_ne_zero.2 h5
        rw [h4, complexReflection, hV1, lineProjection]
        generalize star v ⬝ᵥ d / star v ⬝ᵥ v = μ at h5 h6
        simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_vecMulVec, vecMulVec_smul,
          smul_smul, smul_eq_mul]
        have h7 : (((-1 : Circle) : ℂ) - 1) / (μ * (star μ * star v ⬝ᵥ v)) * (star μ * μ) =
            -(2 * (star v ⬝ᵥ v)⁻¹) := by
          have h8 : ((-1 : Circle) : ℂ) = -1 := rfl
          rw [h8]
          field_simp
          norm_num
        rw [h7]
        module
      change complexReflection (e 1) ((-1 : Circle) : ℂ) * (V 1).1 = -1
      rw [h3, neg_mul, h1]
    have h3 : cornerAngle (W 1) 0 = 0 :=
      cornerAngle_of_sq_eq_one isHermitian_zero (Subtype.ext (by
        change (W 1).1 ^ 2 = 1
        rw [h2, neg_sq, one_pow]))
    have h4 : cornerAngle (V 1) (lineProjection v) = 0 :=
      cornerAngle_of_sq_eq_one h.1 (Subtype.ext (by
        change (V 1).1 ^ 2 = 1
        rw [pow_two, h1]))
    have h5 : W 0 = unitaryReflection d hd (-1) * U := by
      have h6 : e 0 = d := by simp [e]
      simp only [W, hV0, h6]
    simp only [h3, h4, h5, hV0, sub_self] at hc
    exact sub_eq_zero.1 hc
  · have h1 := unitaryDet_sq (hWP r)
    have h2 := unitaryDet_sq (hVP r)
    rw [unitaryDet_unitaryReflection_mul, mul_pow, mul_pow, neg_one_sq, one_mul] at h1
    rw [mul_pow] at h2
    rw [mul_sub, Circle.exp_sub, div_pow, div_eq_one]
    exact mul_right_cancel (h1.trans h2.symm)

/-- **The index at a crossing**: if the vector is turned by `exp (2πi t)`, the index grows by
`1 / 2`. -/
theorem add_cornerAngle_unitaryReflection_mul (h : IsFixedProjection U.1 (lineProjection v))
    (hd : d ≠ 0) (hvd : star v ⬝ᵥ d ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    t + cornerAngle (unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U) 0 =
      cornerAngle U (lineProjection v) + 1 / 2 := by
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (unitaryDet U)
  have h1 := (isLocallyConstant_index (X := Set.Ioo (0 : ℝ) 1)
    (U := fun t => unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U) (P := fun _ => 0)
    (θ := fun t => t + θ / (2 * Real.pi))
    (((continuous_unitaryReflection d hd).comp (by fun_prop)).mul continuous_const)
    continuous_const (fun t => isFixedProjection_unitaryReflection_mul h hd hvd ?_) (by fun_prop)
    fun t => ?_).apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨1 / 2, by norm_num⟩
  · have h2 : Circle.exp (2 * Real.pi * (1 / 2)) = -1 := by
      refine Subtype.ext ?_
      rw [Circle.coe_exp]
      push_cast
      rw [mul_one_div, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_pi_mul_I]
    dsimp only at h1
    rw [h2, cornerAngle_unitaryReflection_neg_one_mul h hd hvd] at h1
    linarith
  · intro h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h2
    have h3 : (t : ℝ) = m := by
      have := Real.pi_ne_zero
      exact mul_left_cancel₀ (a := 2 * Real.pi) (by positivity) (by linear_combination hm)
    have h4 := t.2
    rw [h3] at h4
    have h5 : 0 < m := by exact_mod_cast h4.1
    have h6 : m < 1 := by exact_mod_cast h4.2
    omega
  · rw [unitaryDet_unitaryReflection_mul, ← hθ, ← Circle.exp_add]
    have := Real.pi_ne_zero
    congr 1
    field_simp

/-- The same for a rotation in the other direction. -/
theorem add_cornerAngle_unitaryReflection_mul_of_neg (h : IsFixedProjection U.1 (lineProjection v))
    (hd : d ≠ 0) (hvd : star v ⬝ᵥ d ≠ 0) {t : ℝ} (ht : t ∈ Set.Ioo (-1) 0) :
    t + cornerAngle (unitaryReflection d hd (Circle.exp (2 * Real.pi * t)) * U) 0 =
      cornerAngle U (lineProjection v) - 1 / 2 := by
  have h1 := add_cornerAngle_unitaryReflection_mul h hd hvd (t := t + 1)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [mul_add, mul_one, Circle.exp_add_two_pi] at h1
  linarith

end ComparisonTheorems.Walker

end
