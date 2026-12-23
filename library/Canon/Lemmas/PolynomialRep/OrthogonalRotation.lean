/-
The rotations of a coordinate plane as a one-parameter subgroup of the orthogonal group.
-/
import Canon.Lemmas.PolynomialRep.OrthogonalGeneration
import Mathlib.Algebra.Polynomial.Roots

/-!
# The rotations of a coordinate plane

The rotations of the plane of two coordinates are the image of a homomorphism
`OrthogonalGroup.rot` from `ℂˣ`, the parameter being the cosine plus `i` times the sine. A
multiplicative function of the parameter that is a Laurent polynomial is a power of the parameter
(`Polynomial.exists_zpow_of_mul`).
-/

open Matrix

/-- A multiplicative function on the non-zero elements of an infinite field that becomes
polynomial after multiplication with a power of the variable is a power of the variable. -/
theorem Polynomial.exists_zpow_of_mul {k : Type*} [Field k] [Infinite k] (u : k → k)
    (hu : ∀ z w, z ≠ 0 → w ≠ 0 → u (z * w) = u z * u w) (h1 : u 1 = 1) (K : ℕ)
    (P : Polynomial k) (hP : ∀ z, z ≠ 0 → z ^ K * u z = P.eval z) :
    ∃ m : ℤ, ∀ z, z ≠ 0 → u z = z ^ m := by
  have hP0 : P ≠ 0 := by
    intro h
    have := hP 1 one_ne_zero
    rw [h, eval_zero, one_pow, one_mul, h1] at this
    exact one_ne_zero this
  refine ⟨(P.natDegree : ℤ) - K, fun z hz => ?_⟩
  have hcomp : P.comp (C z * X) = C (P.eval z) * P := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono
      fun w hw => ?_)
    have hw0 : w ≠ 0 := hw
    change eval w (P.comp (C z * X)) = eval w (C (P.eval z) * P)
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C,
      ← hP _ (mul_ne_zero hz hw0), ← hP z hz, ← hP w hw0, hu z w hz hw0, mul_pow]
    ring
  have hc := congrArg (fun Q => Q.coeff P.natDegree) hcomp
  simp only [comp_C_mul_X_coeff, coeff_C_mul, coeff_natDegree] at hc
  have hev : P.eval z = z ^ P.natDegree :=
    (mul_right_cancel₀ (leadingCoeff_ne_zero.2 hP0) (by rw [← hc]; ring))
  rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast, ← hev, ← hP z hz,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]

namespace OrthogonalGroup

variable {N : ℕ}

/-- The cosine of the rotation with parameter `z`. -/
noncomputable def rotCos (z : ℂ) : ℂ := (z + z⁻¹) / 2

/-- The sine of the rotation with parameter `z`. -/
noncomputable def rotSin (z : ℂ) : ℂ := (z - z⁻¹) / (2 * Complex.I)

/-- The cosine and the sine of a parameter have squares with sum one. -/
theorem rotCos_sq_add_rotSin_sq {z : ℂ} (hz : z ≠ 0) :
    rotCos z * rotCos z + rotSin z * rotSin z = 1 := by
  have := Complex.I_mul_I
  rw [rotCos, rotSin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The cosine of a product of parameters. -/
theorem rotCos_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    rotCos (z * w) = rotCos z * rotCos w - rotSin z * rotSin w := by
  simp only [rotCos, rotSin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The sine of a product of parameters. -/
theorem rotSin_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    rotSin (z * w) = rotCos z * rotSin w + rotSin z * rotCos w := by
  simp only [rotCos, rotSin]
  field_simp
  ring

/-- The rotations of a coordinate plane as a homomorphism from the non-zero complex numbers. -/
noncomputable def rot {p q : Fin N} (hpq : p ≠ q) : ℂˣ →* orthogonalGroup (Fin N) ℂ where
  toFun z := ⟨rotationMatrix p q (rotCos z) (rotSin z),
    rotationMatrix_mem hpq (rotCos_sq_add_rotSin_sq z.ne_zero)⟩
  map_one' := Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
    rw [OneMemClass.coe_one, one_mulVec, rotationMatrix_mulVec hpq]
    simp only [Units.val_one, rotCos, rotSin]
    split
    · next h => subst h; norm_num
    split
    · next h => subst h; norm_num
    · rfl)
  map_mul' z w := Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
    rw [Submonoid.coe_mul, ← mulVec_mulVec]
    simp only [Units.val_mul, rotationMatrix_mulVec hpq, rotCos_mul z.ne_zero w.ne_zero,
      rotSin_mul z.ne_zero w.ne_zero, if_pos, if_neg hpq.symm]
    split
    · ring
    split
    · ring
    · rfl)

variable {p q : Fin N} (hpq : p ≠ q)

/-- The action of a rotation. -/
theorem rot_mulVec (z : ℂˣ) (v : Fin N → ℂ) (a : Fin N) :
    ((rot hpq z).1 *ᵥ v) a = if a = p then rotCos z * v p + rotSin z * v q
      else if a = q then -rotSin z * v p + rotCos z * v q else v a :=
  rotationMatrix_mulVec hpq _ _ v a

/-- Every rotation of the plane is the rotation of a parameter. -/
theorem exists_rot_eq {g : orthogonalGroup (Fin N) ℂ} (hg : g ∈ rotations p q) :
    ∃ z : ℂˣ, rot hpq z = g := by
  obtain ⟨c, s, h, hg⟩ := hg
  have hmul : (c + Complex.I * s) * (c - Complex.I * s) = 1 := by
    linear_combination h - s * s * Complex.I_mul_I
  refine ⟨⟨c + Complex.I * s, c - Complex.I * s, hmul, by rw [mul_comm]; exact hmul⟩,
    Subtype.ext ?_⟩
  change rotationMatrix p q (rotCos (c + Complex.I * s)) (rotSin (c + Complex.I * s)) = g.1
  rw [hg, rotCos, rotSin, inv_eq_of_mul_eq_one_right hmul]
  congr 1
  · ring
  · field_simp [Complex.I_ne_zero]
    ring

/-- The sign change of a coordinate outside the plane commutes with the rotations. -/
theorem signElem_mul_rot {a : Fin N} (hap : a ≠ p) (haq : a ≠ q) (z : ℂˣ) :
    signElem a * rot hpq z = rot hpq z * signElem a := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec, rot_mulVec hpq,
    if_neg hap.symm, if_neg haq.symm]
  by_cases hi : i = a
  · subst hi; simp [hap, haq]
  · simp [hi]

/-- The sign change of the first coordinate of the plane inverts the rotations. -/
theorem signElem_mul_rot_mul_signElem_left (z : ℂˣ) :
    signElem p * rot hpq z * signElem p = rot hpq z⁻¹ := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec, rot_mulVec hpq,
    if_neg hpq.symm, if_pos]
  have hc : rotCos (z⁻¹ : ℂˣ) = rotCos z := by
    rw [Units.val_inv_eq_inv_val, rotCos, rotCos, inv_inv, add_comm]
  have hs : rotSin (z⁻¹ : ℂˣ) = -rotSin z := by
    rw [Units.val_inv_eq_inv_val, rotSin, rotSin, inv_inv]; ring
  rw [hc, hs]
  by_cases hi : i = p
  · rw [if_pos hi, if_pos hi, if_pos hi]; ring
  by_cases hq : i = q
  · simp [hq, hpq.symm]
  · simp [hi, hq]

/-- The sign change of the second coordinate of the plane inverts the rotations. -/
theorem signElem_mul_rot_mul_signElem_right (z : ℂˣ) :
    signElem q * rot hpq z * signElem q = rot hpq z⁻¹ := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec, rot_mulVec hpq,
    if_neg hpq, if_pos]
  have hc : rotCos (z⁻¹ : ℂˣ) = rotCos z := by
    rw [Units.val_inv_eq_inv_val, rotCos, rotCos, inv_inv, add_comm]
  have hs : rotSin (z⁻¹ : ℂˣ) = -rotSin z := by
    rw [Units.val_inv_eq_inv_val, rotSin, rotSin, inv_inv]; ring
  rw [hc, hs]
  by_cases hi : i = p
  · simp [hi, hpq]
  by_cases hq : i = q
  · simp only [if_pos hq, if_neg hi]; ring
  · simp [hi, hq]

/-- The quarter turn, as a unit. -/
noncomputable def quarter : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- An exchange of two coordinates is a sign change times the quarter turn. -/
theorem permElem_swap :
    permElem (Equiv.swap p q) = signElem q * rot hpq quarter := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  have hc : rotCos Complex.I = 0 := by simp [rotCos]
  have hs : rotSin Complex.I = 1 := by
    rw [rotSin, Complex.inv_I, sub_neg_eq_add, ← two_mul, div_self]
    simp
  change (permMatrixElem _ *ᵥ _) i = _
  simp only [permMatrixElem_mulVec, Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec,
    rot_mulVec hpq, quarter, Units.val_mk0, hc, hs, zero_mul, one_mul, zero_add, add_zero]
  by_cases hi : i = p
  · simp [hi, hpq]
  by_cases hq : i = q
  · simp [hq, hpq.symm]
  · simp [hi, hq, Equiv.swap_apply_of_ne_of_ne hi hq]

/-- A permutation carries a sign change to the sign change of the image coordinate. -/
theorem permElem_mul_signElem (σ : Equiv.Perm (Fin N)) (a : Fin N) :
    permElem σ * signElem a = signElem (σ a) * permElem σ := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec]
  change (permMatrixElem σ *ᵥ _) i = if i = σ a then -(permMatrixElem σ *ᵥ _) i
    else (permMatrixElem σ *ᵥ _) i
  simp only [permMatrixElem_mulVec, signElem_mulVec, Equiv.symm_apply_eq]

/-- A sign change is an involution. -/
theorem signElem_mul_self (a : Fin N) : signElem a * signElem a = 1 := by
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun i => ?_)
  simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec, OneMemClass.coe_one, one_mulVec]
  split <;> simp

/-- Sign changes commute. -/
theorem signElem_mul_comm (a c : Fin N) : signElem a * signElem c = signElem c * signElem a := by
  refine Subtype.ext ?_
  change signMatrix a * signMatrix c = signMatrix c * signMatrix a
  simp only [signMatrix, diagonal_mul_diagonal, mul_comm]

/-- The square of the determinant of an orthogonal matrix is one. -/
theorem det_mul_det (g : orthogonalGroup (Fin N) ℂ) : g.1.det * g.1.det = 1 := by
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 g.2)
  rwa [det_mul, det_transpose, det_one] at h

/-- Rotations have determinant one. -/
theorem det_rot (z : ℂˣ) : (rot hpq z).1.det = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (z : ℂ)
  have hw0 : w ≠ 0 := fun h => z.ne_zero (by rw [hw, h, mul_zero])
  rw [show z = Units.mk0 w hw0 * Units.mk0 w hw0 from Units.ext hw, map_mul, Submonoid.coe_mul,
    det_mul, det_mul_det]

/-- The sign change of one coordinate has determinant minus one. -/
theorem det_signElem (a : Fin N) : (signElem a).1.det = -1 := by
  change (signMatrix a).det = -1
  rw [signMatrix, det_diagonal, Finset.prod_ite_eq']
  simp

end OrthogonalGroup
