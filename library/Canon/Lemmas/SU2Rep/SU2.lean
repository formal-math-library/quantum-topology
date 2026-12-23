import Mathlib

/-!
# Elementary facts on the group `SU(2)`

Lemmas on `Matrix.specialUnitaryGroup (Fin 2) ℂ` used by the tests of `Canon.SU2Rep`: the
explicit form of its elements, Cayley–Hamilton, diagonalisation by conjugation inside the
group, classification of conjugacy classes by the trace, compactness.
-/

open Matrix Complex

namespace SU2Rep

/-- A complex `2 × 2` matrix lies in `SU(2)` iff it has the form `[[a, b], [-b̄, ā]]` with
`|a|² + |b|² = 1`. -/
theorem mem_specialUnitaryGroup_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ specialUnitaryGroup (Fin 2) ℂ ↔
      A 1 1 = starRingEnd ℂ (A 0 0) ∧ A 1 0 = -starRingEnd ℂ (A 0 1) ∧
        (normSq (A 0 0) : ℂ) + normSq (A 0 1) = 1 := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  constructor
  · rintro ⟨hu, hd⟩
    have h1 : star A = A⁻¹ := (Matrix.inv_eq_right_inv hu).symm
    rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul, adjugate_fin_two] at h1
    have e00 := congrFun (congrFun h1 0) 0
    have e01 := congrFun (congrFun h1 0) 1
    simp [star_apply] at e00 e01
    refine ⟨e00.symm, ?_, ?_⟩
    · have := congrArg (starRingEnd ℂ) e01
      simp at this
      rw [this]
    · rw [det_fin_two] at hd
      rw [← e00] at hd
      have e10 : A 1 0 = -starRingEnd ℂ (A 0 1) := by
        have := congrArg (starRingEnd ℂ) e01
        simp at this
        rw [this]
      rw [e10] at hd
      rw [← hd, ← Complex.mul_conj, ← Complex.mul_conj]
      ring
  · rintro ⟨h11, h10, hn⟩
    rw [← Complex.mul_conj, ← Complex.mul_conj] at hn
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply, h11, h10]
      all_goals first | linear_combination hn | ring1
    · rw [det_fin_two, h11, h10]
      linear_combination hn


/-- The element of `SU(2)` with first row `(a, b)`. -/
def su2Mk (a b : ℂ) (h : (normSq a : ℂ) + normSq b = 1) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![a, b; -starRingEnd ℂ b, starRingEnd ℂ a], by
    rw [mem_specialUnitaryGroup_fin_two_iff]; simpa using h⟩

/-- Two elements of `SU(2)` with the same first row are equal. -/
theorem su2_ext {A B : specialUnitaryGroup (Fin 2) ℂ} (h0 : A.1 0 0 = B.1 0 0)
    (h1 : A.1 0 1 = B.1 0 1) : A = B := by
  obtain ⟨a11, a10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  obtain ⟨b11, b10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff B.1).1 B.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, a11, a10, b11, b10]

/-- The trace of an element of `SU(2)` is twice the real part of its upper left entry. -/
theorem trace_su2 (A : specialUnitaryGroup (Fin 2) ℂ) :
    Matrix.trace A.1 = ((2 * (A.1 0 0).re : ℝ) : ℂ) := by
  obtain ⟨a11, -, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  rw [trace_fin_two, a11, Complex.add_conj]

/-- The inverse in `SU(2)` is the conjugate transpose. -/
theorem coe_inv_su2 (A : specialUnitaryGroup (Fin 2) ℂ) : (A⁻¹).1 = star A.1 := rfl

/-- The diagonal element `diag(z, conj z)` of `SU(2)`, for `z` of modulus one. -/
def su2Diag (z : ℂ) (hz : normSq z = 1) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk z 0 (by simp [hz])

/-- The upper left entry of an element of `SU(2)` has modulus at most one. -/
theorem normSq_apply_zero_zero_le (A : specialUnitaryGroup (Fin 2) ℂ) : normSq (A.1 0 0) ≤ 1 := by
  obtain ⟨-, -, h⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  have h' : normSq (A.1 0 0) + normSq (A.1 0 1) = 1 := by exact_mod_cast h
  linarith [normSq_nonneg (A.1 0 1)]

/-- The real part of the upper left entry of an element of `SU(2)` (half its trace) lies in
`[-1, 1]`. -/
theorem re_sq_le_one (A : specialUnitaryGroup (Fin 2) ℂ) : (A.1 0 0).re ^ 2 ≤ 1 := by
  have := normSq_apply_zero_zero_le A
  rw [normSq_apply] at this
  nlinarith [mul_self_nonneg (A.1 0 0).im]

/-- Cayley–Hamilton for `SU(2)`: `A² - (tr A) A + 1 = 0`, in the form used below. -/
theorem su2_mul_self (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 * A.1 = ((2 * (A.1 0 0).re : ℝ) : ℂ) • A.1 - 1 := by
  obtain ⟨a11, a10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
  rw [← Complex.mul_conj, ← Complex.mul_conj] at hn
  have h2 : ((2 * (A.1 0 0).re : ℝ) : ℂ) = A.1 0 0 + starRingEnd ℂ (A.1 0 0) := by
    rw [Complex.add_conj]
  rw [h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a11, a10]
  all_goals first | linear_combination hn | linear_combination -hn | ring1


/-- The point `t + i √(1 - t²)` of the upper unit half circle with real part `t = Re A₀₀`. -/
noncomputable def upperEigenvalue (A : specialUnitaryGroup (Fin 2) ℂ) : ℂ :=
  ⟨(A.1 0 0).re, Real.sqrt (1 - (A.1 0 0).re ^ 2)⟩

/-- The upper eigenvalue has modulus one. -/
theorem normSq_upperEigenvalue (A : specialUnitaryGroup (Fin 2) ℂ) :
    normSq (upperEigenvalue A) = 1 := by
  rw [normSq_apply]
  show (A.1 0 0).re * (A.1 0 0).re + Real.sqrt (1 - (A.1 0 0).re ^ 2) * Real.sqrt (1 - (A.1 0 0).re ^ 2) = 1
  rw [Real.mul_self_sqrt (by linarith [re_sq_le_one A])]
  ring

/-- The upper eigenvalue of an element of `SU(2)` is an eigenvalue: it has a non-zero
eigenvector. -/
theorem exists_eigenvector (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.1 *ᵥ v = upperEigenvalue A • v := by
  set z := upperEigenvalue A with hz
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, normSq_upperEigenvalue]; simp
  have hadd : z + starRingEnd ℂ z = ((2 * (A.1 0 0).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]; rfl
  set N : Matrix (Fin 2) (Fin 2) ℂ := A.1 - starRingEnd ℂ z • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hN
  have hAN : A.1 * N = z • N := by
    rw [hN, mul_sub, su2_mul_self, ← hadd]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, hzz, add_smul, one_smul]
    abel
  by_cases h0 : N = 0
  · have hA : A.1 = starRingEnd ℂ z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.1 h0
    obtain ⟨a11, -, -⟩ := (mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
    have e00 : A.1 0 0 = starRingEnd ℂ z := by rw [hA]; simp
    have e11 : A.1 1 1 = starRingEnd ℂ z := by rw [hA]; simp
    have hzreal : starRingEnd ℂ z = z := by
      rw [e00] at a11; rw [e11] at a11; simpa using a11
    refine ⟨![1, 0], ?_, ?_⟩
    · intro h; simpa using congrFun h 0
    · rw [hA, hzreal]; simp
  · obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (by ext i j; simpa using hcon i j)
    refine ⟨fun k => N k j, ?_, ?_⟩
    · intro h; exact hij (congrFun h i)
    · ext k
      have := congrFun (congrFun hAN k) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this


/-- Every element of `SU(2)` is conjugate to the diagonal matrix of its upper eigenvalue. -/
theorem exists_conj_eq_su2Diag (A : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ,
      g * A * g⁻¹ = su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A) := by
  obtain ⟨v, hv, hAv⟩ := exists_eigenvector A
  set z := upperEigenvalue A with hz
  -- normalise the eigenvector
  set r : ℝ := Real.sqrt (normSq (v 0) + normSq (v 1)) with hr
  have hpos : 0 < normSq (v 0) + normSq (v 1) := by
    by_contra hcon
    have h0 : normSq (v 0) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
    have h1 : normSq (v 1) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
    apply hv
    ext k
    fin_cases k
    · simpa using normSq_eq_zero.1 h0
    · simpa using normSq_eq_zero.1 h1
  have hrpos : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r * r = normSq (v 0) + normSq (v 1) := Real.mul_self_sqrt hpos.le
  set u0 : ℂ := v 0 / r with hu0
  set u1 : ℂ := v 1 / r with hu1
  have hunit : (normSq u0 : ℂ) + normSq (-starRingEnd ℂ u1) = 1 := by
    rw [hu0, hu1]
    simp only [normSq_neg, normSq_conj, normSq_div, normSq_ofReal]
    norm_cast
    rw [← add_div, hr2, div_self hpos.ne']
  set h : specialUnitaryGroup (Fin 2) ℂ := su2Mk u0 (-starRingEnd ℂ u1) hunit with hh
  have hAu0 : A.1 0 0 * u0 + A.1 0 1 * u1 = z * u0 := by
    have := congrFun hAv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at this
    rw [hu0, hu1, mul_div_assoc', mul_div_assoc', ← add_div, this, mul_div_assoc]
  have hAu1 : A.1 1 0 * u0 + A.1 1 1 * u1 = z * u1 := by
    have := congrFun hAv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at this
    rw [hu0, hu1, mul_div_assoc', mul_div_assoc', ← add_div, this, mul_div_assoc]
  have hunit' : u0 * starRingEnd ℂ u0 + u1 * starRingEnd ℂ u1 = 1 := by
    have := hunit
    rw [normSq_neg, normSq_conj, ← Complex.mul_conj, ← Complex.mul_conj] at this
    exact this
  refine ⟨h⁻¹, ?_⟩
  rw [inv_inv]
  have key0 : (h⁻¹ * A * h).1 0 0 = z := by
    show (star h.1 * A.1 * h.1) 0 0 = z
    simp only [hh, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    simp
    linear_combination (starRingEnd ℂ u0) * hAu0 + (starRingEnd ℂ u1) * hAu1 + z * hunit'
  have key1 : (h⁻¹ * A * h).1 1 0 = 0 := by
    show (star h.1 * A.1 * h.1) 1 0 = 0
    simp only [hh, su2Mk, Matrix.mul_apply, Fin.sum_univ_two, star_apply]
    simp
    linear_combination (-u1) * hAu0 + u0 * hAu1
  obtain ⟨-, m10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (h⁻¹ * A * h).1).1 (h⁻¹ * A * h).2
  apply su2_ext
  · rw [key0]; simp [su2Diag, su2Mk, hz]
  · rw [key1] at m10
    have : (h⁻¹ * A * h).1 0 1 = 0 := by
      have h2 := congrArg (starRingEnd ℂ) m10
      simpa using h2.symm
    rw [this]; simp [su2Diag, su2Mk]

/-- The product `g⁻¹ * g` in `SU(2)`, read in matrices. -/
theorem coe_inv_mul_self (g : specialUnitaryGroup (Fin 2) ℂ) : (g⁻¹).1 * g.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel g)

/-- Conjugation in `SU(2)` does not change the trace. -/
theorem trace_conj (g A : specialUnitaryGroup (Fin 2) ℂ) :
    Matrix.trace (g * A * g⁻¹).1 = Matrix.trace A.1 := by
  show Matrix.trace (g.1 * A.1 * (g⁻¹).1) = Matrix.trace A.1
  rw [Matrix.trace_mul_comm, ← mul_assoc, coe_inv_mul_self, one_mul]

/-- Conjugation in `SU(2)` does not change the real part of the upper left entry. -/
theorem re_apply_zero_zero_conj (g A : specialUnitaryGroup (Fin 2) ℂ) :
    ((g * A * g⁻¹).1 0 0).re = (A.1 0 0).re := by
  have h := trace_conj g A
  rw [trace_su2, trace_su2] at h
  have := Complex.ofReal_injective h
  linarith

/-- The upper eigenvalue depends only on the real part of the upper left entry. -/
theorem upperEigenvalue_congr {A B : specialUnitaryGroup (Fin 2) ℂ}
    (h : (A.1 0 0).re = (B.1 0 0).re) : upperEigenvalue A = upperEigenvalue B := by
  unfold upperEigenvalue
  rw [h]

/-- Two elements of `SU(2)` are conjugate in `SU(2)` iff their upper left entries have the same
real part. -/
theorem isConj_iff_re_eq (A B : specialUnitaryGroup (Fin 2) ℂ) :
    IsConj A B ↔ (A.1 0 0).re = (B.1 0 0).re := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact (re_apply_zero_zero_conj g A).symm
  · intro h
    obtain ⟨g, hg⟩ := exists_conj_eq_su2Diag A
    obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag B
    have hd : su2Diag (upperEigenvalue A) (normSq_upperEigenvalue A) =
        su2Diag (upperEigenvalue B) (normSq_upperEigenvalue B) := by
      apply su2_ext <;> simp [su2Diag, su2Mk, upperEigenvalue_congr h]
    refine ⟨k⁻¹ * g, ?_⟩
    have : B = k⁻¹ * (k * B * k⁻¹) * k := by group
    rw [this, hk, ← hd, ← hg]
    group

/-- Two elements of `SU(2)` are conjugate in `SU(2)` iff they have the same trace. -/
theorem isConj_iff_trace_eq (A B : specialUnitaryGroup (Fin 2) ℂ) :
    IsConj A B ↔ Matrix.trace A.1 = Matrix.trace B.1 := by
  rw [isConj_iff_re_eq, trace_su2, trace_su2]
  constructor
  · intro h; rw [h]
  · intro h
    have := Complex.ofReal_injective h
    linarith

/-- `SU(2)` is a closed subset of the space of matrices. -/
theorem isClosed_su2 :
    IsClosed (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {A | A * star A = 1} ∩ {A | A.det = 1} := by
    ext A
    simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  rw [h]
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
  · exact continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  · exact continuous_id.matrix_det

/-- `SU(2)` is a compact subset of the space of matrices. -/
theorem isCompact_su2 :
    IsCompact (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset isClosed_su2 ?_
  intro A hA
  obtain ⟨a11, a10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff A).1 hA
  have hn' : normSq (A 0 0) + normSq (A 0 1) = 1 := by exact_mod_cast hn
  have h00 : ‖A 0 0‖ ≤ 1 := by
    rw [Complex.norm_def, Real.sqrt_le_one]
    linarith [normSq_nonneg (A 0 1)]
  have h01 : ‖A 0 1‖ ≤ 1 := by
    rw [Complex.norm_def, Real.sqrt_le_one]
    linarith [normSq_nonneg (A 0 0)]
  intro i _ j _
  rw [mem_closedBall_zero_iff]
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · show ‖A 1 0‖ ≤ 1
    rw [a10, norm_neg, RCLike.norm_conj]; exact h01
  · show ‖A 1 1‖ ≤ 1
    rw [a11, RCLike.norm_conj]; exact h00

/-- `SU(2)` is compact. -/
theorem compactSpace_su2 : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_su2

/-- Inversion is continuous on `SU(2)`. -/
theorem continuous_inv_su2 :
    Continuous fun g : specialUnitaryGroup (Fin 2) ℂ => g⁻¹ := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.matrix_conjTranspose

end SU2Rep
