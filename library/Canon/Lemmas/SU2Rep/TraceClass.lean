/-
A crossed homomorphism at an irreducible representation along which no trace function varies is
principal.
-/
import Canon.Lemmas.SU2Rep.RelatorSubmersion

/-!
# Trace functions detect the class of a crossed homomorphism

Let `ρ` be a representation of a group `Γ` in `SU(2)` and `u` a crossed homomorphism of `Γ` into
`su(2)` twisted by `Ad ρ`.  The number `Re tr (u γ * ρ γ)` is the derivative of the trace function
of `γ` in the direction `u`.  It vanishes for principal crossed homomorphisms, because the trace
functions are constant on conjugacy classes.  The main result is the converse at an irreducible
representation: if `ρ γ₀` and `ρ δ₀` do not commute and `Re tr (u γ * ρ γ) = 0` for every `γ`,
then `u` is principal.

The proof removes from `u` a principal crossed homomorphism so that the difference vanishes at
`γ₀` and at `δ₀`, using the trace functions of `γ₀`, `δ₀` and `γ₀ δ₀`; then, for every `γ`, the
trace functions of `γ`, `γ γ₀`, `γ δ₀` and `γ γ₀ δ₀` show that the difference vanishes at `γ`,
because `1`, `ρ γ₀`, `ρ δ₀` and `ρ (γ₀ δ₀)` span the quaternions.

## Main results

* `SU2Rep.eq_zero_of_re_trace_mul_eq_zero`: a matrix `D` of `su(2)` with
  `Re tr (D C Y) = 0` for `Y = 1, A, B, A B` vanishes, when `A`, `B` do not commute.
* `SU2Rep.mem_coboundaries_of_re_trace_eq_zero`: the main result.
-/

open Matrix

namespace SU2Rep

/-- The trace form of two real quaternions, written as matrices. -/
theorem re_trace_quat_mul (p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ) :
    (((p₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat p₁ p₂ p₃) *
      (q₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat q₁ q₂ q₃)).trace).re =
      2 * (p₀ * q₀ - (p₁ * q₁ + p₂ * q₂ + p₃ * q₃)) := by
  simp [su2Mat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The product of a matrix of `su(2)` and a matrix of `SU(2)` is a real quaternion. -/
theorem exists_mul_eq_smul_one_add_su2Mat {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D ∈ su2)
    (C : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ q₀ q₁ q₂ q₃ : ℝ, D * C.1 = q₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat q₁ q₂ q₃ := by
  obtain ⟨d₁, d₂, d₃, rfl⟩ := mem_su2_iff_exists.mp hD
  refine ⟨-(d₁ * su2Coord C.1 0 + d₂ * su2Coord C.1 1 + d₃ * su2Coord C.1 2),
    (C.1 0 0).re * d₁ + (d₂ * su2Coord C.1 2 - d₃ * su2Coord C.1 1),
    (C.1 0 0).re * d₂ + (d₃ * su2Coord C.1 0 - d₁ * su2Coord C.1 2),
    (C.1 0 0).re * d₃ + (d₁ * su2Coord C.1 1 - d₂ * su2Coord C.1 0), ?_⟩
  conv_lhs => rw [coe_eq_smul_one_add C]
  rw [mul_add, mul_smul_comm, mul_one, su2Mat_mul, smul_su2Mat, ← su2Mat_add]
  abel

/-- A matrix `D` of `su(2)` vanishes as soon as `D C`, `D C A`, `D C B` and `D C A B` have traces
with real part zero, for `C`, `A`, `B` in `SU(2)` such that `A` and `B` do not commute: the
matrices `1`, `A`, `B`, `A B` span the quaternions. -/
theorem eq_zero_of_re_trace_mul_eq_zero {A B : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * B ≠ B * A) {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D ∈ su2)
    (C : specialUnitaryGroup (Fin 2) ℂ) (h1 : ((D * C.1).trace).re = 0)
    (hA : ((D * C.1 * A.1).trace).re = 0) (hB : ((D * C.1 * B.1).trace).re = 0)
    (hAB : ((D * C.1 * (A * B).1).trace).re = 0) : D = 0 := by
  obtain ⟨q₀, q₁, q₂, q₃, hQ⟩ := exists_mul_eq_smul_one_add_su2Mat hD C
  have hn := cross_sq_pos h
  rw [hQ] at h1 hA hB hAB
  have e1 : ((q₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat q₁ q₂ q₃).trace).re = 2 * q₀ := by
    simp [su2Mat, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [e1] at h1
  have hq₀ : q₀ = 0 := by linarith
  conv at hA => rw [coe_eq_smul_one_add A, re_trace_quat_mul]
  conv at hB => rw [coe_eq_smul_one_add B, re_trace_quat_mul]
  conv at hAB => rw [coe_eq_smul_one_add (A * B), re_trace_quat_mul, su2Coord_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hAB
  rw [hq₀] at hA hB hAB
  set a₀ := su2Coord A.1 0
  set a₁ := su2Coord A.1 1
  set a₂ := su2Coord A.1 2
  set b₀ := su2Coord B.1 0
  set b₁ := su2Coord B.1 1
  set b₂ := su2Coord B.1 2
  set N := (a₁ * b₂ - a₂ * b₁) ^ 2 + (a₂ * b₀ - a₀ * b₂) ^ 2 + (a₀ * b₁ - a₁ * b₀) ^ 2 with hN
  have hqa : q₁ * a₀ + q₂ * a₁ + q₃ * a₂ = 0 := by linarith
  have hqb : q₁ * b₀ + q₂ * b₁ + q₃ * b₂ = 0 := by linarith
  have hqn : q₁ * (a₁ * b₂ - a₂ * b₁) + q₂ * (a₂ * b₀ - a₀ * b₂) + q₃ * (a₀ * b₁ - a₁ * b₀)
      = 0 := by
    linear_combination (-(1 : ℝ) / 2) * hAB - (A.1 0 0).re * hqb - (B.1 0 0).re * hqa
  have k1 : q₁ * N = 0 := by
    rw [hN]
    linear_combination (b₁ * (a₀ * b₁ - a₁ * b₀) - b₂ * (a₂ * b₀ - a₀ * b₂)) * hqa +
      ((a₂ * b₀ - a₀ * b₂) * a₂ - (a₀ * b₁ - a₁ * b₀) * a₁) * hqb + (a₁ * b₂ - a₂ * b₁) * hqn
  have k2 : q₂ * N = 0 := by
    rw [hN]
    linear_combination (b₂ * (a₁ * b₂ - a₂ * b₁) - b₀ * (a₀ * b₁ - a₁ * b₀)) * hqa +
      ((a₀ * b₁ - a₁ * b₀) * a₀ - (a₁ * b₂ - a₂ * b₁) * a₂) * hqb + (a₂ * b₀ - a₀ * b₂) * hqn
  have k3 : q₃ * N = 0 := by
    rw [hN]
    linear_combination (b₀ * (a₂ * b₀ - a₀ * b₂) - b₁ * (a₁ * b₂ - a₂ * b₁)) * hqa +
      ((a₁ * b₂ - a₂ * b₁) * a₁ - (a₂ * b₀ - a₀ * b₂) * a₀) * hqb + (a₀ * b₁ - a₁ * b₀) * hqn
  have hN0 : N ≠ 0 := hn.ne'
  have z1 : q₁ = 0 := (mul_eq_zero.1 k1).resolve_right hN0
  have z2 : q₂ = 0 := (mul_eq_zero.1 k2).resolve_right hN0
  have z3 : q₃ = 0 := (mul_eq_zero.1 k3).resolve_right hN0
  have hDC : D * C.1 = 0 := by
    rw [hQ, hq₀, z1, z2, z3, zero_smul, zero_add]
    exact (su2Mat_eq_zero_iff).2 ⟨rfl, rfl, rfl⟩
  have hC : C.1 * (C⁻¹).1 = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  calc D = D * (C.1 * (C⁻¹).1) := by rw [hC, mul_one]
    _ = D * C.1 * (C⁻¹).1 := by rw [mul_assoc]
    _ = 0 := by rw [hDC, zero_mul]

/-- The commutator of two real quaternions, written as matrices, is the matrix of `su(2)` whose
coordinate vector is twice the cross product of the coordinate vectors. -/
theorem quat_mul_sub_quat_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a₁ a₂ a₃) *
        (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat b₁ b₂ b₃) -
      (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat b₁ b₂ b₃) *
        (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a₁ a₂ a₃) =
      su2Mat (2 * (a₂ * b₃ - a₃ * b₂)) (2 * (a₃ * b₁ - a₁ * b₃)) (2 * (a₁ * b₂ - a₂ * b₁)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring

/-- The trace form of a matrix of `su(2)` against the commutator of two real quaternions is the
triple product of the coordinate vectors. -/
theorem re_trace_su2Mat_mul_commutator (k₁ k₂ k₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    ((su2Mat k₁ k₂ k₃ *
      ((a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a₁ a₂ a₃) *
          (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat b₁ b₂ b₃) -
        (b₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat b₁ b₂ b₃) *
          (a₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a₁ a₂ a₃))).trace).re =
      -4 * (k₁ * (a₂ * b₃ - a₃ * b₂) + k₂ * (a₃ * b₁ - a₁ * b₃) + k₃ * (a₁ * b₂ - a₂ * b₁)) := by
  rw [quat_mul_sub_quat_mul, re_trace_su2Mat_mul]
  ring

/-- A matrix of `su(2)` orthogonal to the commutator of two matrices `A`, `B` of `SU(2)` that do
not commute is a combination of the `su(2)`-parts of `A` and `B`. -/
theorem exists_eq_smul_vecPart_add_smul_vecPart {A B : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * B ≠ B * A) {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : K ∈ su2)
    (hKAB : ((K * (A.1 * B.1 - B.1 * A.1)).trace).re = 0) :
    ∃ s t : ℝ, K = s • vecPart A.1 + t • vecPart B.1 := by
  obtain ⟨k₁, k₂, k₃, rfl⟩ := mem_su2_iff_exists.mp hK
  have hn := cross_sq_pos h
  conv at hKAB => rw [coe_eq_smul_one_add A, coe_eq_smul_one_add B,
    re_trace_su2Mat_mul_commutator]
  have hvA : vecPart A.1 = su2Mat (su2Coord A.1 0) (su2Coord A.1 1) (su2Coord A.1 2) := rfl
  have hvB : vecPart B.1 = su2Mat (su2Coord B.1 0) (su2Coord B.1 1) (su2Coord B.1 2) := rfl
  rw [hvA, hvB]
  set a₀ := su2Coord A.1 0
  set a₁ := su2Coord A.1 1
  set a₂ := su2Coord A.1 2
  set b₀ := su2Coord B.1 0
  set b₁ := su2Coord B.1 1
  set b₂ := su2Coord B.1 2
  set N := (a₁ * b₂ - a₂ * b₁) ^ 2 + (a₂ * b₀ - a₀ * b₂) ^ 2 + (a₀ * b₁ - a₁ * b₀) ^ 2 with hN
  have hN0 : N ≠ 0 := hn.ne'
  have hkn : k₁ * (a₁ * b₂ - a₂ * b₁) + k₂ * (a₂ * b₀ - a₀ * b₂) + k₃ * (a₀ * b₁ - a₁ * b₀)
      = 0 := by linarith
  -- the coefficients: the pairings of `k` with `b × n` and with `n × a`, divided by `|n|²`
  refine ⟨(k₁ * (b₁ * (a₀ * b₁ - a₁ * b₀) - b₂ * (a₂ * b₀ - a₀ * b₂)) +
      k₂ * (b₂ * (a₁ * b₂ - a₂ * b₁) - b₀ * (a₀ * b₁ - a₁ * b₀)) +
      k₃ * (b₀ * (a₂ * b₀ - a₀ * b₂) - b₁ * (a₁ * b₂ - a₂ * b₁))) / N,
    (k₁ * ((a₂ * b₀ - a₀ * b₂) * a₂ - (a₀ * b₁ - a₁ * b₀) * a₁) +
      k₂ * ((a₀ * b₁ - a₁ * b₀) * a₀ - (a₁ * b₂ - a₂ * b₁) * a₂) +
      k₃ * ((a₁ * b₂ - a₂ * b₁) * a₁ - (a₂ * b₀ - a₀ * b₂) * a₀)) / N, ?_⟩
  rw [smul_su2Mat, smul_su2Mat, su2Mat_add]
  have e1 : k₁ = (k₁ * (b₁ * (a₀ * b₁ - a₁ * b₀) - b₂ * (a₂ * b₀ - a₀ * b₂)) +
      k₂ * (b₂ * (a₁ * b₂ - a₂ * b₁) - b₀ * (a₀ * b₁ - a₁ * b₀)) +
      k₃ * (b₀ * (a₂ * b₀ - a₀ * b₂) - b₁ * (a₁ * b₂ - a₂ * b₁))) / N * a₀ +
    (k₁ * ((a₂ * b₀ - a₀ * b₂) * a₂ - (a₀ * b₁ - a₁ * b₀) * a₁) +
      k₂ * ((a₀ * b₁ - a₁ * b₀) * a₀ - (a₁ * b₂ - a₂ * b₁) * a₂) +
      k₃ * ((a₁ * b₂ - a₂ * b₁) * a₁ - (a₂ * b₀ - a₀ * b₂) * a₀)) / N * b₀ := by
    field_simp
    rw [hN]
    linear_combination (a₁ * b₂ - a₂ * b₁) * hkn
  have e2 : k₂ = (k₁ * (b₁ * (a₀ * b₁ - a₁ * b₀) - b₂ * (a₂ * b₀ - a₀ * b₂)) +
      k₂ * (b₂ * (a₁ * b₂ - a₂ * b₁) - b₀ * (a₀ * b₁ - a₁ * b₀)) +
      k₃ * (b₀ * (a₂ * b₀ - a₀ * b₂) - b₁ * (a₁ * b₂ - a₂ * b₁))) / N * a₁ +
    (k₁ * ((a₂ * b₀ - a₀ * b₂) * a₂ - (a₀ * b₁ - a₁ * b₀) * a₁) +
      k₂ * ((a₀ * b₁ - a₁ * b₀) * a₀ - (a₁ * b₂ - a₂ * b₁) * a₂) +
      k₃ * ((a₁ * b₂ - a₂ * b₁) * a₁ - (a₂ * b₀ - a₀ * b₂) * a₀)) / N * b₁ := by
    field_simp
    rw [hN]
    linear_combination (a₂ * b₀ - a₀ * b₂) * hkn
  have e3 : k₃ = (k₁ * (b₁ * (a₀ * b₁ - a₁ * b₀) - b₂ * (a₂ * b₀ - a₀ * b₂)) +
      k₂ * (b₂ * (a₁ * b₂ - a₂ * b₁) - b₀ * (a₀ * b₁ - a₁ * b₀)) +
      k₃ * (b₀ * (a₂ * b₀ - a₀ * b₂) - b₁ * (a₁ * b₂ - a₂ * b₁))) / N * a₂ +
    (k₁ * ((a₂ * b₀ - a₀ * b₂) * a₂ - (a₀ * b₁ - a₁ * b₀) * a₁) +
      k₂ * ((a₀ * b₁ - a₁ * b₀) * a₀ - (a₁ * b₂ - a₂ * b₁) * a₂) +
      k₃ * ((a₁ * b₂ - a₂ * b₁) * a₁ - (a₂ * b₀ - a₀ * b₂) * a₀)) / N * b₂ := by
    field_simp
    rw [hN]
    linear_combination (a₀ * b₁ - a₁ * b₀) * hkn
  rw [← e1, ← e2, ← e3]

variable {Γ : Type*} [Group Γ] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A matrix `U` of `su(2)` with `Re tr (U A) = 0`, for a matrix `A` of `SU(2)` that is not
central, is of the form `A K A⁻¹ - K` with `K` in `su(2)`. -/
theorem exists_eq_conj_sub_of_re_trace_eq_zero (A : specialUnitaryGroup (Fin 2) ℂ)
    (hA : vecPart A.1 ≠ 0) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ su2)
    (h : ((U * A.1).trace).re = 0) : ∃ K ∈ su2, U = A.1 * K * (A⁻¹).1 - K := by
  obtain ⟨c, K, hK, hUK⟩ := exists_eq_smul_vecPart_add_conj_sub A hA hU
  refine ⟨K, hK, ?_⟩
  have e : vecPart A.1 * A.1 =
      ((A.1 0 0).re : ℝ) • vecPart A.1 + vecPart A.1 * vecPart A.1 := by
    calc vecPart A.1 * A.1
        = vecPart A.1 * (((A.1 0 0).re : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + vecPart A.1) := by
          rw [← eq_smul_one_add_vecPart A]
      _ = _ := by rw [mul_add, mul_smul_comm, mul_one]
  have htr : (vecPart A.1).trace = 0 := (mem_su2_iff.1 (vecPart_mem A.1)).2
  have hc : c = 0 := by
    rw [hUK, add_mul, trace_add, Complex.add_re, trace_conj_sub_mul_eq_zero A rfl K,
      Complex.zero_re, add_zero, smul_mul_assoc, trace_smul, e, trace_add, trace_smul, htr,
      smul_zero, zero_add] at h
    have h2 : c * ((vecPart A.1 * vecPart A.1).trace).re = 0 := by
      simpa using h
    exact (mul_eq_zero.1 h2).resolve_right (re_trace_mul_self_ne_zero (vecPart_mem A.1) hA)
  rw [hUK, hc, zero_smul, zero_add]

/-- The `su(2)`-part of a matrix of `SU(2)` is fixed by conjugation with this matrix. -/
theorem conj_vecPart_self (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 * vecPart A.1 * (A⁻¹).1 = vecPart A.1 :=
  (conj_eq_iff A _).2 ((commute_iff_commute_vecPart A (vecPart A.1)).mpr rfl)

/-- The `su(2)`-part of a matrix of `SU(2)` whose image does not commute with another is not
zero. -/
theorem vecPart_ne_zero_of_not_commute {A B : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * B ≠ B * A) : vecPart A.1 ≠ 0 := by
  intro h0
  apply h
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  rcases (vecPart_eq_zero_iff A).1 h0 with h1 | h1 <;> simp [h1]

/-- **Trace functions detect the class of a crossed homomorphism.**  Let `ρ` be a representation
in `SU(2)` such that `ρ γ₀` and `ρ δ₀` do not commute, and let `u` be a crossed homomorphism
twisted by `Ad ρ` with `Re tr (u γ * ρ γ) = 0` for every `γ`: no trace function varies in the
direction `u`.  Then `u` is principal. -/
theorem mem_coboundaries_of_re_trace_eq_zero {γ₀ δ₀ : Γ} (h : ρ γ₀ * ρ δ₀ ≠ ρ δ₀ * ρ γ₀)
    {u : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ)
    (htr : ∀ γ, ((u γ * (ρ γ).1).trace).re = 0) : u ∈ coboundaries ρ := by
  obtain ⟨hu1, hu2⟩ := (mem_cocycles_iff ρ).1 hu
  have hA : vecPart (ρ γ₀).1 ≠ 0 := vecPart_ne_zero_of_not_commute h
  have hB : vecPart (ρ δ₀).1 ≠ 0 := vecPart_ne_zero_of_not_commute (Ne.symm h)
  have hinv : ∀ γ : Γ, ((ρ γ)⁻¹).1 * (ρ γ).1 = 1 := fun γ => coe_inv_mul_self _
  -- first stage: a principal crossed homomorphism with the same value at `γ₀`
  obtain ⟨K₁, hK₁, hU⟩ := exists_eq_conj_sub_of_re_trace_eq_zero (ρ γ₀) hA (hu1 γ₀) (htr γ₀)
  -- the value at `δ₀` of the difference
  have hVmem : u δ₀ - ((ρ δ₀).1 * K₁ * ((ρ δ₀)⁻¹).1 - K₁) ∈ su2 :=
    su2.sub_mem (hu1 δ₀) (su2.sub_mem (conj_mem_su2 _ hK₁) hK₁)
  have hVtr : (((u δ₀ - ((ρ δ₀).1 * K₁ * ((ρ δ₀)⁻¹).1 - K₁)) * (ρ δ₀).1).trace).re = 0 := by
    rw [sub_mul, trace_sub, Complex.sub_re, htr δ₀, trace_conj_sub_mul_eq_zero (ρ δ₀) rfl K₁]
    simp
  obtain ⟨K₂, hK₂, hV⟩ := exists_eq_conj_sub_of_re_trace_eq_zero (ρ δ₀) hB hVmem hVtr
  -- the trace function of `γ₀ δ₀` shows that `K₂` is orthogonal to the commutator
  have hKAB : ((K₂ * ((ρ γ₀).1 * (ρ δ₀).1 - (ρ δ₀).1 * (ρ γ₀).1)).trace).re = 0 := by
    have h1 := htr (γ₀ * δ₀)
    have h2 : ((((ρ (γ₀ * δ₀)).1 * K₁ * ((ρ (γ₀ * δ₀))⁻¹).1 - K₁) * (ρ (γ₀ * δ₀)).1).trace) = 0 :=
      trace_conj_sub_mul_eq_zero (ρ (γ₀ * δ₀)) rfl K₁
    have h3 : u (γ₀ * δ₀) = ((ρ (γ₀ * δ₀)).1 * K₁ * ((ρ (γ₀ * δ₀))⁻¹).1 - K₁) +
        (ρ γ₀).1 * ((ρ δ₀).1 * K₂ * ((ρ δ₀)⁻¹).1 - K₂) * ((ρ γ₀)⁻¹).1 := by
      rw [hu2 γ₀ δ₀, coboundary_mul ρ K₁ γ₀ δ₀, ← hV, hU]
      simp only [mul_sub, sub_mul]
      abel
    rw [h3, add_mul, trace_add, h2, zero_add, map_mul, Submonoid.coe_mul] at h1
    have h4 : (ρ γ₀).1 * ((ρ δ₀).1 * K₂ * ((ρ δ₀)⁻¹).1 - K₂) * ((ρ γ₀)⁻¹).1 *
        ((ρ γ₀).1 * (ρ δ₀).1) = (ρ γ₀).1 * ((ρ δ₀).1 * K₂ - K₂ * (ρ δ₀).1) := by
      calc (ρ γ₀).1 * ((ρ δ₀).1 * K₂ * ((ρ δ₀)⁻¹).1 - K₂) * ((ρ γ₀)⁻¹).1 *
            ((ρ γ₀).1 * (ρ δ₀).1)
          = (ρ γ₀).1 * ((ρ δ₀).1 * K₂ * ((ρ δ₀)⁻¹).1 - K₂) * (((ρ γ₀)⁻¹).1 * (ρ γ₀).1) *
            (ρ δ₀).1 := by simp only [mul_assoc]
        _ = (ρ γ₀).1 * ((ρ δ₀).1 * K₂ * (((ρ δ₀)⁻¹).1 * (ρ δ₀).1) - K₂ * (ρ δ₀).1) := by
          rw [hinv, mul_one]
          simp only [mul_assoc, mul_sub, sub_mul]
        _ = _ := by rw [hinv, mul_one]
    rw [h4] at h1
    have h5 : ((ρ γ₀).1 * ((ρ δ₀).1 * K₂ - K₂ * (ρ δ₀).1)).trace =
        (K₂ * ((ρ γ₀).1 * (ρ δ₀).1 - (ρ δ₀).1 * (ρ γ₀).1)).trace := by
      rw [mul_sub, mul_sub, trace_sub, trace_sub]
      congr 1
      · rw [← mul_assoc, Matrix.trace_mul_comm]
      · rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, Matrix.trace_mul_comm]
    rw [h5] at h1
    exact h1
  obtain ⟨s, t, hst⟩ := exists_eq_smul_vecPart_add_smul_vecPart h hK₂ hKAB
  -- the principal crossed homomorphism of `K = K₁ + s α`
  set K := K₁ + s • vecPart (ρ γ₀).1 with hKdef
  have hK : K ∈ su2 := su2.add_mem hK₁ (su2.smul_mem _ (vecPart_mem _))
  set u₂ : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun γ => u γ - ((ρ γ).1 * K * ((ρ γ)⁻¹).1 - K)
    with hu₂
  have hcob : (fun γ : Γ => (ρ γ).1 * K * ((ρ γ)⁻¹).1 - K) ∈ coboundaries ρ :=
    (mem_coboundaries_iff ρ).2 ⟨K, hK, rfl⟩
  have hu₂c : u₂ ∈ cocycles ρ := (cocycles ρ).sub_mem hu (coboundaries_le_cocycles ρ hcob)
  obtain ⟨hu₂1, hu₂2⟩ := (mem_cocycles_iff ρ).1 hu₂c
  have htr₂ : ∀ γ, ((u₂ γ * (ρ γ).1).trace).re = 0 := by
    intro γ
    rw [hu₂]
    simp only
    rw [sub_mul, trace_sub, Complex.sub_re, htr γ, trace_conj_sub_mul_eq_zero (ρ γ) rfl K]
    simp
  have hγ₀ : u₂ γ₀ = 0 := by
    rw [hu₂]
    simp only
    rw [hKdef, hU, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, conj_vecPart_self]
    abel
  have hδ₀ : u₂ δ₀ = 0 := by
    have e1 : u δ₀ = ((ρ δ₀).1 * K₁ * ((ρ δ₀)⁻¹).1 - K₁) +
        ((ρ δ₀).1 * K₂ * ((ρ δ₀)⁻¹).1 - K₂) := by
      rw [← hV]
      abel
    rw [hu₂]
    simp only
    rw [e1, hKdef, hst]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, conj_vecPart_self]
    abel
  have hγδ : u₂ (γ₀ * δ₀) = 0 := by
    rw [hu₂2, hγ₀, hδ₀]
    simp
  -- the difference vanishes everywhere
  have hzero : ∀ γ, u₂ γ = 0 := by
    intro γ
    have key : ∀ w : Γ, u₂ w = 0 → ((u₂ γ * (ρ γ).1 * (ρ w).1).trace).re = 0 := by
      intro w hw
      have h1 := htr₂ (γ * w)
      rw [hu₂2, hw, mul_zero, zero_mul, add_zero, map_mul, Submonoid.coe_mul, ← mul_assoc] at h1
      exact h1
    refine eq_zero_of_re_trace_mul_eq_zero h (hu₂1 γ) (ρ γ) (htr₂ γ) (key γ₀ hγ₀) (key δ₀ hδ₀) ?_
    have h1 := key (γ₀ * δ₀) hγδ
    rw [map_mul] at h1
    exact h1
  refine (mem_coboundaries_iff ρ).2 ⟨K, hK, ?_⟩
  funext γ
  have h1 := hzero γ
  rw [hu₂] at h1
  simp only at h1
  exact sub_eq_zero.1 h1

/-- The derivative of every trace function along a principal crossed homomorphism vanishes. -/
theorem re_trace_mul_eq_zero_of_mem_coboundaries {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ coboundaries ρ) (γ : Γ) : ((u γ * (ρ γ).1).trace).re = 0 := by
  obtain ⟨K, -, rfl⟩ := (mem_coboundaries_iff ρ).1 hu
  simp only
  rw [trace_conj_sub_mul_eq_zero (ρ γ) rfl K]
  simp

end SU2Rep
