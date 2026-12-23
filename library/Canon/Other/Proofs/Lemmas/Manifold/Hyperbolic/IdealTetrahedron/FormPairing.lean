import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Point

/-!
# The pairing of Hermitian forms and distances to horospheres

The bilinear form `Re tr (M adj N)` polarises twice the determinant and is invariant under
congruence by `SL(2, ℂ)`. Paired with the matrix of a point, a null form measures how far the
point is from the horoball of its vector; this grows at most exponentially in the distance.

## Main results

* `Canon.IdealTetrahedron.formPairing_le_exp_mul`
* `Canon.IdealTetrahedron.two_mul_det_re_nullSum`
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

/-- The null form `v vᴴ` of a vector. -/
def nullForm (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec v (star v)

theorem nullForm_apply (v : Fin 2 → ℂ) (a b : Fin 2) : nullForm v a b = v a * conj (v b) := rfl

/-- The determinant `v 0 * w 1 - v 1 * w 0` of two vectors. -/
def vecDet (v w : Fin 2 → ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

@[simp]
theorem vecDet_self (v : Fin 2 → ℂ) : vecDet v v = 0 := by simp [vecDet, mul_comm]

theorem nullForm_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    nullForm (g *ᵥ v) = g * nullForm v * gᴴ := by
  simp [nullForm, mul_vecMulVec, vecMulVec_mul, star_mulVec]

theorem nullSum_eq_sum {ι : Type*} [Fintype ι] (v : ι → Fin 2 → ℂ) (w : ι → ℝ) :
    nullSum v w = ∑ k, w k • nullForm (v k) := rfl

/-- The symmetric bilinear form `Re tr (M adj N)`, which is `2 det` on the diagonal. -/
def formPairing : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun M N => (M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1).re)
    (fun M M' N => by simp [add_mul]; ring)
    (fun c M N => by simp; ring)
    (fun M N N' => by simp [mul_add]; ring)
    (fun c M N => by simp; ring)

theorem formPairing_apply (M N : Matrix (Fin 2) (Fin 2) ℂ) : formPairing M N =
    (M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1).re := rfl

theorem formPairing_comm (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    formPairing M N = formPairing N M := by
  simp only [formPairing_apply]
  ring_nf

theorem formPairing_self (M : Matrix (Fin 2) (Fin 2) ℂ) :
    formPairing M M = 2 * M.det.re := by
  simp [formPairing_apply, det_fin_two]
  ring

/-- Congruence by a matrix of determinant one keeps the pairing. -/
theorem formPairing_congr (g : SL(2, ℂ)) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    formPairing ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * N * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      formPairing M N := by
  have key : ∀ M N, 2 * formPairing M N =
      2 * (M + N).det.re - 2 * M.det.re - 2 * N.det.re := fun M N => by
    rw [← formPairing_self, ← formPairing_self, ← formPairing_self]
    simp [formPairing_comm N M]
    ring
  have hdet : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det = M.det :=
    fun M => by simp
  have h := key ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * N * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
  rw [← Matrix.add_mul, ← Matrix.mul_add, hdet, hdet, hdet, ← key] at h
  linarith

/-- The pairing of two null forms. -/
theorem formPairing_nullForm (v w : Fin 2 → ℂ) :
    formPairing (nullForm v) (nullForm w) = Complex.normSq (vecDet v w) := by
  simp [formPairing_apply, nullForm_apply, vecDet, Complex.normSq_apply]
  ring

/-- The pairing with a combination of null forms. -/
theorem formPairing_nullSum {ι : Type*} [Fintype ι] (v : ι → Fin 2 → ℂ) (c : ι → ℝ)
    (w : Fin 2 → ℂ) : formPairing (nullSum v c) (nullForm w) =
      ∑ k, c k * Complex.normSq (vecDet (v k) w) := by
  simp [nullSum_eq_sum, map_sum, formPairing_nullForm]

/-- Twice the determinant of a combination is the sum of its pairings with the null forms. -/
theorem two_mul_det_re_nullSum {ι : Type*} [Fintype ι] (v : ι → Fin 2 → ℂ) (c : ι → ℝ) :
    2 * (nullSum v c).det.re = ∑ k, c k * formPairing (nullSum v c) (nullForm (v k)) := by
  rw [← formPairing_self]
  conv_lhs => arg 2; rw [nullSum_eq_sum]
  simp [map_sum]

/-- The pairing of a point with a null form, in coordinates. -/
theorem formPairing_toHermitian (p : UpperHalfSpace3) (v : Fin 2 → ℂ) :
    formPairing p.toHermitian (nullForm v) =
      Complex.normSq (v 0 - p.base * v 1) / p.height + p.height * Complex.normSq (v 1) := by
  have := p.height_pos.ne'
  simp [formPairing_apply, toHermitian, nullForm_apply, Complex.normSq_apply, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow]
  field_simp
  ring

/-- A point is at positive pairing with a non-zero null form. -/
theorem formPairing_toHermitian_pos (p : UpperHalfSpace3) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < formPairing p.toHermitian (nullForm v) := by
  have ht := p.height_pos
  rw [formPairing_toHermitian]
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun a => by fin_cases a <;> assumption)
    simp [h1]
    exact div_pos (Complex.normSq_pos.2 h0) ht
  · have := mul_pos ht (Complex.normSq_pos.2 h1)
    have := div_nonneg (Complex.normSq_nonneg (v 0 - p.base * v 1)) ht.le
    linarith

/-- A height is at most another times the exponential of the distance. -/
theorem height_le_exp_mul (p q : UpperHalfSpace3) : p.height ≤ exp (dist p q) * q.height := by
  have hp := p.height_pos
  have hq := q.height_pos
  have h := cosh_dist p q
  rw [sq_dist_toEuclidean] at h
  have hlow : cosh (log (p.height / q.height)) ≤ cosh (dist p q) := by
    rw [cosh_log (div_pos hp hq), h, inv_div]
    field_simp
    nlinarith [sq_nonneg (p.base.re - q.base.re), sq_nonneg (p.base.im - q.base.im)]
  rw [cosh_le_cosh, abs_of_nonneg dist_nonneg] at hlow
  have := exp_le_exp.2 ((le_abs_self _).trans hlow)
  rwa [exp_log (div_pos hp hq), div_le_iff₀ hq] at this

/-- A matrix of determinant one takes a non-zero vector to a real multiple of the first basis
vector. -/
theorem exists_mulVec_eq {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ![1, 0] := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun a => by fin_cases a <;> assumption)
    refine ⟨⟨!![0, (v 1)⁻¹; -v 1, 0], by simp [det_fin_two, h1]⟩, funext fun a => ?_⟩
    fin_cases a <;> simp [mulVec, dotProduct, h0, h1]
  · refine ⟨⟨!![(v 0)⁻¹, 0; -v 1, v 0], by simp [det_fin_two, h0]⟩, funext fun a => ?_⟩
    fin_cases a <;> simp [mulVec, dotProduct, h0]
    ring

/-- The pairing with a null form changes at most exponentially in the distance. -/
theorem formPairing_le_exp_mul (p q : UpperHalfSpace3) (v : Fin 2 → ℂ) :
    formPairing q.toHermitian (nullForm v) ≤
      exp (dist p q) * formPairing p.toHermitian (nullForm v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [formPairing_toHermitian]
  obtain ⟨g, hg⟩ := exists_mulVec_eq hv
  have hmove : ∀ r : UpperHalfSpace3,
      formPairing r.toHermitian (nullForm v) = ((g • r).height)⁻¹ := fun r => by
    rw [← formPairing_congr g, ← toHermitian_smul, ← nullForm_mulVec, hg, formPairing_toHermitian]
    simp
  rw [hmove, hmove, ← dist_smul g p q]
  have hp := (g • p).height_pos
  have hq := (g • q).height_pos
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hq, div_mul_eq_mul_div, one_le_div hp]
  exact height_le_exp_mul _ _

end Canon.IdealTetrahedron

end
