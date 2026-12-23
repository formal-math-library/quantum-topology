/-
The quotient of two spinors as a pair that rotates one vector to the other.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Quotients of spinors

A pair of complex numbers is a quaternion.  If `s` and `t` are spinors of `n` and `n'`, the
quotient of `t` by `s` rotates the direction of `n` to that of `n'`.  A homotopy of this quotient
to `(1, 0)` through pairs that are not zero is a homotopy of `n'` to `n`.  Where the spinor of `n'`
is the projection of that of `n`, the quotient has positive real part.

## Main definitions and results

* `EulerVect.spinorProduct`, `EulerVect.spinorQuotient`: product and quotient.
* `EulerVect.exists_spinorRotation_quotient`: the quotient rotates `n` to `n'`.
* `EulerVect.re_spinorQuotient_snap_pos`: the quotient by a projection.
-/

open Set Function PoleDegree ComplexConjugate
open FloerAnalysis.SpinClass (snap)

noncomputable section

namespace EulerVect

/-- The product of two pairs as quaternions: `r` acts on `s` by the matrix
`[[r₁, -r̄₂], [r₂, r̄₁]]`. -/
def spinorProduct (r s : ℂ × ℂ) : ℂ × ℂ :=
  (r.1 * s.1 - conj r.2 * s.2, r.2 * s.1 + conj r.1 * s.2)

/-- The quaternion `t s̄`, which takes `s` to `t` up to the positive factor `|s|²`. -/
def spinorQuotient (t s : ℂ × ℂ) : ℂ × ℂ :=
  (t.1 * conj s.1 + conj t.2 * s.2, t.2 * conj s.1 - conj t.1 * s.2)

/-- The quotient takes the second pair to the first. -/
theorem spinorProduct_quotient (t s : ℂ × ℂ) :
    spinorProduct (spinorQuotient t s) s =
      ((Complex.normSq s.1 + Complex.normSq s.2 : ℝ) • t) := by
  simp only [spinorProduct, spinorQuotient, map_add, map_sub, map_mul, Complex.conj_conj]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.ofReal_add,
      Complex.normSq_eq_conj_mul_self] <;> ring

/-- The rotation by a product is the composite of the rotations. -/
theorem spinorRotation_product (r s : ℂ × ℂ) (p : ℝ × ℂ) :
    spinorRotation (spinorProduct r s) p = spinorRotation r (spinorRotation s p) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [spinorProduct, spinorRotation_apply, Complex.normSq_apply, pow_two] <;> ring

/-- The rotation by a real multiple. -/
theorem spinorRotation_smul (k : ℝ) (s : ℂ × ℂ) (p : ℝ × ℂ) :
    spinorRotation (k • s) p = k ^ 2 • spinorRotation s p := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [spinorRotation_apply, Complex.normSq_apply, pow_two] <;> ring

/-- The rotation by `(1, 0)` does nothing. -/
theorem spinorRotation_one (p : ℝ × ℂ) : spinorRotation (1, 0) p = p := by
  refine Prod.ext ?_ ?_ <;> simp [spinorRotation_apply]

/-- **The quotient rotates.**  The quotient of spinors takes the direction of one vector to that
of the other. -/
theorem exists_spinorRotation_quotient {n n' : ℝ × ℂ} {s t : ℂ × ℂ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hs : IsSpinor n s) (hs0 : s ≠ 0) (ht : IsSpinor n' t) (ht0 : t ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ spinorRotation (spinorQuotient t s) n = k • n' := by
  have hl := len_pos hn
  have hl' := len_pos hn'
  have hN := normSq_add_pos hs0
  have hN' := normSq_add_pos ht0
  set N := Complex.normSq s.1 + Complex.normSq s.2
  set N' := Complex.normSq t.1 + Complex.normSq t.2
  have e : n = (len n / N) • spinorRotation s (1, 0) := by
    rw [div_eq_inv_mul, mul_smul, spinorRotation_north hs, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have e' : spinorRotation t (1, 0) = (N' / len n') • n' := by
    rw [div_eq_inv_mul, mul_smul, ← spinorRotation_north ht, smul_smul,
      inv_mul_cancel₀ hl'.ne', one_smul]
  refine ⟨len n / N * N ^ 2 * (N' / len n'), by positivity, ?_⟩
  conv_lhs => rw [e]
  rw [map_smul, ← spinorRotation_product, spinorProduct_quotient, spinorRotation_smul, e',
    smul_smul, smul_smul]

/-- The quotient of two pairs is not zero. -/
theorem spinorQuotient_ne_zero {t s : ℂ × ℂ} (ht : t ≠ 0) (hs : s ≠ 0) :
    spinorQuotient t s ≠ 0 := fun h => by
  have e := spinorProduct_quotient t s
  rw [h] at e
  simp only [spinorProduct, Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, sub_zero,
    add_zero] at e
  exact smul_ne_zero (normSq_add_pos hs).ne' ht e.symm

/-- The quotients of continuous families are continuous. -/
theorem continuousOn_spinorQuotient {X : Type*} [TopologicalSpace X] {K : Set X}
    {t s : X → ℂ × ℂ} (ht : ContinuousOn t K) (hs : ContinuousOn s K) :
    ContinuousOn (fun x => spinorQuotient (t x) (s x)) K :=
  (by unfold spinorQuotient; fun_prop :
    Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) => spinorQuotient p.1 p.2).comp_continuousOn
    (ht.prodMk hs)

/-- The quotient of a pair by itself is real. -/
theorem spinorQuotient_self (s : ℂ × ℂ) :
    spinorQuotient s s = (((Complex.normSq s.1 + Complex.normSq s.2 : ℝ) : ℂ), 0) := by
  refine Prod.ext ?_ ?_
  · simp only [spinorQuotient, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    ring
  · simp only [spinorQuotient]
    ring

/-- The real part of the quotient is the inner product. -/
theorem re_spinorQuotient (t s : ℂ × ℂ) :
    (spinorQuotient t s).1.re = (conj s.1 * t.1 + conj s.2 * t.2).re := by
  simp [spinorQuotient]
  ring

/-- The inner product with the projection is the square of its length over `2 |v|`. -/
theorem two_len_mul_inner_project (v : ℝ × ℂ) (s : ℂ × ℂ) :
    2 * len v * (conj s.1 * (project v s).1 + conj s.2 * (project v s).2).re =
      Complex.normSq (project v s).1 + Complex.normSq (project v s).2 := by
  have h := len_sq v
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [project, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (s.1.re * s.1.re + s.1.im * s.1.im + s.2.re * s.2.re + s.2.im * s.2.im) * h

/-- **The quotient by a projection.**  Where the projection of a pair to a vector is not zero, its
quotient by the pair has positive real part. -/
theorem re_spinorQuotient_snap_pos {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0)
    (hp : project v s ≠ 0) : 0 < (spinorQuotient (snap v s) s).1.re := by
  have hl := len_pos hv
  have h1 := two_len_mul_inner_project v s
  have h2 := normSq_add_pos hp
  have h3 : 0 < (conj s.1 * (project v s).1 + conj s.2 * (project v s).2).re := by
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 2 * len v) (not_lt.1 hle)]
  rw [re_spinorQuotient]
  simp only [snap]
  set a := project v s
  rw [show conj s.1 * (((2 * len v : ℝ) : ℂ)⁻¹ * a.1) + conj s.2 * (((2 * len v : ℝ) : ℂ)⁻¹ * a.2) =
      ((2 * len v)⁻¹ : ℝ) * (conj s.1 * a.1 + conj s.2 * a.2) by push_cast; ring,
    Complex.re_ofReal_mul]
  positivity

end EulerVect
