import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The conjugate of a unitary comultiplicative matrix is invertible

Let `h` be a state invariant on both sides and `u` a unitary comultiplicative matrix, and put
`v = u.map star`.  The Gram matrices `C = h (v vᴴ)` and `Q = h (vᴴ v)` satisfy `v C vᴴ = C` and
`vᴴ Q v = Q`.  If `C` is positive definite, then `C Q` commutes with `v`, and unitarity of `u`
makes `Q` invertible as well, so `v` has inverses on both sides and `u` is good.

## Main results

* `isGood_of_rows_nondegenerate`: such a matrix is good.
* `dense_goodSpan_of_rows_nondegenerate`: density of the entries of such matrices gives density of
  the good span.
-/

noncomputable section

open Matrix FreeOrth CStarAlgebra CStarMinTensor QuantumHaar
open scoped ComplexOrder

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
variable {ι : Type*} [Fintype ι] {u v : Matrix ι ι A} {h : StrongDual ℂ A}

/-- The Gram matrix of the columns of a comultiplicative matrix at a left invariant state is fixed
by that matrix. -/
theorem conjTranspose_mul_gram_mul (hh : IsState h.toLinearMap)
    (hl : ∀ a, leftConv Δ h a = h a • 1) (hv : IsComulMat Δ v) :
    vᴴ * scalarMat A ((vᴴ * v).map h) * v = scalarMat A ((vᴴ * v).map h) := by
  ext i j
  have hij := hl ((vᴴ * v) i j)
  simp only [leftConv, ContinuousLinearMap.comp_apply, comulCLM_apply, Matrix.mul_apply,
    conjTranspose_apply, map_sum, map_mul, StarHomClass.map_star Δ, hv _ i, hv _ j, star_sum,
    star_tmul, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, leftSlice_tmul hh,
    Finset.sum_smul] at hij
  simp only [Matrix.mul_apply, conjTranspose_apply, scalarMat_apply, Matrix.map_apply,
    Finset.sum_mul, map_sum, Algebra.algebraMap_eq_smul_one, Finset.mul_sum, mul_smul_comm,
    mul_one, smul_mul_assoc]
  rw [← hij]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The Gram matrix of the rows of a comultiplicative matrix at a right invariant state is fixed
by that matrix. -/
theorem mul_gram_mul_conjTranspose (hh : IsState h.toLinearMap)
    (hr : ∀ a, rightConv Δ h a = h a • 1) (hv : IsComulMat Δ v) :
    v * scalarMat A ((v * vᴴ).map h) * vᴴ = scalarMat A ((v * vᴴ).map h) := by
  ext i j
  have hij := hr ((v * vᴴ) i j)
  simp only [rightConv, ContinuousLinearMap.comp_apply, comulCLM_apply, Matrix.mul_apply,
    conjTranspose_apply, map_sum, map_mul, StarHomClass.map_star Δ, hv i, hv j, star_sum,
    star_tmul, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, rightSlice_tmul hh,
    Finset.sum_smul] at hij
  simp only [Matrix.mul_apply, conjTranspose_apply, scalarMat_apply, Matrix.map_apply,
    Finset.sum_mul, map_sum, Algebra.algebraMap_eq_smul_one, Finset.mul_sum, mul_smul_comm,
    mul_one, smul_mul_assoc]
  rw [← hij]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq ι]

/-- A singular matrix has a nonzero annihilator among the polynomials in it. -/
theorem exists_mem_adjoin_mul_eq_zero {M : Matrix ι ι ℂ} (hM : ¬IsUnit M) :
    ∃ E ∈ Algebra.adjoin ℂ ({M} : Set (Matrix ι ι ℂ)), E ≠ 0 ∧ M * E = 0 := by
  have hint : IsIntegral ℂ M := Algebra.IsIntegral.isIntegral M
  set p := minpoly ℂ M with hp
  set E := Polynomial.aeval M p.divX with hE
  have hsum : M * E + algebraMap ℂ (Matrix ι ι ℂ) (p.coeff 0) = 0 := by
    have h1 : Polynomial.aeval M (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) =
        Polynomial.aeval M p := by rw [Polynomial.X_mul_divX_add]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
    exact h1.trans (minpoly.aeval ℂ M)
  have hc : p.coeff 0 = 0 := by
    by_contra hc
    have hME : M * ((-(p.coeff 0)⁻¹) • E) = 1 := by
      rw [mul_smul_comm, eq_neg_of_add_eq_zero_left hsum, Algebra.algebraMap_eq_smul_one,
        ← neg_smul, smul_smul, neg_mul_neg, inv_mul_cancel₀ hc, one_smul]
    exact hM (isUnit_iff_exists.2 ⟨_, hME, mul_eq_one_comm.mp hME⟩)
  refine ⟨E, Polynomial.aeval_mem_adjoin_singleton ℂ M, fun h0 => ?_, ?_⟩
  · have hq0 : p.divX ≠ 0 := by
      intro hz
      have h1 := Polynomial.X_mul_divX_add p
      rw [hz, mul_zero, zero_add, hc, map_zero] at h1
      exact minpoly.ne_zero hint h1.symm
    have hdeg := minpoly.degree_le_of_ne_zero ℂ M hq0 (hE ▸ h0)
    rw [← hp] at hdeg
    exact (Polynomial.degree_divX_lt (minpoly.ne_zero hint)).not_ge hdeg
  · simpa [hc] using hsum

omit [DecidableEq ι] in
/-- The quadratic form of the Gram matrix of the rows of `u.map star` is the state at the squares
of the combinations of the rows of `u`. -/
theorem star_dotProduct_gram_mulVec (ξ : ι → ℂ) :
    star ξ ⬝ᵥ ((u.map star * (u.map star)ᴴ).map h *ᵥ ξ) =
      h (∑ j, star (∑ a, ξ a • u a j) * ∑ a, ξ a • u a j) := by
  simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply,
    star_star, Pi.star_apply, map_sum, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_comm (γ := ι)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A unitary comultiplicative matrix none of whose nonzero row combinations is null at a state
invariant on both sides is good: its entrywise adjoint is invertible. -/
theorem isGood_of_rows_nondegenerate (hh : IsState h.toLinearMap)
    (hr : ∀ a, rightConv Δ h a = h a • 1) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hu : IsComulMat Δ u) (huu : u ∈ unitary (Matrix ι ι A))
    (hnd : ∀ ξ : ι → ℂ,
      (∀ j, h (star (∑ a, ξ a • u a j) * ∑ a, ξ a • u a j) = 0) → ξ = 0) :
    IsGood Δ u := by
  refine ⟨hu, huu, ?_⟩
  set w := u.map star with hw
  have hwc : IsComulMat Δ w := hu.map_star
  set C := (w * wᴴ).map h with hC
  set Q := (wᴴ * w).map h with hQ
  have hinv := conjTranspose_mul_gram_mul hh hl hwc
  have hinv' := mul_gram_mul_conjTranspose hh hr hwc
  rw [← hQ] at hinv
  rw [← hC] at hinv'
  obtain ⟨C', hC'1, hC'2⟩ : ∃ C', C * C' = 1 ∧ C' * C = 1 := by
    have hinj : ∀ ξ, C *ᵥ ξ = 0 → ξ = 0 := fun ξ hξ => hnd ξ fun j => by
      have h0 := star_dotProduct_gram_mulVec (u := u) (h := h) ξ
      rw [← hw, ← hC, hξ, dotProduct_zero, map_sum] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hh.nonneg _).1 h0.symm j
        (Finset.mem_univ j)
    exact isUnit_iff_exists.1 (Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy =>
      sub_eq_zero.1 (hinj _ (by rw [mulVec_sub, hxy, sub_self])))
  have hright : w * (scalarMat A C * wᴴ * scalarMat A C') = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv', ← scalarMat_mul, hC'1, scalarMat_one]
  have hMw : C * Q ∈ intertwiners w w := by
    rw [mem_intertwiners, scalarMat_mul]
    calc scalarMat A C * scalarMat A Q * w
        = w * scalarMat A C * wᴴ * scalarMat A Q * w := by rw [hinv']
      _ = w * scalarMat A C * (wᴴ * scalarMat A Q * w) := by simp only [Matrix.mul_assoc]
      _ = w * (scalarMat A C * scalarMat A Q) := by rw [hinv, Matrix.mul_assoc]
  obtain ⟨Q', hQ'1, hQ'2⟩ : ∃ Q', Q * Q' = 1 ∧ Q' * Q = 1 := by
    suffices hM : IsUnit (C * Q) by
      have : IsUnit C := isUnit_iff_exists.2 ⟨C', hC'1, hC'2⟩
      obtain ⟨c, hc⟩ := this
      exact isUnit_iff_exists.1 (by rwa [← hc, Units.isUnit_units_mul] at hM)
    by_contra hM
    obtain ⟨E, hEmem, hE0, hME⟩ := exists_mem_adjoin_mul_eq_zero hM
    have hQE : Q * E = 0 := by
      rw [← Matrix.one_mul Q, ← hC'2, Matrix.mul_assoc C', Matrix.mul_assoc C', hME,
        Matrix.mul_zero]
    have hEw : scalarMat A E * w = w * scalarMat A E := adjoin_le_intertwiners hMw hEmem
    set z := w * scalarMat A E with hz
    have hnull : ∀ i j, h (star (z i j) * z i j) = 0 := fun i j => by
      have hsum : h (∑ k, star (z k j) * z k j) = (Eᴴ * Q * E) j j := by
        simp only [hz, hQ, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, scalarMat_apply,
          Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, star_sum, star_smul,
          Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [Matrix.mul_assoc, hQE, Matrix.mul_zero, Matrix.zero_apply, map_sum] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hh.nonneg _).1 hsum i (Finset.mem_univ i)
    refine hE0 (Matrix.ext fun i j => ?_)
    have huv : ∀ b, ∑ k, u j k * w b k = (1 : Matrix ι ι A) j b := fun b => by
      rw [← show u * star u = 1 from huu.2]
      simp [hw, Matrix.mul_apply, Matrix.star_apply]
    have hrev : algebraMap ℂ A (E i j) = ∑ k, u j k * z i k := by
      simp only [← hEw, Matrix.mul_apply, scalarMat_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      simp [← Finset.smul_sum, huv, Matrix.one_apply]
    have h2 := congrArg h hrev
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hh.map_one, smul_eq_mul, mul_one, map_sum,
      Finset.sum_eq_zero fun k _ => hh.mul_eq_zero (hnull i k) _] at h2
    simpa using h2
  have hleft : scalarMat A Q' * wᴴ * scalarMat A Q * w = 1 := by
    rw [Matrix.mul_assoc _ wᴴ, Matrix.mul_assoc, hinv, ← scalarMat_mul, hQ'2, scalarMat_one]
  exact isUnit_iff_exists.2 ⟨_, hright, by
    rwa [← left_inv_eq_right_inv hleft hright]⟩

/-- If the entries of the unitary comultiplicative matrices with no null row combination span a
dense subspace, so do those of the good matrices. -/
theorem dense_goodSpan_of_rows_nondegenerate (hh : IsState h.toLinearMap)
    (hr : ∀ a, rightConv Δ h a = h a • 1) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hd : Dense (Submodule.span ℂ {a | ∃ (m : ℕ) (r : Matrix (Fin m) (Fin m) A),
      IsComulMat Δ r ∧ r ∈ unitary (Matrix (Fin m) (Fin m) A) ∧
      (∀ ξ : Fin m → ℂ, (∀ j, h (star (∑ a, ξ a • r a j) * ∑ a, ξ a • r a j) = 0) → ξ = 0) ∧
      ∃ i j, r i j = a} : Set A)) :
    Dense (goodSpan Δ : Set A) := by
  refine hd.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨m, r, hc, hu, hnd, i, j, rfl⟩
  exact (isGood_of_rows_nondegenerate hh hr hl hc hu hnd).mem_goodSpan i j

end StandardForms.CompactQuantumGroup
