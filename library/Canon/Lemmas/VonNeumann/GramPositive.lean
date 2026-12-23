import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Matrix positivity in a faithful representation

A finite hermitian matrix over a C⋆-algebra defines a quadratic form on tuples of vectors of
every representation.  If the form is nonnegative in one faithful representation, the matrix is
a positive element of the algebra of matrices, so the form is nonnegative in all of them.

## Main results

* `VonNeumannAlgebra.exists_star_mul_self_eq_of_matrixForm_nonneg`: such a matrix is `N⋆ N`.
* `VonNeumannAlgebra.re_matrixForm_nonneg`: the form is nonnegative in every representation.
* `VonNeumannAlgebra.exists_star_mul_self_eq_norm_sq_sub`: `‖x‖² - x⋆ x` is of the form `w⋆ w`.
-/

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {A : Type*} [CStarAlgebra A] {n : Type*} [Fintype n]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- For an element `x` of a C⋆-algebra, `‖x‖² - x⋆ x` is of the form `w⋆ w`. -/
theorem exists_star_mul_self_eq_norm_sq_sub (x : A) :
    ∃ w : A, star w * w = algebraMap ℝ A (‖x‖ ^ 2) - star x * x := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  obtain ⟨w, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (sub_nonneg.2 (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := x)))
  exact ⟨w, hw.symm⟩

/-- A self-adjoint element `a` of a C⋆-algebra is of the form `N⋆ N` as soon as no nonzero `d`
has `d⋆ d = -(c a c)` with self-adjoint `c`. -/
theorem exists_eq_star_mul_self {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (a : B) (ha : IsSelfAdjoint a)
    (h : ∀ c d : B, star c = c → star d * d = -(c * a * c) → d = 0) : ∃ N, a = star N * N := by
  set c := a⁻ with hc
  have hc0 : 0 ≤ c := CFC.negPart_nonneg a
  have hca : c * a = -(c * c) := by
    conv_lhs => rw [← CFC.posPart_sub_negPart a ha]
    rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]
  set s := CFC.sqrt c with hs
  have hss : s * s = c := CFC.sqrt_mul_sqrt_self c hc0
  have hssa : star s = s := (CFC.sqrt_nonneg c).isSelfAdjoint
  have hd0 : s * s * s = 0 := by
    refine h c _ hc0.isSelfAdjoint.star_eq ?_
    rw [hca, neg_mul, neg_neg]
    simp only [star_mul, hssa, ← hss, mul_assoc]
  have hcc : c * c = 0 := by
    rw [← hss, ← mul_assoc, hd0, zero_mul]
  have hc00 : c = 0 := by
    rw [← CStarRing.star_mul_self_eq_zero_iff, hc0.isSelfAdjoint.star_eq, hcc]
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ?_
  rw [← CFC.posPart_sub_negPart a ha, ← hc, hc00, sub_zero]
  exact CFC.posPart_nonneg a

/-- A matrix over `A` acts on tuples of vectors of a representation of `A`. -/
def matrixAct (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M : CStarMatrix n n A) (v : n → L) : n → L :=
  fun i => ∑ j, π (M i j) (v j)

/-- The quadratic form of a matrix over `A` on tuples of vectors of a representation. -/
def matrixForm (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M : CStarMatrix n n A) (v : n → L) : ℂ :=
  ∑ i, ⟪v i, matrixAct π M v i⟫_ℂ

/-- The action of a product of matrices is the composite of the actions. -/
theorem matrixAct_mul (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M N : CStarMatrix n n A) (v : n → L) :
    matrixAct π (M * N) v = matrixAct π M (matrixAct π N v) := by
  funext i
  simp only [matrixAct, CStarMatrix.mul_apply, map_sum, map_mul, sum_apply,
    mul_apply_eq_comp]
  exact Finset.sum_comm

/-- The adjoint matrix acts by the adjoint operator. -/
theorem sum_inner_matrixAct_left (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M : CStarMatrix n n A)
    (u v : n → L) :
    ∑ i, ⟪matrixAct π M u i, v i⟫_ℂ = ∑ i, ⟪u i, matrixAct π (star M) v i⟫_ℂ := by
  simp only [matrixAct, CStarMatrix.star_apply, map_star, sum_inner, inner_sum,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact Finset.sum_comm

/-- The form of `N⋆ M N` is the form of `M` pulled back along `N`. -/
theorem matrixForm_matrixAct (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M N : CStarMatrix n n A) (v : n → L) :
    matrixForm π M (matrixAct π N v) = matrixForm π (star N * M * N) v := by
  rw [matrixForm, sum_inner_matrixAct_left]
  simp only [matrixForm, matrixAct_mul]

/-- The form of `N⋆ N` is a sum of squared norms. -/
theorem matrixForm_star_mul_self (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (N : CStarMatrix n n A)
    (v : n → L) :
    matrixForm π (star N * N) v = ((∑ i, ‖matrixAct π N v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [matrixForm, matrixAct_mul, ← sum_inner_matrixAct_left]
  simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_pow]
  rfl

/-- The form of a negated matrix. -/
theorem matrixForm_neg (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (M : CStarMatrix n n A)
    (v : n → L) : matrixForm π (-M) v = -matrixForm π M v := by
  simp only [matrixForm, matrixAct, CStarMatrix.neg_apply, map_neg, neg_apply,
    Finset.sum_neg_distrib, inner_neg_right]

/-- If the form of a hermitian matrix over a C⋆-algebra is nonnegative in a faithful
representation, the matrix is `N⋆ N` for some matrix `N`. -/
theorem exists_star_mul_self_eq_of_matrixForm_nonneg [DecidableEq n]
    (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hπ : Function.Injective π) (M : CStarMatrix n n A)
    (hM : star M = M) (hpos : ∀ v, 0 ≤ (matrixForm π M v).re) : ∃ N, M = star N * N := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder (CStarMatrix n n A)
  have := CStarAlgebra.spectralOrderedRing (CStarMatrix n n A)
  refine exists_eq_star_mul_self M hM fun c d hc hdd => ?_
  have hzero : ∀ (w : n → L) i, matrixAct π d w i = 0 := by
    intro w
    have h := hpos (matrixAct π c w)
    rw [matrixForm_matrixAct, hc, ← neg_neg (c * M * c), ← hdd, matrixForm_neg,
      matrixForm_star_mul_self, ← Complex.ofReal_neg, Complex.ofReal_re, neg_nonneg] at h
    intro i
    have h2 := le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2 i (Finset.mem_univ i)
  refine CStarMatrix.ext fun i j => hπ (ContinuousLinearMap.ext fun x => ?_)
  simpa [matrixAct, Pi.single_apply, apply_ite] using hzero (Pi.single j x) i

/-- If the form of a hermitian matrix over a C⋆-algebra is nonnegative in a faithful
representation, it is nonnegative in every representation. -/
theorem re_matrixForm_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (π : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (hπ : Function.Injective π)
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (M : CStarMatrix n n A) (hM : star M = M)
    (hpos : ∀ v, 0 ≤ (matrixForm π M v).re) (v : n → K) :
    0 ≤ (matrixForm σ M v).re := by
  classical
  obtain ⟨N, rfl⟩ := exists_star_mul_self_eq_of_matrixForm_nonneg π hπ M hM hpos
  rw [matrixForm_star_mul_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end VonNeumannAlgebra
