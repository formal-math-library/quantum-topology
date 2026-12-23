/-
Eigenvalues of integer Gram matrices and sums of totally positive algebraic integers.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Positivity of squares of common eigenvalues

Let `N` be a square integer matrix and `v` a nonzero vector over a field `K` with
`N v = c v` and `Nᵀ v = c v`. Then `c ^ 2` is an eigenvalue of the Gram matrix `Nᵀ N`, hence a
root of its characteristic polynomial, a monic integer polynomial whose complex roots are
nonnegative real numbers (`SquaredNorm.aeval_sq_charpoly_eq_zero`,
`SquaredNorm.exists_nonneg_of_aeval_charpoly_eq_zero`).

A finite nonempty sum of nonzero elements of a field of characteristic zero, each a root of a
monic integer polynomial whose complex roots are nonnegative real numbers, is not zero
(`SquaredNorm.sum_ne_zero_of_nonneg_roots`), and neither is a sum of inverses of such sums
(`SquaredNorm.sum_inv_sum_ne_zero_of_nonneg_roots`): an embedding into `ℂ` of the subfield they
generate sends each of them to a positive real number.
-/

open Matrix Polynomial

namespace SquaredNorm

/-- If `N v = c v` and `Nᵀ v = d v` for an integer matrix `N` and a nonzero vector `v` over a
field, then `d * c` is a root of the characteristic polynomial of `Nᵀ N`. -/
theorem aeval_mul_charpoly_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (N : Matrix I I ℤ) (v : I → K) (hv : v ≠ 0) (c d : K)
    (h1 : ∀ j, ∑ l, (N j l : K) * v l = c * v j)
    (h2 : ∀ l, ∑ j, (N j l : K) * v j = d * v l) :
    Polynomial.aeval (d * c) (N.transpose * N).charpoly = 0 := by
  set A : Matrix I I K := (N.transpose * N).map (Int.castRingHom K) with hA
  have hN1 : (N.map (Int.castRingHom K)).mulVec v = c • v := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    exact h1 j
  have hN2 : (N.transpose.map (Int.castRingHom K)).mulVec v = d • v := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply]
    exact h2 l
  have hAv : A.mulVec v = (d * c) • v := by
    rw [hA, Matrix.map_mul, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_smul, hN2, smul_smul,
      mul_comm c d]
  have hdet : (Matrix.scalar I (d * c) - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, hAv]
    simp [Matrix.scalar_apply]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq,
    ← Matrix.charpoly_map, Matrix.eval_charpoly]
  exact hdet

/-- If `N v = c v` and `Nᵀ v = c v` for an integer matrix `N` and a nonzero vector `v` over a
field, then `c ^ 2` is a root of the characteristic polynomial of `Nᵀ N`. -/
theorem aeval_sq_charpoly_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (N : Matrix I I ℤ) (v : I → K) (hv : v ≠ 0) (c : K)
    (h1 : ∀ j, ∑ l, (N j l : K) * v l = c * v j)
    (h2 : ∀ l, ∑ j, (N j l : K) * v j = c * v l) :
    Polynomial.aeval (c ^ 2) (N.transpose * N).charpoly = 0 := by
  rw [sq]
  exact aeval_mul_charpoly_eq_zero N v hv c c h1 h2

/-- The complex roots of the characteristic polynomial of `Nᵀ N`, for an integer matrix `N`,
are nonnegative real numbers. -/
theorem exists_nonneg_of_aeval_charpoly_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℤ) (z : ℂ) (hz : Polynomial.aeval z (N.transpose * N).charpoly = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  set M : Matrix I I ℂ := N.map (Int.castRingHom ℂ) with hM
  have hdet : (Matrix.scalar I z - M.transpose * M).det = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq,
      ← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.map_mul] at hz
    exact hz
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAw : (M.transpose * M).mulVec w = z • w := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hw0
    rw [← hw0]
    simp
  let nsq : (I → ℂ) → ℝ := fun u => ∑ i, Complex.normSq (u i)
  have hstar : ∀ u : I → ℂ, star u ⬝ᵥ u = (nsq u : ℂ) := by
    intro u
    simp only [dotProduct, Pi.star_apply, nsq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hMstar : M.mulVec (star w) = star (M.mulVec w) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    exact Finset.sum_congr rfl fun j _ => by simp [hM]
  have key : (nsq (M.mulVec w) : ℂ) = z * (nsq w : ℂ) := by
    rw [← hstar, ← hstar, ← hMstar, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hAw, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < nsq w := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hcon
      exact hw (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  refine ⟨nsq (M.mulVec w) / nsq w,
    div_nonneg (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) hpos.le, ?_⟩
  rw [Complex.ofReal_div, key, mul_div_assoc, div_self (by exact_mod_cast hpos.ne'), mul_one]

/-- Finitely many nonzero elements of a field of characteristic zero, each of which is a root of
a monic integer polynomial whose complex roots are nonnegative real numbers, lie in a subfield
with an embedding into `ℂ` that takes each of them to a positive real number. -/
theorem exists_algHom_pos {K : Type*} [Field K] [CharZero K] {ι : Type*} (x : ι → K)
    (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∃ (F : IntermediateField ℚ K) (φ : F →ₐ[ℚ] ℂ) (y : ι → F) (r : ι → ℝ),
      (∀ i, (y i : K) = x i) ∧ (∀ i, 0 < r i) ∧ ∀ i, φ (y i) = r i := by
  classical
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range x)
  have hint : ∀ y ∈ Set.range x, IsIntegral ℚ y := by
    rintro y ⟨i, rfl⟩
    obtain ⟨p, hp1, hp2, -⟩ := hp i
    exact IsIntegral.tower_top (R := ℤ) ⟨p, hp1, hp2⟩
  have : Algebra.IsAlgebraic ℚ F := IntermediateField.isAlgebraic_adjoin hint
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let y : ι → F := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hy : ∀ i, ∃ r : ℝ, 0 < r ∧ φ (y i) = r := by
    intro i
    obtain ⟨p, -, hp2, hp3⟩ := hp i
    have h0 : Polynomial.aeval (y i) p = 0 := by
      apply (algebraMap F K).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hp2
    have h1 : Polynomial.aeval (φ (y i)) p = 0 := by
      have := Polynomial.aeval_algHom_apply (φ.restrictScalars ℤ) (y i) p
      rw [h0, map_zero] at this
      exact this
    obtain ⟨r, hr0, hr⟩ := hp3 _ h1
    refine ⟨r, lt_of_le_of_ne hr0 ?_, hr⟩
    rintro rfl
    have h2 : φ (y i) = 0 := by rw [hr]; simp
    have h3 : y i = 0 := by
      apply φ.toRingHom.injective
      rw [map_zero]; exact h2
    exact hx i (congrArg (fun t : F => (t : K)) h3)
  choose r hr0 hr using hy
  exact ⟨F, φ, y, r, fun _ => rfl, hr0, hr⟩

/-- A finite nonempty sum of nonzero elements of a field of characteristic zero, each of which
is a root of a monic integer polynomial whose complex roots are nonnegative real numbers, is not
zero. -/
theorem sum_ne_zero_of_nonneg_roots {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : ι → K) (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∑ i, x i ≠ 0 := by
  obtain ⟨F, φ, y, r, hy, hr0, hr⟩ := exists_algHom_pos x hx hp
  intro hsum
  have h4 : ∑ i, y i = 0 := Subtype.ext (by
    simpa [AddSubmonoidClass.coe_finsetSum, hy] using hsum)
  have h5 : (∑ i, (r i : ℂ)) = 0 := by
    rw [← Finset.sum_congr rfl fun i _ => hr i, ← map_sum, h4, map_zero]
  have h6 : (0 : ℝ) < ∑ i, r i := Finset.sum_pos (fun i _ => hr0 i) Finset.univ_nonempty
  rw [← Complex.ofReal_sum] at h5
  exact h6.ne' (by exact_mod_cast h5)

/-- A finite nonempty sum of the inverses of finite nonempty sums of such elements is not
zero. -/
theorem sum_inv_sum_ne_zero_of_nonneg_roots {K : Type*} [Field K] [CharZero K] {ι : Type*}
    [Fintype ι] [Nonempty ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (x : ∀ i, κ i → K) (hx : ∀ i j, x i j ≠ 0)
    (hp : ∀ i j, ∃ p : Polynomial ℤ, p.Monic ∧ Polynomial.aeval (x i j) p = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z p = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r) :
    ∑ i, (∑ j, x i j)⁻¹ ≠ 0 := by
  obtain ⟨F, φ, y, r, hy, hr0, hr⟩ :=
    exists_algHom_pos (fun m : Σ i, κ i => x m.1 m.2) (fun m => hx m.1 m.2) fun m => hp m.1 m.2
  intro hsum
  have h4 : ∑ i, (∑ j, y ⟨i, j⟩)⁻¹ = 0 := Subtype.ext (by
    simpa [AddSubmonoidClass.coe_finsetSum, hy] using hsum)
  have h5 : (∑ i, (∑ j, (r ⟨i, j⟩ : ℂ))⁻¹) = 0 := by
    simp only [← hr, ← map_sum, ← map_inv₀, h4, map_zero]
  have h6 : (0 : ℝ) < ∑ i, (∑ j, r ⟨i, j⟩)⁻¹ := Finset.sum_pos (fun i _ =>
    inv_pos.2 (Finset.sum_pos (fun j _ => hr0 _) Finset.univ_nonempty)) Finset.univ_nonempty
  exact h6.ne' (by exact_mod_cast h5)

end SquaredNorm
