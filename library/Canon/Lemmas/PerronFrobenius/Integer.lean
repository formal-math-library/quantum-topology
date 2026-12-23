import Canon.Lemmas.PerronFrobenius.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The Perron root of an integer matrix

For a square integer matrix `N` with entries `≥ 0`, the Perron root of `N` (read as a real
matrix) is an algebraic integer, and it dominates the absolute values of all its algebraic
conjugates.

* `PerronFrobenius.aeval_perronRoot_charpoly`: the Perron root is a root of the characteristic
  polynomial of `N`.
* `PerronFrobenius.isIntegral_perronRoot`: it is integral over `ℤ`.
* `PerronFrobenius.norm_le_perronRoot_of_aeval_charpoly`: every complex root of the
  characteristic polynomial has norm at most the Perron root.
* `PerronFrobenius.norm_le_perronRoot_of_aeval_minpoly`: so has every complex root of the
  minimal polynomial of the Perron root over `ℤ`.
* `PerronFrobenius.exists_nonneg_of_aeval_charpoly_sum_mul_transpose`: the complex roots of the
  characteristic polynomial of a sum of integer matrices `L * Lᵀ` are non-negative real numbers.
-/

open Matrix Polynomial

namespace PerronFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Perron root of an integer matrix with entries `≥ 0` is a root of its characteristic
polynomial. -/
theorem aeval_perronRoot_charpoly [Nonempty n] (N : Matrix n n ℤ) (hN : ∀ i j, 0 ≤ N i j) :
    aeval (perronRoot (N.map (Int.castRingHom ℝ))) N.charpoly = 0 := by
  set B : Matrix n n ℝ := N.map (Int.castRingHom ℝ) with hB
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by
    simp only [hB, Matrix.map_apply, eq_intCast]
    exact_mod_cast hN i j
  obtain ⟨x, hx, hxeq⟩ := exists_eigenvector_mem_stdSimplex hBnn
  have hx0 : x ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_pos_of_mem_stdSimplex hx
    exact fun h => hj.ne' (by rw [h]; rfl)
  have hdet : (Matrix.scalar n (perronRoot B) - B).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x, hx0, ?_⟩
    rw [Matrix.sub_mulVec, hxeq]
    ext i
    simp
  rw [← Matrix.eval_charpoly, hB, Matrix.charpoly_map, ← hB, Polynomial.eval_map] at hdet
  rw [Polynomial.aeval_def]
  exact hdet

/-- The Perron root of an integer matrix with entries `≥ 0` is an algebraic integer. -/
theorem isIntegral_perronRoot [Nonempty n] (N : Matrix n n ℤ) (hN : ∀ i j, 0 ≤ N i j) :
    IsIntegral ℤ (perronRoot (N.map (Int.castRingHom ℝ))) :=
  ⟨N.charpoly, Matrix.charpoly_monic N, by
    rw [← Polynomial.aeval_def]
    exact aeval_perronRoot_charpoly N hN⟩

/-- Every complex root of the characteristic polynomial of an integer matrix with entries `≥ 0`
has norm at most the Perron root. -/
theorem norm_le_perronRoot_of_aeval_charpoly [Nonempty n] (N : Matrix n n ℤ)
    (hN : ∀ i j, 0 ≤ N i j) {z : ℂ} (hz : aeval z N.charpoly = 0) :
    ‖z‖ ≤ perronRoot (N.map (Int.castRingHom ℝ)) := by
  set B : Matrix n n ℝ := N.map (Int.castRingHom ℝ) with hB
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by
    simp only [hB, Matrix.map_apply, eq_intCast]
    exact_mod_cast hN i j
  have hdet : (Matrix.scalar n z - N.map (Int.castRingHom ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map]
    rw [Polynomial.aeval_def] at hz
    exact hz
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hv⟩ := hdet
  refine norm_le_perronRoot_of_sum_eq hBnn hv0 fun i => ?_
  have h1 := congrFun hv i
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
  have h2 : (Matrix.scalar n z *ᵥ v) i = z * v i := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  rw [h2] at h1
  rw [h1]
  simp [Matrix.mulVec, dotProduct, hB]

/-- **The Perron root dominates its conjugates.**  Every complex root of the minimal polynomial
over `ℤ` of the Perron root of an integer matrix with entries `≥ 0` has norm at most the Perron
root. -/
theorem norm_le_perronRoot_of_aeval_minpoly [Nonempty n] (N : Matrix n n ℤ)
    (hN : ∀ i j, 0 ≤ N i j) {z : ℂ}
    (hz : aeval z (minpoly ℤ (perronRoot (N.map (Int.castRingHom ℝ)))) = 0) :
    ‖z‖ ≤ perronRoot (N.map (Int.castRingHom ℝ)) := by
  refine norm_le_perronRoot_of_aeval_charpoly N hN ?_
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd (isIntegral_perronRoot N hN)
    (aeval_perronRoot_charpoly N hN)
  rw [hq, map_mul, hz, zero_mul]

section PosSemidef

open scoped ComplexOrder

/-- The complex roots of the characteristic polynomial of a positive semidefinite matrix are
non-negative real numbers. -/
theorem exists_nonneg_of_eval_charpoly_posSemidef {M : Matrix n n ℂ} (hM : M.PosSemidef) {z : ℂ}
    (hz : M.charpoly.eval z = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hroot : z ∈ M.charpoly.roots :=
    (mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hz
  rw [hM.isHermitian.roots_charpoly_eq_eigenvalues] at hroot
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hroot
  exact ⟨hM.isHermitian.eigenvalues i, hM.eigenvalues_nonneg i, hi.symm⟩

/-- The complex roots of the characteristic polynomial of a sum of integer matrices of the form
`L * Lᵀ` are non-negative real numbers. -/
theorem exists_nonneg_of_aeval_charpoly_sum_mul_transpose {S : Type*} (s : Finset S)
    (L : S → Matrix n n ℤ) {z : ℂ}
    (hz : aeval z (∑ i ∈ s, L i * (L i)ᵀ).charpoly = 0) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have hmap : (∑ i ∈ s, L i * (L i)ᵀ).map (Int.castRingHom ℂ) =
      ∑ i ∈ s, (L i).map (Int.castRingHom ℂ) * ((L i).map (Int.castRingHom ℂ))ᴴ := by
    rw [← RingHom.mapMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    congr 1
    ext j k
    simp
  have hpsd : ((∑ i ∈ s, L i * (L i)ᵀ).map (Int.castRingHom ℂ)).PosSemidef := by
    rw [hmap]
    exact posSemidef_sum s fun i _ => posSemidef_self_mul_conjTranspose _
  refine exists_nonneg_of_eval_charpoly_posSemidef hpsd ?_
  rw [Matrix.charpoly_map, eval_map, ← algebraMap_int_eq, ← aeval_def]
  exact hz

end PosSemidef

end PerronFrobenius
