import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Bundle
import Canon.Published3.Manifold3.TorusBundleGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Hyperbolic monodromies of torus bundles

The proofs on Sol manifolds give the monodromy of a torus bundle by the list of its four entries.
They ask for a condition on the determinant and the diagonal sum, which says that the matrix is
hyperbolic, and decide by a search whether two bundles have isomorphic groups.  The search accepts
two matrices exactly if one is conjugate to the other or to its inverse.

## Main results

* `Published3.Links.TorusBundleTest.isBundleData_iff`: the condition on the monodromy.
* `Published3.Links.TorusBundleTest.bundleTest_iff`: the search.
-/

namespace Published3.Links.TorusBundleTest

open Complex LowDimensionalTopology.Sol Matrix NormalSurfaces.Conjugacy

/-- The integral polynomials `z² - t z + d` with `d = ±1` that have a root on the unit circle. -/
private theorem exists_root_iff {d t : ℤ} (hd : d = 1 ∨ d = -1) :
    (∃ z : ℂ, z ^ 2 - t * z + d = 0 ∧ ‖z‖ = 1) ↔ d = 1 ∧ |t| ≤ 2 ∨ d = -1 ∧ t = 0 := by
  constructor
  · rintro ⟨z, hz, h1⟩
    have hc : z * (starRingEnd ℂ) z = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, h1, one_pow, ofReal_one]
    have ht : (t : ℂ) = z + d * (starRingEnd ℂ) z :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hc) (by linear_combination -hz - (d : ℂ) * hc)
    have hre := congrArg re ht
    rcases hd with rfl | rfl
    · refine .inl ⟨rfl, ?_⟩
      have h2 := (abs_re_le_norm z).trans h1.le
      have h3 : (t : ℝ) = 2 * z.re := by
        simp at hre
        linarith
      have h4 : |(t : ℝ)| ≤ 2 := by
        rw [h3, abs_mul, abs_two]
        linarith
      exact_mod_cast h4
    · exact .inr ⟨rfl, by simpa using hre⟩
  · rintro (⟨rfl, ht⟩ | ⟨rfl, rfl⟩)
    · have h2 : |(t : ℝ)| ≤ 2 := by exact_mod_cast ht
      have h3 : (t : ℂ) = 2 * cos (Real.arccos (t / 2)) := by
        rw [← ofReal_cos, Real.cos_arccos (by linarith [(abs_le.1 h2).1])
          (by linarith [(abs_le.1 h2).2])]
        push_cast
        ring
      refine ⟨exp (Real.arccos (t / 2) * I), ?_, norm_exp_ofReal_mul_I _⟩
      rw [h3, exp_mul_I, Int.cast_one]
      linear_combination (sin (Real.arccos (t / 2)) ^ 2) * I_sq -
        sin_sq_add_cos_sq (Real.arccos (t / 2) : ℂ)
    · exact ⟨1, by simp, norm_one⟩

/-- **Hyperbolic monodromies.** The condition of the proofs on the four entries of a matrix says
that the matrix is hyperbolic. -/
theorem isBundleData_iff (a : Quad) : IsBundleData a ↔ IsAnosovMatrix (matrixOf a) := by
  have hroot (z : ℂ) : ((matrixOf a).map (Int.castRingHom ℂ)).charpoly.IsRoot z ↔
      z ^ 2 - (matrixOf a).trace * z + (matrixOf a).det = 0 := by
    rw [charpoly_fin_two, Polynomial.IsRoot]
    simp [trace_fin_two, det_fin_two]
  rw [IsAnosovMatrix, Int.isUnit_iff]
  simp only [hroot]
  constructor
  · intro h
    have hd := h.imp And.left And.left
    refine ⟨hd, fun z hz h1 => ?_⟩
    have h2 := (exists_root_iff hd).1 ⟨z, hz, h1⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with h2 | h2 <;> omega
  · rintro ⟨hd, h⟩
    have h2 := mt (exists_root_iff hd).2 fun ⟨z, hz, h1⟩ => h z hz h1
    rcases hd with hd | hd
    · exact .inl ⟨hd, not_le.1 fun h3 => h2 (.inl ⟨hd, h3⟩)⟩
    · exact .inr ⟨hd, fun h3 => h2 (.inr ⟨hd, h3⟩)⟩

/-- **The search.** It accepts two invertible matrices exactly if the first is conjugate to the
second or to its inverse. -/
theorem bundleTest_iff (A B : GL (Fin 2) ℤ) :
    bundleTest (entriesOf A, entriesOf B) = true ↔ IsConjUpToInverse A B := by
  have hB : (B⁻¹ : GL (Fin 2) ℤ).1 = matrixOf (signedReverse (entriesOf B)) := by
    rw [matrixOf_signedReverse, matrixOf_entriesOf]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul,
      Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 B.isUnit), one_smul]
  rw [bundleTest, Bool.or_eq_true, torusConjTest_eq_true_iff, IsConjUpToInverse,
    ← torusConjTest_eq_true_iff A B⁻¹, hB]
  rfl

end Published3.Links.TorusBundleTest
