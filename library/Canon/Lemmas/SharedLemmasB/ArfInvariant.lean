/-
The Arf invariant of a knot by a Seifert form and by the Conway polynomial.
-/
import Canon.Knot.Arf
import Canon.Knot.ConwayArf
import Canon.Lemmas.Knot.ArfKnotJones
import Canon.Lemmas.Knot.ArfLink
import Canon.Lemmas.Knot.CrowellMurasugi.SeifertConway
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.MelvinMorton.ConwayCoefficientSymbol
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The Arf invariant of a knot in two ways

`Knot.IsArfInvariant` reads the Arf invariant of a link off the quadratic form modulo `2` of a
Seifert matrix, and `Knot.Link.arf` is the second Conway coefficient of a knot modulo `2`.  For
every knot the two agree.  At `T = i` the symmetrised Alexander polynomial of a knot is
`± det (S + Sᵀ)` for a Seifert matrix `S`, and it is `1 - 4 c₂` modulo `16`.

## Main results

* `SharedLemmasB.ArfInvariant.seifertMatrixArf_eq_arf`: the value read off any Seifert matrix.
* `SharedLemmasB.ArfInvariant.isArfInvariant_iff`: the only Arf invariant of a knot is `K.arf`.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Matrix Knot Diagram LinkPoly

namespace SharedLemmasB.ArfInvariant

/-- The imaginary unit, as a unit of the Gaussian integers. -/
def gaussianI : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := by decide
  inv_val := by decide

/-- A polynomial without odd terms at `2 i`, modulo `16`. -/
theorem exists_aeval_two_mul_I (p : Polynomial ℤ) (h1 : p.coeff 1 = 0) (h3 : p.coeff 3 = 0) :
    ∃ q : GaussianInt, Polynomial.aeval (⟨0, 2⟩ : GaussianInt) p =
      ((p.coeff 0 - 4 * p.coeff 2 : ℤ) : GaussianInt) + 16 * q := by
  refine ⟨Polynomial.aeval (⟨0, 2⟩ : GaussianInt) p.divX.divX.divX.divX, ?_⟩
  have h : p = Polynomial.X ^ 4 * p.divX.divX.divX.divX + Polynomial.C (p.coeff 2) *
      Polynomial.X ^ 2 + Polynomial.C (p.coeff 0) := by
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_divX,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    rcases n with _ | _ | _ | _ | n <;> simp [h1, h3]
  conv_lhs => rw [h]
  have e2 : (⟨0, 2⟩ : GaussianInt) ^ 2 = -4 := by decide
  have e4 : (⟨0, 2⟩ : GaussianInt) ^ 4 = 16 := by decide
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, e2, e4]
  simp
  ring

/-- Up to sign, `det (S + Sᵀ)` is `1 - 4 c₂` modulo `16`. -/
theorem exists_det_eq {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) :
    ∃ m : ℤ, (S + Sᵀ).det = 1 - 4 * K.conwayCoefficient 2 + 16 * m ∨
      -(S + Sᵀ).det = 1 - 4 * K.conwayCoefficient 2 + 16 * m := by
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link K
  obtain ⟨g, rfl, -⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
  have hk := hP.numComponents_eq
  obtain ⟨q, hq⟩ := exists_aeval_two_mul_I (conway P o)
    (coeff_conway_of_odd P o hk (by decide)) (coeff_conway_of_odd P o hk (by decide))
  let φ : ℤ[T;T⁻¹] →+* GaussianInt := eval₂ (Int.castRingHom GaussianInt) gaussianI
  have key : φ _ = φ _ := congrArg φ (hS.det_eq_symmetrizedAlexander_of_knot hP)
  have hφ : φ (T 1 - T (-1)) = ⟨0, 2⟩ := by
    simp only [φ, map_sub, eval₂_T]
    decide
  have hr : φ (symmetrizedAlexander P o) =
      Polynomial.aeval (⟨0, 2⟩ : GaussianInt) (conway P o) := by
    rw [symmetrizedAlexander, ← hφ]
    exact (Polynomial.aeval_algHom_apply φ.toIntAlgHom _ _).symm
  have hm : φ.mapMatrix ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map C) =
      (⟨0, 1⟩ : GaussianInt) • (Int.castRingHom GaussianInt).mapMatrix (S + Sᵀ) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, map_sub, map_mul, φ, eval₂_T, eval₂_C,
      map_add]
    rw [show ((gaussianI ^ (1 : ℤ) : GaussianIntˣ) : GaussianInt) = ⟨0, 1⟩ by decide,
      show ((gaussianI ^ (-1 : ℤ) : GaussianIntˣ) : GaussianInt) = -⟨0, 1⟩ by decide]
    ring
  rw [RingHom.map_det, hm, Matrix.det_smul, ← RingHom.map_det, hr, hq,
    coeff_zero_conway_of_numComponents_eq_one P o hk, Fintype.card_fin, pow_mul,
    show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide] at key
  have hc : (conway P o).coeff 2 = K.conwayCoefficient 2 := by
    rw [Link.conwayCoefficient, MelvinMorton.conwayPolynomial_eq_conway_of_isDiagramOf hP]
  have hre := congrArg Zsqrtd.re key
  refine ⟨q.re, ?_⟩
  rw [← hc]
  rcases neg_one_pow_eq_or GaussianInt g with h | h
  · left
    rw [h] at hre
    simp at hre
    linarith
  · right
    rw [h] at hre
    simp at hre
    linarith

/-- **The Arf invariant of every Seifert matrix of a knot is the second Conway coefficient modulo
`2`.** -/
theorem seifertMatrixArf_eq_arf {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) :
    IsArfInvariant.seifertMatrixArf S = (K.arf : WithTop (ZMod 2)) := by
  obtain ⟨m, hm⟩ := exists_det_eq hS
  have hodd : (S + Sᵀ).det % 2 = 1 := by omega
  rw [IsArfInvariant.seifertMatrixArf, QuadraticForm.arfInvariant_eq_signClass,
    QuadraticForm.signedCount_toQuadraticForm'_of_odd_det S (Int.odd_iff.2 hodd),
    ZMod.χ₈_int_eq_if_mod_eight, if_neg (by omega), Link.arf]
  rcases Int.even_or_odd (K.conwayCoefficient 2) with hc | hc
  · rw [ZMod.intCast_eq_zero_iff_even.2 hc, if_pos (by obtain ⟨k, hk⟩ := hc; omega), one_mul]
    exact QuadraticForm.signClass_of_pos (by positivity)
  · rw [ZMod.intCast_eq_one_iff_odd.2 hc, if_neg (by obtain ⟨k, hk⟩ := hc; omega), neg_one_mul]
    exact QuadraticForm.signClass_of_neg (neg_lt_zero.2 (by positivity))

/-- **The Arf invariant of a knot is the second Conway coefficient modulo `2`**: the value `K.arf`
is an Arf invariant of the knot `K` in the sense of Seifert forms, and it is the only one. -/
theorem isArfInvariant_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (a : WithTop (ZMod 2)) :
    IsArfInvariant K a ↔ a = K.arf := by
  constructor
  · rintro ⟨r, S, hS, rfl⟩
    exact seifertMatrixArf_eq_arf hS
  · rintro rfl
    obtain ⟨r, S, hS⟩ := IsSeifertMatrix.exists_of_link one_pos K
    exact ⟨r, S, hS, seifertMatrixArf_eq_arf hS⟩

end SharedLemmasB.ArfInvariant
