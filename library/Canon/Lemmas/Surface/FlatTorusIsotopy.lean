/-
Involutions of the flat torus isotopic to the identity, and matrices of square one.
-/
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.FlatTorusInvolution

/-!
# Involutions of the flat torus isotopic to the identity

* `Surface.fixedPoints_eq_empty_of_mem_smoothIsotopicToOne`: an orientation-preserving
  diffeomorphism of the flat torus `ℝ² / ℤ²` that is an involution, is isotopic to the identity
  and has finitely many fixed points has no fixed point.
* `Surface.eq_one_or_eq_neg_one_of_mul_self_eq_one`: the matrices of `SL(2, ℤ)` of square one
  are `1` and `-1`.
-/

open scoped Manifold ContDiff
open Manifold

namespace Surface

/-- An involution among the orientation-preserving diffeomorphisms of the flat torus that is
smoothly isotopic to the identity and has finitely many fixed points has no fixed point. -/
theorem fixedPoints_eq_empty_of_mem_smoothIsotopicToOne
    {τ : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))}
    (hinv : ∀ q, (τ : FlatTorus 2 ≃ₜ FlatTorus 2) ((τ : FlatTorus 2 ≃ₜ FlatTorus 2) q) = q)
    (hfin : (Function.fixedPoints (τ : FlatTorus 2 ≃ₜ FlatTorus 2)).Finite)
    (h1 : τ ∈ smoothIsotopicToOne (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
    Function.fixedPoints (τ : FlatTorus 2 ≃ₜ FlatTorus 2) = ∅ := by
  obtain ⟨F, -, hFs, hF0, hF1⟩ := mem_smoothIsotopicToOne.1 h1
  exact FlatTorus.fixedPoints_eq_empty_of_involutive hinv (contMDiff_of_mem_diffeoGroup τ.2) hfin
    (fun t q => F t q) hFs.continuous (fun q => by rw [hF0]) (fun q => by rw [hF1]; rfl)

/-- The matrices of `SL(2, ℤ)` of square one are `1` and `-1`. -/
theorem eq_one_or_eq_neg_one_of_mul_self_eq_one {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : A * A = 1) : A = 1 ∨ A = -1 := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have := A.2
    rwa [Matrix.det_fin_two] at this
  have hmul : A.1 * A.1 = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  have h00 : A.1 0 0 * A.1 0 0 + A.1 0 1 * A.1 1 0 = 1 := by
    have := congrFun (congrFun hmul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : A.1 0 0 * A.1 0 1 + A.1 0 1 * A.1 1 1 = 0 := by
    have := congrFun (congrFun hmul 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : A.1 1 0 * A.1 0 0 + A.1 1 1 * A.1 1 0 = 0 := by
    have := congrFun (congrFun hmul 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : A.1 1 0 * A.1 0 1 + A.1 1 1 * A.1 1 1 = 1 := by
    have := congrFun (congrFun hmul 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  -- the trace does not vanish, so the matrix is diagonal
  have htr : A.1 0 0 + A.1 1 1 ≠ 0 := by
    intro h0
    have hd : A.1 1 1 = -A.1 0 0 := by linarith
    rw [hd] at hdet
    linarith
  have hb : A.1 0 1 = 0 := by
    have : A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right htr
  have hc : A.1 1 0 = 0 := by
    have : A.1 1 0 * (A.1 0 0 + A.1 1 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right htr
  rw [hb, hc] at hdet
  rw [hb] at h00
  have ha : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
    have : (A.1 0 0 - 1) * (A.1 0 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases ha with ha | ha
  · left
    have hd : A.1 1 1 = 1 := by rw [ha] at hdet; linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    have hd : A.1 1 1 = -1 := by rw [ha] at hdet; linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end Surface
