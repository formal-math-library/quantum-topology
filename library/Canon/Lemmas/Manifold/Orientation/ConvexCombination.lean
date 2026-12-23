/-
Convex combinations of linear maps that carry an orientation.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Convex combinations of oriented maps

Two isomorphisms that agree on a hyperplane differ by a transvection, so the sign of the
determinant does not change on the segment between them if it is the same at its ends.

## Main results

* `Manifold.CarriesOrientation.combo`: the combinations of two positive maps that agree on a
  hyperplane are positive.
-/

open Module Set

namespace Manifold

/-- If two linear maps that agree on a hyperplane carry one orientation to another, so does each
convex combination of them. -/
theorem CarriesOrientation.combo {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {A B : E →L[ℝ] E'}
    (hA : CarriesOrientation w w' A) (hB : CarriesOrientation w w' B) {l : E →ₗ[ℝ] ℝ} {v : E'}
    (h : ∀ u, A u = B u + l u • v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    CarriesOrientation w w' (A + t • (B - A)) := by
  obtain ⟨A', hA', hAw⟩ := hA
  obtain ⟨B', hB', hBw⟩ := hB
  have h1 : (A'.trans B'.symm : E →ₗ[ℝ] E) = LinearMap.transvection l (B'.symm v) := by
    ext u
    simp [LinearMap.transvection.apply, hA', h, ← hB']
  have h2 : 0 < 1 + l (B'.symm v) := by
    rw [← LinearMap.transvection.det, ← h1]
    refine (_root_.Orientation.map_eq_iff_det_pos w _ (Fintype.card_fin _)).1 ?_
    rw [Orientation.map_trans_apply, ← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact (_root_.Orientation.reindex ℝ E' _).injective (hAw.trans hBw.symm)
  have h3 : 0 < LinearMap.det (LinearMap.transvection l ((1 - t) • B'.symm v)) := by
    rw [LinearMap.transvection.det, map_smul, smul_eq_mul]
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using h2
    · nlinarith [ht.2]
  let C : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero _ h3.ne'
  refine ⟨C.trans B', fun u => ?_, ?_⟩
  · have h4 : C u = u + l u • (1 - t) • B'.symm v := LinearMap.transvection.apply _ _ _
    show B' (C u) = A u + t • (B u - A u)
    rw [h4, map_add, map_smul, map_smul, B'.apply_symm_apply, hB', h]
    module
  · rw [Orientation.map_trans_apply,
      (_root_.Orientation.map_eq_iff_det_pos w C (Fintype.card_fin _)).2 h3]
    exact hBw

end Manifold
