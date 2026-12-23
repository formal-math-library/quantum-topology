/-
The standard orientation of Euclidean space: positive bases, linear maps, the two orientations.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold.Orientation.EuclideanDeterminant
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis.Basic
import Canon.Lemmas.Manifold.SpinHalfPlane.Core

/-!
# Positive bases and linear maps for the standard orientation of Euclidean space

Values and properties of `Manifold.Orientation.euclidean n`: which orderings of the standard basis
are positive, the right-hand rule in `ℝ³`, the sign of the determinant of a linear automorphism,
and the fact that the standard orientation of `ℝⁿ` is not its own reverse.

## Main results

* `Manifold.Orientation.euclidean_ne_neg`: the standard orientation of `ℝⁿ` is not its own
  reverse.
* `Manifold.Orientation.basisFun_reindex_perm_orientation_eq_euclidean_iff`: the standard basis
  taken in the order given by a permutation is positive exactly when the permutation is even.
* `Manifold.Orientation.orientation_eq_euclidean_of_cross`: a basis `u, v, u × v` of `ℝ³` is
  positive.
* `Manifold.Orientation.preserves_icc_euclidean`: the inclusion of a segment into the line `ℝ¹`
  preserves orientation.
-/

open scoped Manifold
open Module Matrix Set

namespace Manifold
namespace Orientation

/-- The standard orientation of Euclidean space is not its own reverse. -/
theorem euclidean_ne_neg (n : ℕ) : Orientation.euclidean n ≠ -Orientation.euclidean n := by
  intro h
  have h1 : (Orientation.euclidean n).toFun 0 = -(Orientation.euclidean n).toFun 0 :=
    congrArg (fun o : Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) => o.toFun 0) h
  exact Module.Ray.ne_neg_self _ h1

/-- The standard orientation of the line is the constant orientation given by its basis
vector. -/
theorem euclidean_one_eq_ofModel_line :
    Orientation.euclidean 1 = Orientation.ofModel (𝓡 1) Orientation.line := by
  unfold Orientation.euclidean Orientation.line
  rw [Basis.orientation_reindex]

/-- Negating one vector of a positive basis of Euclidean space gives a basis that is not
positive. -/
theorem unitsSMul_orientation_ne_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : b.orientation = (Orientation.euclidean n).toFun x)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    (b.unitsSMul (Function.update 1 i (-1))).orientation ≠ (Orientation.euclidean n).toFun x := by
  rw [Basis.orientation_neg_single, hb]
  exact fun h => Module.Ray.ne_neg_self _ h.symm

/-- The standard basis of Euclidean space taken in the order given by a permutation `σ`, so that
its vector of index `σ i` is `eᵢ`, is positive exactly when `σ` is even. -/
theorem basisFun_reindex_perm_orientation_eq_euclidean_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (σ.trans (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm))).orientation =
      (Orientation.euclidean n).toFun x ↔ Equiv.Perm.sign σ = 1 := by
  rw [orientation_eq_euclidean_iff]
  have h : (Matrix.of fun a c : Fin n =>
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (σ.trans (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm c) a) =
      (σ.permMatrix ℝ) := by
    ext a c
    simp [Basis.reindex_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.eq_symm_apply]
  rw [h, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simp [h1]
  · simp [h1]

/-- The right-hand rule: a basis `u, v, u × v` of `ℝ³` is positive for the standard
orientation. -/
theorem orientation_eq_euclidean_of_cross (x : EuclideanSpace ℝ (Fin 3))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2)).ofLp =
      (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 0)).ofLp ⨯₃
        (b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1)).ofLp) :
    b.orientation = (Orientation.euclidean 3).toFun x := by
  rw [orientation_eq_euclidean_iff]
  set u := b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 0) with hu
  set v := b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1) with hv
  set w := b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2) with hw
  have hw0 : w ≠ 0 := b.ne_zero _
  have h0 : w 0 = u 1 * v 2 - u 2 * v 1 := by
    have := congrFun hb 0
    simpa [cross_apply] using this
  have h1 : w 1 = u 2 * v 0 - u 0 * v 2 := by
    have := congrFun hb 1
    simpa [cross_apply] using this
  have h2 : w 2 = u 0 * v 1 - u 1 * v 0 := by
    have := congrFun hb 2
    simpa [cross_apply] using this
  have hdet : (Matrix.of fun a c : Fin 3 =>
      b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c) a).det =
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, ← hu, ← hv, ← hw]
    rw [h0, h1, h2]
    ring
  rw [hdet]
  by_contra hneg
  have hz : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 :=
    le_antisymm (not_lt.1 hneg) (by positivity)
  have e0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have e1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have e2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  apply hw0
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The map `x ↦ -x` of `ℝⁿ` preserves the standard orientation exactly when `n` is even. -/
theorem euclidean_preserves_neg_iff (n : ℕ) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n)
      (fun x : EuclideanSpace ℝ (Fin n) => -x) ↔ Even n := by
  have h := euclidean_preserves_continuousLinearEquiv_iff
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n)))
  have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ
      (M := EuclideanSpace ℝ (Fin n))).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = (-1 : ℝ) ^ n := by
    have h2 : ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n))).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hdet] at h
  have h3 : (⇑(ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin n)))) =
      fun x : EuclideanSpace ℝ (Fin n) => -x := rfl
  rw [h3] at h
  rw [h]
  rcases Nat.even_or_odd n with he | ho
  · simp [he, he.neg_one_pow]
  · have : ¬ Even n := Nat.not_even_iff_odd.2 ho
    simp [this, ho.neg_one_pow]

/-- Translations of Euclidean space preserve the standard orientation. -/
theorem euclidean_preserves_add_left {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    (Orientation.euclidean n).Preserves (Orientation.euclidean n) (fun x => c + x) := by
  intro x
  rw [Orientation.euclidean_preservesAt_iff_det_pos]
  have h1 : (fun j => fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => c + x) x
      (EuclideanSpace.single j (1 : ℝ))) = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
    funext j
    rw [fderiv_const_add, fderiv_fun_id]
    simp
  rw [h1, Basis.det_self]
  exact one_pos

/-- The reflection in the hyperplane orthogonal to a nonzero vector reverses the standard
orientation of Euclidean space. -/
theorem euclidean_reverses_reflection {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    (Orientation.euclidean n).Reverses (Orientation.euclidean n)
      ((Submodule.span ℝ {v})ᗮ.reflection) := by
  have h := (euclidean_reverses_continuousLinearEquiv_iff
    ((Submodule.span ℝ {v})ᗮ.reflection.toContinuousLinearEquiv)).2 (by
      have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
      have h2 : LinearMap.det
          ((Submodule.span ℝ {v})ᗮ.reflection.toContinuousLinearEquiv.toLinearEquiv :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = -1 := h1
      rw [h2]
      norm_num)
  exact h

/-- A basis of the line `ℝ¹` is positive for the standard orientation exactly when its vector
points in the direction of the increasing coordinate. -/
theorem orientation_eq_euclidean_one_iff (x : EuclideanSpace ℝ (Fin 1))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1))) :
    b.orientation = (Orientation.euclidean 1).toFun x ↔
      0 < b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm 0) 0 := by
  rw [orientation_eq_euclidean_iff, Matrix.det_unique]
  rfl

/-- The inclusion of a segment `[x, y]` into the line `ℝ¹` preserves orientation, for the
standard orientation of the segment, in which the increasing parameter is positive, and the
standard orientation of the line. -/
theorem preserves_icc_euclidean (x y : ℝ) [Fact (x < y)] :
    (Orientation.icc x y).Preserves (Orientation.euclidean 1)
      (fun s : Icc x y => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) with hL
  have hf : (fun s : Icc x y => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) =
      L ∘ (Subtype.val : Icc x y → ℝ) := by
    funext s
    ext i
    simp [hL, ContinuousLinearMap.toSpanSingleton_apply]
  have ho : ∀ p : EuclideanSpace ℝ (Fin 1), (Orientation.euclidean 1).toFun p =
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr hn.symm)).orientation :=
    fun p => (Basis.orientation_reindex _ _).symm
  have hdet : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (fun i =>
      (L.comp (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, hL,
      ContinuousLinearMap.toSpanSingleton_apply]
  have hdet' : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (fun i =>
      (L.comp (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)))
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, hL,
      ContinuousLinearMap.toSpanSingleton_apply]
  intro z
  rw [hf]
  by_cases hz : (z : ℝ) < y
  · refine Orientation.preservesAt_of_basis_det_pos hn hn
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (if_pos hz) (ho _) ?_
    have hd := (L.hasMFDerivAt (x := (z : ℝ))).comp z (hasMFDerivAt_subtypeVal_Icc_of_lt x y hz)
    rw [hd.mfderiv]
    exact hdet.symm ▸ one_pos
  · rw [← Orientation.preservesAt_neg_neg_iff]
    refine Orientation.preservesAt_neg_of_basis_det_neg hn hn
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      ?_ (ho _) ?_
    · show -(if (z : ℝ) < y then Orientation.line else -Orientation.line) = _
      rw [if_neg hz]
      exact neg_neg Orientation.line
    · have hd := (L.hasMFDerivAt (x := (z : ℝ))).comp z
        (hasMFDerivAt_subtypeVal_Icc_of_le x y (not_lt.1 hz))
      rw [hd.mfderiv]
      exact hdet'.symm ▸ neg_one_lt_zero

end Orientation
end Manifold
