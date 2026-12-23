/-
Positive bases for the orientation pulled back from the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Euclidean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positive bases for a pull-back of the orientation of the plane

For a map `φ` of a surface to the plane with bijective differentials, a basis of a tangent plane is
positive for the pull-back of the standard orientation exactly when the determinant of its image
is positive, and every pair of vectors of positive determinant is such an image.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold.Orientation

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {φ : S → EuclideanSpace ℝ (Fin 2)} (hφ : ContMDiff I (𝓡 2) 1 φ)
  (hφ' : ∀ s, Function.Bijective (mfderiv I (𝓡 2) φ s))

/-- A basis is positive for the pulled-back orientation exactly when the determinant of its image
is positive. -/
theorem comap_plane_basis_iff (s : S) (b₀ : Basis (Fin 2) ℝ (TangentSpace I s)) :
    b₀.orientation = _root_.Orientation.reindex ℝ (TangentSpace I s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        (((euclidean 2).comap φ hφ hφ').toFun s) ↔
      0 < (mvfderiv I φ s (b₀ 0)) 0 * (mvfderiv I φ s (b₀ 1)) 1 -
        (mvfderiv I φ s (b₀ 0)) 1 * (mvfderiv I φ s (b₀ 1)) 0 := by
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b₀
  obtain ⟨A, hA, hA'⟩ := preserves_comap (euclidean 2) φ hφ hφ' s
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hL : ∀ v, L v = mvfderiv I φ s v := fun v => hA v
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L
      (b.reindex σ.symm).orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm (b.map L).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b.map L) =
      (L (b 0)) 0 * (L (b 1)) 1 - (L (b 0)) 1 * (L (b 1)) 0 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
    ring
  have hstd : ((euclidean 2).comap φ hφ hφ').toFun s = (b₀.reindex σ.symm).orientation ↔
      0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b.map L) := by
    rw [← Basis.orientation_eq_iff_det_pos]
    constructor
    · intro h
      refine ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm).injective
        (key.symm.trans ?_)).symm
      exact (congrArg _ h.symm).trans hA'
    · intro h
      refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L).injective ?_
      exact hA'.trans ((congrArg _ h).trans key.symm)
  rw [show mvfderiv I φ s (b₀ 0) = L (b 0) from (hL _).symm,
    show mvfderiv I φ s (b₀ 1) = L (b 1) from (hL _).symm]
  rw [← hdet, ← hstd, Basis.orientation_reindex, ← _root_.Orientation.reindex_symm,
    Equiv.eq_symm_apply]
  exact eq_comm

/-- Two vectors of the plane of positive determinant are the image of a positive basis. -/
theorem exists_comap_plane_basis (s : S) {u v : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < u 0 * v 1 - u 1 * v 0) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace I s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (((euclidean 2).comap φ hφ hφ').toFun s) ∧
        mvfderiv I φ s (b 0) = u ∧ mvfderiv I φ s (b 1) = v := by
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from
      (mvfderiv I φ s).toLinearMap) (hφ' s)
  have hli : LinearIndependent ℝ ![e.symm u, e.symm v] := by
    rw [LinearIndependent.pair_iff]
    intro a c h
    have h' := congrArg e h
    rw [map_add, map_smul, map_smul, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h'
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h'
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h'
    simp at h0 h1
    constructor
    · have : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (v 1) * h0 - (v 0) * h1
      exact (mul_eq_zero.1 this).resolve_right hd.ne'
    · have : c * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (u 0) * h1 - (u 1) * h0
      exact (mul_eq_zero.1 this).resolve_right hd.ne'
  have hc : Fintype.card (Fin 2) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  let b : Basis (Fin 2) ℝ (TangentSpace I s) :=
    basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc
  have hb0 : e (b 0) = u := by
    rw [show b 0 = e.symm u from congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc) 0]
    exact e.apply_symm_apply u
  have hb1 : e (b 1) = v := by
    rw [show b 1 = e.symm v from congrFun
      (coe_basisOfLinearIndependentOfCardEqFinrank (V := EuclideanSpace ℝ (Fin 2)) hli hc) 1]
    exact e.apply_symm_apply v
  refine ⟨b, (comap_plane_basis_iff hφ hφ' s b).2 ?_, hb0, hb1⟩
  change 0 < (e (b 0)) 0 * (e (b 1)) 1 - (e (b 0)) 1 * (e (b 1)) 0
  rw [hb0, hb1]
  exact hd

end Manifold.Orientation

end
