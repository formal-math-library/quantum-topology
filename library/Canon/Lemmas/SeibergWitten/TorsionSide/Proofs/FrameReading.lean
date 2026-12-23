/-
Reading in a frame and in space.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Manifold.LinearOrientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Vectors read in a frame

The coordinates of a field in a global frame, and the comparison of triples of space with a
frame through a linear map into an oriented space.

## Main definitions

* `SeibergWitten.TorsionSide.frameCoords`: the coordinates.

## Main results

* `SeibergWitten.TorsionSide.contMDiff_section_of_frameCoords`: fields with smooth coordinates.
* `SeibergWitten.TorsionSide.det_pos_of_isPositiveFrame`: positive triples.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Matrix Module

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (tripleProduct IsPositiveFrame)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Frame

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {e : Fin 3 → (x : P) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of a tangent vector in the frame. -/
def frameCoords (x : P) : TangentSpace (𝓡 3) x ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (he.toBasisAt (mem_univ x)).equivFun

theorem frameCoords_apply (x : P) (v : TangentSpace (𝓡 3) x) (j : Fin 3) :
    frameCoords he x v j = he.coeff j x v := by
  simp [frameCoords, IsLocalFrameOn.coeff]

theorem frameCoords_symm_apply (x : P) (c : Fin 3 → ℝ) :
    (frameCoords he x).symm c = ∑ j, c j • e j x := by
  rw [frameCoords, Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (he.toBasisAt_coe (mem_univ x) j)

/-- The coordinates of a field smooth at a point are smooth there. -/
theorem contMDiffAt_frameCoords {s : (x : P) → TangentSpace (𝓡 3) x} {x : P}
    (hs : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, s y⟩ : TangentBundle (𝓡 3) P)) x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun y => frameCoords he y (s y)) x := by
  refine (ContMDiffAt.comp x (g := fun p : TangentBundle (𝓡 3) P => fun j => he.coeff j p.1 p.2)
    (Manifold.contMDiff_frame_coeff_totalSpace he).contMDiffAt hs).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => funext fun j => frameCoords_apply he y (s y) j)

/-- A field with smooth coordinates is smooth. -/
theorem contMDiff_section_of_frameCoords {W : P → Fin 3 → ℝ}
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, (frameCoords he x).symm (W x)⟩ : TangentBundle (𝓡 3) P)) := by
  simp only [frameCoords_symm_apply]
  exact ContMDiff.sum_section fun j _ => ((contMDiff_pi_space.1 hW) j).smul_section
    fun x => (he.contMDiffOn j).contMDiffAt Filter.univ_mem

/-- The direction is a positive multiple of the coordinates. -/
theorem exists_direction_eq_smul (u : (x : P) → TangentSpace (𝓡 3) x) {x : P} (hx : u x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ direction he u x = c • frameCoords he x (u x) := by
  refine ⟨(Real.sqrt (∑ j, he.coeff j x (u x) ^ 2))⁻¹, inv_pos.2 (Real.sqrt_pos.2 ?_), ?_⟩
  · refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h0 => hx ?_
    refine (frameCoords he x).map_eq_zero_iff.1 (funext fun j => ?_)
    rw [frameCoords_apply]
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0.symm j (Finset.mem_univ j))
  · exact congrArg _ (funext fun j => (frameCoords_apply he x (u x) j).symm)

end Frame

/-- The triple product is the determinant in the standard basis. -/
theorem tripleProduct_eq_det (a : Fin 3 → E3) :
    tripleProduct (a 0) (a 1) (a 2) = (PiLp.basisFun 2 ℝ (Fin 3)).det a := by
  rw [Basis.det_apply, tripleProduct, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases j <;> simp [Basis.toMatrix_apply]

/-- The determinant of images under a linear map, through a basis. -/
theorem det_map_eq_mul {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin 3) ℝ V) (c : Basis (Fin 3) ℝ W) (S : W →ₗ[ℝ] V) (a : Fin 3 → W) :
    b.det (fun i => S (a i)) = b.det (fun i => S (c i)) * c.det a := by
  have h := congrFun (congrArg DFunLike.coe ((b.det.compLinearMap S).eq_smul_basis_det c)) a
  simpa using h

/-- Two frames which one linear map takes to positive frames are positive in each other. -/
theorem det_pos_of_isPositiveFrame {o : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    (T : E3 →ₗ[ℝ] E3) (b : Basis (Fin 3) ℝ E3) {s : Fin 3 → E3}
    (hb : IsPositiveFrame o fun i => T (b (Fin.cast finrank_euclideanSpace_fin i)))
    (hs : IsPositiveFrame o fun i => T (s (Fin.cast finrank_euclideanSpace_fin i))) :
    0 < b.det s := by
  induction o using Module.Ray.ind with
  | h f hf =>
    rw [Canon.isPositiveFrame_rayOfNeZero] at hb hs
    set b' := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) with hb'
    have h := congrFun (congrArg DFunLike.coe ((f.compLinearMap T).eq_smul_basis_det b'))
      (s ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))
    rw [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.compLinearMap_apply, hb', Basis.det_reindex, smul_eq_mul] at h
    have h1 : 0 < f (fun i => T (b' i)) := by simpa [hb'] using hb
    have h2 : 0 < f (fun i => T (b' i)) * b.det s := by
      refine lt_of_lt_of_eq hs (h.trans ?_)
      rfl
    exact pos_of_mul_pos_right h2 h1.le

end SeibergWitten.TorsionSide
