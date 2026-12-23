import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The plane in the two-sphere by stereographic projection from the south pole

The inverse of stereographic projection from the south pole, `(x + i y) / (1 + z) = w`, is a
smooth immersion of the plane in the sphere; the origin goes to the north pole.
-/

noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace Canon.SpherePlane

/-- The point of the sphere with stereographic coordinate `w` from the south pole, in space. -/
def embedding (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2)), 2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2)),
    (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))]

lemma denominator_pos (w : EuclideanSpace ℝ (Fin 2)) : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity

lemma embedding_mem (w : EuclideanSpace ℝ (Fin 2)) :
    embedding w ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := denominator_pos w
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [embedding, Fin.sum_univ_three]
  field_simp
  ring

/-- The point of the sphere with stereographic coordinate `w` from the south pole. -/
def point (w : EuclideanSpace ℝ (Fin 2)) : UnitSphere 2 := ⟨embedding w, embedding_mem w⟩

lemma contDiff_embedding : ContDiff ℝ ∞ embedding := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp [embedding] <;>
    exact ContDiff.div (by fun_prop) (by fun_prop) fun w ↦ (denominator_pos w).ne'

lemma contMDiff_point : ContMDiff (𝓡 2) (𝓡 2) ∞ point := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_embedding.contMDiff.codRestrict_sphere embedding_mem

/-- Stereographic projection from the south pole, in space. -/
def projection (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0 / (1 + v 2), v 1 / (1 + v 2)]

lemma one_add_embedding (w : EuclideanSpace ℝ (Fin 2)) :
    1 + embedding w 2 = 2 / (1 + (w 0 ^ 2 + w 1 ^ 2)) := by
  have h := denominator_pos w
  simp [embedding]
  field_simp
  ring

lemma projection_embedding (w : EuclideanSpace ℝ (Fin 2)) : projection (embedding w) = w := by
  have h := denominator_pos w
  ext i
  fin_cases i <;> simp [projection, one_add_embedding] <;> simp [embedding] <;> field_simp

/-- A point of the sphere off the south pole is the point of its stereographic coordinate. -/
lemma embedding_projection {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (h : v 2 ≠ -1) :
    embedding (projection v) = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_three] at this
    simpa using this.symm
  have h2 : 1 + v 2 ≠ 0 := fun e => h (by linarith)
  have hd : 1 + ((v 0 / (1 + v 2)) ^ 2 + (v 1 / (1 + v 2)) ^ 2) = 2 / (1 + v 2) := by
    field_simp
    linear_combination hsq
  ext i
  fin_cases i <;> simp [embedding, projection, hd] <;> field_simp
  linear_combination -hsq

/-- The differential of the parametrisation kills no vector but zero. -/
lemma differential_point_ne_zero (w v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    (differential (𝓡 2) (𝓡 2) point w v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have hd : DifferentiableAt ℝ projection (embedding w) := by
    have h1 : 1 + embedding w 2 ≠ 0 := by
      rw [one_add_embedding]
      exact (div_pos two_pos (denominator_pos w)).ne'
    refine differentiableAt_euclidean.2 fun i ↦ ?_
    fin_cases i <;> simp [projection] <;> fun_prop (disch := exact h1)
  have he := (contDiff_embedding.differentiable (by simp) w).hasFDerivAt
  have hid := (hd.hasFDerivAt.comp w he).unique
    ((hasFDerivAt_id w).congr_of_eventuallyEq (.of_forall fun u ↦ projection_embedding u))
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 3))
      (n := 2)).mdifferentiableAt (x := point w) (by simp))
    (contMDiff_point.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  have h0 : fderiv ℝ embedding w v = 0 := by
    refine (DFunLike.congr_fun hc v).trans ?_
    show mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val (point w)
      (differential (𝓡 2) (𝓡 2) point w v) = 0
    rw [h]
    exact map_zero _
  refine hv ((DFunLike.congr_fun hid v).symm.trans ?_)
  show fderiv ℝ projection (embedding w) (fderiv ℝ embedding w v) = 0
  rw [h0, map_zero]

lemma connectedSpace : ConnectedSpace (UnitSphere 2) := by
  refine Subtype.connectedSpace (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by norm_num : 1 < 3)

end Canon.SpherePlane

end
