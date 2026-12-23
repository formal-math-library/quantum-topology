/-
Points of a projective space from their homogeneous coordinates.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Charts.Pair
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety

/-!
# Points of a projective space from their homogeneous coordinates

## Main results

* `Supplements.eq_of_homogeneousCoord_eq_smul`: points with proportional homogeneous coordinates
  are equal.
* `Supplements.exists_continuous_homogeneousCoord`: points depend continuously on their
  homogeneous coordinates.
* `Supplements.pluckerCoord_eq_sum_homogeneousCoord`: the Plücker coordinates of a point.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions.WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

variable {n : ℕ}

/-- A point of a projective space is known from its homogeneous coordinates up to a factor. -/
theorem eq_of_homogeneousCoord_eq_smul
    {W W' : Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0} {φ χ}
    (hφ : W.1.IsCoframe φ) (hχ : W'.1.IsCoframe χ) {c : ℂ}
    (h : homogeneousCoord φ = c • homogeneousCoord χ) : W = W' := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact homogeneousCoord_ne_zero hφ (by rw [h, zero_smul])
  have h0 : φ 0 = c • χ 0 := (Pi.basisFun ℂ (Fin n)).ext fun j => by
    simpa [homogeneousCoord] using congrFun h j
  refine Prod.ext (Grassmannian.ext (hφ.symm.trans (Eq.trans (iInf_congr fun i => ?_) hχ)))
    (eq_of_isCoframe (isCoframe_fin_zero _ 0) (isCoframe_fin_zero _ 0))
  rw [Subsingleton.elim i 0, h0, LinearMap.ker_smul _ _ hc]

/-- Vectors that depend continuously on a parameter are the homogeneous coordinates of points that
depend continuously on it. -/
theorem exists_continuous_homogeneousCoord {T : Type*} [TopologicalSpace T] {v : T → Fin n → ℂ}
    (hv : Continuous v) (h0 : ∀ t, v t ≠ 0) :
    ∃ p : T → Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0, Continuous p ∧
      ∀ t, (p t).1.IsCoframe (rowForm fun _ => v t) := by
  choose p hp using fun t => exists_homogeneousCoord_eq (h0 t)
  exact ⟨p, (continuous_of_isCoframe (A := fun t => Matrix.of fun _ => v t)
    (continuous_pi fun _ => hv) fun t => rowForm_eq_rowForms _ ▸ hp t).prodMk
      (continuous_of_isCoframe (continuous_const (y := 0)) fun _ => isCoframe_fin_zero _ _), hp⟩

/-- The Plücker coordinates of a point are the linear combinations of its homogeneous
coordinates. -/
theorem pluckerCoord_eq_sum_homogeneousCoord (φ : Fin 1 → Dual ℂ (Fin n → ℂ))
    (v : Fin 1 → Fin n → ℂ) : pluckerCoord φ v = ∑ k, v 0 k * homogeneousCoord φ k := by
  rw [pluckerCoord, Matrix.det_fin_one, Matrix.of_apply, LinearMap.pi_apply_eq_sum_univ (φ 0)]
  exact Finset.sum_congr rfl fun k _ => congrArg (v 0 k * φ 0 ·) (funext fun j => by
    rw [Pi.single_apply, if_congr eq_comm rfl rfl])

end Supplements
