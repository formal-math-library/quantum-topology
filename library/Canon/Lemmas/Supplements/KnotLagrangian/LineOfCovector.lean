/-
The line over which the conifold transition sends a covector.
-/
import Canon.Lemmas.Geometry.Conifold.Basic

/-!
# The line of a covector

The conifold transition sends a non-zero covector of the three-sphere over a point of the projective
line, a unit vector of `ℝ³`.  For the covectors at one point of the sphere this is an isometry from
the directions of the covectors to the unit vectors.

## Main results

* `Supplements.fst_conifoldMap`: the unit vector in coordinates.
* `Supplements.fst_conifoldMap_dotProduct`: the scalar product of the unit vectors of two
  covectors at the same point.
-/

open ConifoldTransition Matrix Real
open scoped RealInnerProductSpace

namespace Supplements

/-- The line over which a covector is sent. -/
theorem fst_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : (conifoldMap a).1 = ‖a.2‖⁻¹ •
      ![a.1 0 * a.2 3 - a.1 3 * a.2 0 + (a.1 1 * a.2 2 - a.1 2 * a.2 1),
        a.1 0 * a.2 2 - a.1 2 * a.2 0 - (a.1 1 * a.2 3 - a.1 3 * a.2 1),
        a.1 0 * a.2 1 - a.1 1 * a.2 0 + (a.1 2 * a.2 3 - a.1 3 * a.2 2)] := by
  have hT := sum_normSq_coneLift ha hp
  obtain ⟨g, hg, hpg⟩ : ∃ g : ℝ, 0 < g ∧ ‖a.2‖ = g ^ 2 :=
    ⟨√‖a.2‖, sqrt_pos.2 (norm_pos_iff.2 hp), (sq_sqrt (norm_nonneg a.2)).symm⟩
  rw [hpg, coneLift] at hT
  rw [conifoldMap_eq ha hp, coneLift, hpg]
  funext k
  simp only [columnLine, hT]
  fin_cases k <;>
    simp [Fin.sum_univ_two, quadricMatrix, conePoint, hpg, sqrt_sq hg.le, Complex.normSq_apply] <;>
    field_simp <;> ring

/-- **The directions of the covectors** at a point of the sphere go isometrically to the unit
vectors of the lines. -/
theorem fst_conifoldMap_dotProduct {q p p' : EuclideanSpace ℝ (Fin 4)}
    (hp : (q, p) ∈ cotangentSphere) (hp' : (q, p') ∈ cotangentSphere) (h : p ≠ 0) (h' : p' ≠ 0) :
    (conifoldMap (q, p)).1 ⬝ᵥ (conifoldMap (q, p')).1 = ‖p‖⁻¹ * ‖p'‖⁻¹ * ⟪p, p'⟫ := by
  have h1 := EuclideanSpace.real_norm_sq_eq q
  have h2 := hp.2
  have h3 := hp'.2
  rw [hp.1, one_pow, Fin.sum_univ_four] at h1
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial] at h2 h3
  rw [fst_conifoldMap hp h, fst_conifoldMap hp' h', smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_four,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-(p 0 * p' 0 + p 1 * p' 1 + p 2 * p' 2 + p 3 * p' 3)) * h1 -
    (p' 0 * q 0 + p' 1 * q 1 + p' 2 * q 2 + p' 3 * q 3) * h2

end Supplements
