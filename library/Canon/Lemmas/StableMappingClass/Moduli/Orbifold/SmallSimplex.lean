/-
Small positive simplices round the points of the domain of an orbifold chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Simplices

/-!
# Small positive simplices

A positive simplex, made small and moved to a point of the domain of an orbifold chart, represents
the complex orientation there.  Complex linear isomorphisms keep positive simplices positive.

## Main results

* `StableMappingClass.Moduli.affine_ne_zero`: the faces avoid the centre.
* `StableMappingClass.Moduli.isPositiveSimplexAtZero_comp`: linear isomorphisms.
* `StableMappingClass.Moduli.OrbifoldChart.exists_smallSimplex`: the simplices.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Module
open ModuliIntersectionData (IsPositiveSimplexAtZero)

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- The edges of a simplex in the real coordinates. -/
theorem det_edgeMatrix_eq (p : Fin (2 * d + 1) → (Fin d → ℂ)) : (edgeMatrix p).det =
    (EuclideanSpace.basisFun (Fin (2 * d)) ℝ).toBasis.det
      fun i => realCoord d (p i.succ - p 0) := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1

/-- The faces of a positive simplex avoid the centre. -/
theorem affine_ne_zero {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {t : stdSimplex ℝ (Fin (2 * d + 1))} (ht : ∃ i, t i = 0) : SingularSimplex.affine p t ≠ 0 := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨-, ⟨w, hw, hw1, hw0⟩, -⟩ := id hp
  intro h
  have : t = ⟨w, fun j => (hw j).le, hw1⟩ := eq_of_affine_eq hp (h.trans (by
    rw [affine_eq_sum_complex]
    exact hw0.symm))
  rw [this] at hi
  exact (hw i).ne' hi

/-- **Complex linear isomorphisms keep simplices positive.** -/
theorem isPositiveSimplexAtZero_comp {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p) (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (hA : ∀ j, A (p j) ∈ Metric.ball (0 : Fin d → ℂ) 1) :
    IsPositiveSimplexAtZero fun j => A (p j) := by
  obtain ⟨-, ⟨w, hw, hw1, hw0⟩, -⟩ := id hp
  refine ⟨hA, ⟨w, hw, hw1, ?_⟩, ?_⟩
  · rw [← map_zero A, ← hw0, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul A _ _).symm
  · change 0 < (edgeMatrix fun j => A (p j)).det
    have h : (fun i => realCoord d (A (p (Fin.succ i)) - A (p 0))) =
        ((realCoord d).toLinearEquiv.toLinearMap ∘ₗ
          A.toLinearEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
          (realCoord d).toLinearEquiv.symm.toLinearMap) ∘
          fun i => realCoord d (p (Fin.succ i) - p 0) := funext fun i => by
      change _ = realCoord d (A ((realCoord d).symm (realCoord d (p (Fin.succ i) - p 0))))
      rw [ContinuousLinearEquiv.symm_apply_apply, map_sub A]
    rw [det_edgeMatrix_eq, h, Basis.det_comp, ← det_edgeMatrix_eq]
    exact mul_pos (det_realCoord_conj_pos A) (det_edgeMatrix_pos hp)

variable {X : Type} [TopologicalSpace X]

/-- **Small positive simplices** represent the orientation: the simplex `q + r p` in the domain of a
chart. -/
theorem OrbifoldChart.exists_smallSimplex (c : OrbifoldChart d X) (q : c.source) {r : ℝ}
    (hr : 0 < r) {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p)
    (hsub : ∀ x ∈ Metric.ball (0 : Fin d → ℂ) 1, (q : Fin d → ℂ) + r • x ∈ c.source) :
    ∃ σ : C(stdSimplex ℝ (Fin (2 * d + 1)), c.source),
      (∀ t, (σ t : Fin d → ℂ) = q + r • SingularSimplex.affine p t) ∧
        c.orientation (Finsupp.single (SingularSimplex.ofMap σ) 1) q := by
  obtain ⟨σ, hσ, hor⟩ :=
    exists_ballSimplex (IsOpenEmbedding.id (X := Metric.ball (0 : Fin d → ℂ) 1)) hp
  let e := ballChart (id : Metric.ball (0 : Fin d → ℂ) 1 → _) IsOpenEmbedding.id
  let f : C(e.source, c.source) := ⟨fun x => ⟨q + r • (x : Fin d → ℂ), hsub x x.2⟩,
    by fun_prop⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext
    (smul_right_injective _ hr.ne' (add_left_cancel (congrArg Subtype.val h)))
  have hf0 : f ⟨0, e.zero_mem⟩ = q := Subtype.ext (by simp [f])
  obtain ⟨E, hE, hEe⟩ :=
    exists_chart_of_isLocalHomeomorph c.isOpenEmbedding_coord.isLocalHomeomorph q
  let A : EuclideanSpace ℝ (Fin (2 * d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
    (r • LinearMap.id).toAffineMap + AffineMap.const ℝ _ (realCoord d q)
  have h := IsOrientationCycleAt.singularChainPush_of_eventually_of_det_pos (hz := hor)
    (f := f) hf (by rwa [hf0]) hEe (A := A) (Filter.Eventually.of_forall fun x => ?_) (by
      have : A.linear = r • LinearMap.id := by simp [A]
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  · rw [hf0, singularChainPush_single] at h
    refine ⟨f.comp σ, fun t => ?_, h⟩
    change (q : Fin d → ℂ) + r • (σ t : Fin d → ℂ) = _
    rw [hσ]
  · change realCoord d (q + r • (x : Fin d → ℂ)) = r • realCoord d (x : Fin d → ℂ) + realCoord d q
    rw [map_add, _root_.map_smul, add_comm]

end StableMappingClass.Moduli
