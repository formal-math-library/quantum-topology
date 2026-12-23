import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Coordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The faces of an ideal tetrahedron are null

Where one coordinate vanishes lies in a Euclidean sphere or a vertical plane, so it has hyperbolic
measure zero.

## Main results

* `Canon.IdealTetrahedron.hyperbolicMeasure_wall`
-/

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexConjugate RealInnerProductSpace

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

/-- A level set of a non-zero linear function on Euclidean space is null. -/
theorem volume_level_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L : E →L[ℝ] ℝ) {w : E}
    (hw : L w ≠ 0) (c : ℝ) : volume {v | L v = c} = 0 := by
  have hset : {v | L v = c} =
      (fun v => v + -((c / L w) • w)) ⁻¹' (LinearMap.ker L.toLinearMap : Submodule ℝ E) := by
    ext v
    simp [div_mul_cancel₀ _ hw, add_neg_eq_zero]
  rw [hset, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun h => hw ?_
  exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : w ∈ LinearMap.ker L.toLinearMap)

/-- The zeros of a non-trivial quadratic function `α ‖v‖² + ⟪c, v⟫ + β` are null. -/
theorem volume_quadric_eq_zero {α β : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
    (h : ¬(α = 0 ∧ c = 0 ∧ β = 0)) :
    volume {v : EuclideanSpace ℝ (Fin 3) | α * ‖v‖ ^ 2 + ⟪c, v⟫ + β = 0} = 0 := by
  by_cases hα : α = 0
  · by_cases hc : c = 0
    · have hβ : β ≠ 0 := fun hβ => h ⟨hα, hc, hβ⟩
      simp [hα, hc, hβ]
    · refine measure_mono_null (fun v hv => ?_)
        (volume_level_eq_zero (innerSL ℝ c) (w := c) (fun h0 => hc ?_) (-β))
      · simp only [mem_ofPred_eq, hα, zero_mul, zero_add] at hv
        simp only [mem_ofPred_eq, innerSL_apply_apply]
        linarith
      · simpa using h0
  · set d := (2 * α)⁻¹ • c with hd
    refine measure_mono_null (fun v hv => ?_)
      (Measure.addHaar_sphere volume (-d) √(‖d‖ ^ 2 - β / α))
    simp only [mem_ofPred_eq] at hv
    have hsq : ‖v + d‖ ^ 2 = ‖d‖ ^ 2 - β / α := by
      rw [norm_add_sq_real, hd, real_inner_smul_right, real_inner_comm c v]
      field_simp
      linear_combination hv
    rw [mem_sphere_iff_norm, sub_neg_eq_add, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- A wall of an ideal tetrahedron has measure zero. -/
theorem hyperbolicMeasure_wall {v : Fin 4 → Fin 2 → ℂ} (hv : IsIndependent v) (k : Fin 4) :
    hyperbolicMeasure {p | pointCoord v p k = 0} = 0 := by
  set f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ := LinearMap.proj k ∘ₗ coord v
  set α := f !![1, 0; 0, 0]
  set β := f !![0, 0; 0, 1]
  set c : EuclideanSpace ℝ (Fin 3) :=
    !₂[f !![0, 1; 1, 0], f !![0, Complex.I; -Complex.I, 0], 0]
  have hne : ¬(α = 0 ∧ c = 0 ∧ β = 0) := by
    rintro ⟨ha, hc, hb⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hc
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hc
    simp [c] at h0 h1
    have hN : f (nullForm (v k)) = 1 := by simp [f, coord_nullForm hv]
    have hsum : nullForm (v k) = Complex.normSq (v k 0) • !![1, 0; 0, 0] +
        Complex.normSq (v k 1) • !![0, 0; 0, 1] +
        (v k 0 * conj (v k 1)).re • !![0, 1; 1, 0] +
        (v k 0 * conj (v k 1)).im • !![0, Complex.I; -Complex.I, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        simp [nullForm_apply, Complex.normSq_apply] <;> ring
    rw [hsum, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      show f !![1, 0; 0, 0] = 0 from ha, show f !![0, 0; 0, 1] = 0 from hb, h0, h1] at hN
    simp at hN
  have hmeas : MeasurableSet {p : UpperHalfSpace3 | pointCoord v p k = 0} :=
    (isClosed_eq ((continuous_apply k).comp (continuous_pointCoord v))
      continuous_const).measurableSet
  rw [hyperbolicMeasure_apply hmeas]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (volume_quadric_eq_zero hne))
  rintro _ ⟨p, hp, rfl⟩
  have hH : p.height • p.toHermitian = (‖p.toEuclidean‖ ^ 2) • !![1, 0; 0, 0] +
      (1 : ℝ) • !![0, 0; 0, 1] + p.base.re • !![0, 1; 1, 0] +
      p.base.im • !![0, Complex.I; -Complex.I, 0] := by
    have := p.height_pos.ne'
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [toHermitian, toEuclidean, ← Complex.ofReal_inv, ← Complex.ofReal_pow] <;>
      (field_simp; try simp)
  have h := congrArg f hH
  rw [map_smul, show f p.toHermitian = 0 from hp, smul_zero, map_add, map_add, map_add, map_smul,
    map_smul, map_smul, map_smul] at h
  simp only [mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp [c, toEuclidean] at h ⊢
  linear_combination -h

end Canon.IdealTetrahedron

end
