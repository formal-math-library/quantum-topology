/-
The open embedding of Euclidean space into the closed half-space.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean space as the open half-space

`EuclideanHalfSpace.expChart n` is the open partial homeomorphism from `EuclideanSpace ℝ (Fin n)`
to `EuclideanHalfSpace n` which applies the exponential to the coordinate `0`.  It is defined
everywhere, its image is the open half-space `{y | 0 < y 0}`, and it is smooth (indeed `C^k` for
every `k`) in both directions when read through the models `𝓡 n` and `𝓡∂ n`.  Composing the charts
of a boundaryless manifold with it turns the manifold into one modelled on the half-space.
-/

open scoped Manifold Topology ContDiff
open Set Function WithLp

noncomputable section

namespace EuclideanHalfSpace

variable (n : ℕ) [NeZero n]

/-- The open embedding of `EuclideanSpace ℝ (Fin n)` onto the open half-space which sends `x` to
the point with coordinate `0` equal to `exp (x 0)` and all other coordinates unchanged. -/
def expChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) where
  toFun x := ⟨toLp 2 (update x.ofLp 0 (Real.exp (x 0))), by simp [Real.exp_nonneg]⟩
  invFun y := toLp 2 (update y.1.ofLp 0 (Real.log (y.1 0)))
  source := univ
  target := {y | 0 < y.1 0}
  map_source' x _ := by simp [Real.exp_pos]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    by_cases h : i = 0
    · subst h; simp
    · simp [h]
  right_inv' y hy := by
    ext i
    by_cases h : i = 0
    · subst h; simp [Real.exp_log hy]
    · simp [h]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp <| (PiLp.continuous_ofLp 2 _).update 0 <|
      Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : i = 0
    · subst h
      simp only [update_self]
      refine Real.continuousOn_log.comp
        (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn) ?_
      intro y hy
      exact ne_of_gt hy
    · simp only [ne_eq, h, not_false_eq_true, update_of_ne]
      exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).continuousOn

@[simp]
theorem expChart_source : (expChart n).source = univ := rfl

@[simp]
theorem expChart_target : (expChart n).target = {y | 0 < y.1 0} := rfl

theorem expChart_apply (x : EuclideanSpace ℝ (Fin n)) :
    (expChart n x).1 = toLp 2 (update x.ofLp 0 (Real.exp (x 0))) := rfl

theorem expChart_symm_apply (y : EuclideanHalfSpace n) :
    (expChart n).symm y = toLp 2 (update y.1.ofLp 0 (Real.log (y.1 0))) := rfl

/-- Every value of `expChart` lies in the interior of the half-space. -/
theorem expChart_mem_interior (x : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ n) (expChart n x) ∈ interior (range (𝓡∂ n)) := by
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  simp [expChart, Real.exp_pos]

/-- Read through the models, `expChart` is `C^k`. -/
theorem contDiffOn_expChart (k : WithTop ℕ∞) :
    ContDiffOn ℝ k ((𝓡∂ n) ∘ expChart n ∘ (𝓡 n).symm) (range (𝓡 n)) := by
  refine ContDiff.contDiffOn ?_
  refine contDiff_euclidean.2 fun i => ?_
  by_cases h : i = 0
  · subst h
    simpa [expChart] using (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin n))).exp
  · simpa [expChart, h] using contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i)

/-- Read through the models, the inverse of `expChart` is `C^k` on the open half-space. -/
theorem contDiffOn_expChart_symm (k : WithTop ℕ∞) :
    ContDiffOn ℝ k ((𝓡 n) ∘ (expChart n).symm ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' (expChart n).target ∩ range (𝓡∂ n)) := by
  have hpos : ∀ z ∈ (𝓡∂ n).symm ⁻¹' (expChart n).target ∩ range (𝓡∂ n), 0 < z.ofLp 0 := by
    rintro z ⟨hz, hz'⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hz'
    simpa [modelWithCornersEuclideanHalfSpace_symm_apply, lt_max_iff] using hz
  have hsmooth : ContDiffOn ℝ k
      (fun z : EuclideanSpace ℝ (Fin n) => toLp 2 (update z.ofLp 0 (Real.log (z 0))))
      ((𝓡∂ n).symm ⁻¹' (expChart n).target ∩ range (𝓡∂ n)) := by
    refine contDiffOn_euclidean.2 fun i => ?_
    by_cases h : i = 0
    · subst h
      simp only [update_self]
      exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin n))).contDiffOn.log
        fun z hz => ne_of_gt (hpos z hz)
    · simp only [ne_eq, h, not_false_eq_true, update_of_ne]
      exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i)).contDiffOn
  refine hsmooth.congr fun z hz => ?_
  have h0 := hpos z hz
  ext i
  by_cases h : i = 0
  · subst h
    simp [expChart, modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left h0.le]
  · simp [expChart, modelWithCornersEuclideanHalfSpace_symm_apply, h]

end EuclideanHalfSpace
