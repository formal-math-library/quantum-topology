import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Maps of a tangent space to a manifold

Facts about maps used as examples and non-examples of tubular neighbourhoods of a point:

* `w ↦ w³` on the line is a smooth topological embedding whose differential vanishes at `0`;
* `z ↦ exp z - 1` on the complex plane, as a real map, is smooth with bijective differential
  everywhere, and it is not injective;
* the stereographic projection of a sphere from the antipode of `v` sends `v` to the origin.
-/

open scoped ContDiff Topology

namespace Manifold.PointTubularMaps

/-- `w ↦ w³` is strictly increasing. -/
theorem strictMono_cube : StrictMono (fun w : ℝ => w ^ 3) :=
  Odd.strictMono_pow (by decide)

/-- `w ↦ w³` is onto the line. -/
theorem surjective_cube : Function.Surjective (fun w : ℝ => w ^ 3) := by
  refine Continuous.surjective (by fun_prop) (Filter.tendsto_pow_atTop (by norm_num)) ?_
  have h : (fun w : ℝ => w ^ 3) = (fun w : ℝ => -w) ∘ (fun w : ℝ => w ^ 3) ∘ fun w : ℝ => -w := by
    funext w
    simp only [Function.comp_apply]
    ring
  rw [h]
  exact Filter.tendsto_neg_atTop_atBot.comp
    ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)

/-- `w ↦ w³` is a topological embedding of the line in itself, indeed a homeomorphism. -/
theorem isEmbedding_cube : Topology.IsEmbedding (fun w : ℝ => w ^ 3) := by
  refine strictMono_cube.isEmbedding_of_ordConnected ?_
  rw [surjective_cube.range_eq]
  exact Set.ordConnected_univ

/-- `w ↦ w³` is smooth. -/
theorem contDiff_cube : ContDiff ℝ ∞ (fun w : ℝ => w ^ 3) :=
  contDiff_id.pow 3

/-- The differential of `w ↦ w³` at `0` is zero. -/
theorem fderiv_cube_zero : fderiv ℝ (fun w : ℝ => w ^ 3) 0 = 0 := by
  have h : HasDerivAt (fun w : ℝ => w ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  rw [h.hasFDerivAt.fderiv]
  ext
  simp

/-- `z ↦ exp z - 1` is smooth as a map of the real plane. -/
theorem contDiff_exp_sub_one : ContDiff ℝ ∞ (fun z : ℂ => Complex.exp z - 1) :=
  (Complex.contDiff_exp (𝕜 := ℝ)).sub contDiff_const

/-- The real differential of `z ↦ exp z - 1` is onto at every point. -/
theorem surjective_fderiv_exp_sub_one (z : ℂ) :
    Function.Surjective (fderiv ℝ (fun z : ℂ => Complex.exp z - 1) z) := by
  have h := ((Complex.hasDerivAt_exp z).sub_const 1).hasFDerivAt.restrictScalars ℝ
  rw [h.fderiv]
  intro y
  refine ⟨y / Complex.exp z, ?_⟩
  simp [ContinuousLinearMap.toSpanSingleton_apply, div_mul_cancel₀ y (Complex.exp_ne_zero z)]

/-- `z ↦ exp z - 1` takes the value `0` at `0` and at `2πi`. -/
theorem not_injective_exp_sub_one : ¬ Function.Injective (fun z : ℂ => Complex.exp z - 1) := by
  intro h
  have h1 : (fun z : ℂ => Complex.exp z - 1) (2 * Real.pi * Complex.I) =
      (fun z : ℂ => Complex.exp z - 1) 0 := by
    simp [Complex.exp_two_pi_mul_I]
  have h2 := h h1
  have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact h3 h2

/-- Stereographic projection from the antipode `-v` sends `v` to the origin. -/
theorem stereographic'_neg_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (v : Metric.sphere (0 : E) 1) :
    stereographic' n (-v) v = 0 := by
  have h : (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere (-v))).repr
      (stereographic (norm_eq_of_mem_sphere (-v)) v) = 0 := by
    rw [stereographic_neg_apply]
    exact map_zero _
  exact h

end Manifold.PointTubularMaps
