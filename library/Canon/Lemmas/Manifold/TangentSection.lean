/-
Sections of tangent bundles: continuity of linear combinations, left-invariant vector fields,
and the boundary of the Euclidean half-space.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tangent vectors along a map, invariant vector fields, and the half-space

## Continuity of linear combinations of tangent vectors along a map

Let `p : X → M` be a map from a topological space to a `C¹` manifold, and let `σ`, `τ` assign to
each `x : X` a tangent vector of `M` at `p x`.  If the two lifts `x ↦ (p x, σ x)` and
`x ↦ (p x, τ x)` of `p` to the tangent bundle are continuous, so is the lift given by any linear
combination `a x • σ x + b x • τ x` with continuous real coefficients.  The statements are given
within a set at a point, on a set, and globally, together with the special cases of a scalar
multiple and of the negative.  Two further criteria cover families of tangent vectors at a fixed
point, and the model space seen as a manifold over itself.

## Left-invariant vector fields

For a vector `v` of the Lie algebra of a Lie group `G`, Mathlib's `mulInvariantVectorField v`
is the vector field whose value at `g` is the image of `v` under the differential of the left
translation by `g`.  It is a continuous section of the tangent bundle, it vanishes nowhere
when `v ≠ 0`, and it depends linearly on `v`.

## The Euclidean half-space

The half-space `EuclideanHalfSpace n = {x | 0 ≤ x 0}` is a manifold with boundary over itself:
its boundary is the hyperplane `x 0 = 0`, the preferred chart is the inclusion, and, from a
boundary point, a short move along a vector `v` ends in the interior (resp. stays in the
half-space) exactly when `0 < v 0` (resp. `0 ≤ v 0`).
-/

open scoped Manifold Topology
open Set Bundle

namespace Manifold

section TangentSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X} {p : X → M}
  {σ τ : ∀ x : X, TangentSpace I (p x)} {a b : X → ℝ}

/-- If two lifts of `p : X → M` to the tangent bundle are continuous within `s` at `x₀`, then so
is the lift obtained from a linear combination of them whose coefficients are real functions
continuous within `s` at `x₀`. -/
theorem continuousWithinAt_tangent_smul_add_smul
    (hσ : ContinuousWithinAt (fun x => (⟨p x, σ x⟩ : TangentBundle I M)) s x₀)
    (hτ : ContinuousWithinAt (fun x => (⟨p x, τ x⟩ : TangentBundle I M)) s x₀)
    (ha : ContinuousWithinAt a s x₀) (hb : ContinuousWithinAt b s x₀) :
    ContinuousWithinAt (fun x => (⟨p x, a x • σ x + b x • τ x⟩ : TangentBundle I M)) s x₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hσ hτ ⊢
  obtain ⟨hp, hσ2⟩ := hσ
  obtain ⟨-, hτ2⟩ := hτ
  refine ⟨hp, ?_⟩
  set e := trivializationAt E (TangentSpace I) (p x₀) with he
  have key : ∀ x, p x ∈ e.baseSet →
      (e (⟨p x, a x • σ x + b x • τ x⟩ : TangentBundle I M)).2 =
        a x • (e (⟨p x, σ x⟩ : TangentBundle I M)).2 +
          b x • (e (⟨p x, τ x⟩ : TangentBundle I M)).2 := by
    intro x hx
    have h1 := Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hx
    have h2 : ∀ w : TangentSpace I (p x),
        (e (⟨p x, w⟩ : TangentBundle I M)).2 = e.linearMapAt ℝ (p x) w := by
      intro w; rw [h1]
    rw [h2, h2, h2, map_add, map_smul, map_smul]
  have hmem : ∀ᶠ x in 𝓝[s] x₀, p x ∈ e.baseSet :=
    hp (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (p x₀)))
  refine ((ha.smul hσ2).add (hb.smul hτ2)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmem] with x hx using key x hx
  · exact key x₀ (FiberBundle.mem_baseSet_trivializationAt' (p x₀))

/-- If two lifts of `p : X → M` to the tangent bundle are continuous on `s`, then so is the lift
obtained from a linear combination of them with coefficients continuous on `s`. -/
theorem continuousOn_tangent_smul_add_smul
    (hσ : ContinuousOn (fun x => (⟨p x, σ x⟩ : TangentBundle I M)) s)
    (hτ : ContinuousOn (fun x => (⟨p x, τ x⟩ : TangentBundle I M)) s)
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => (⟨p x, a x • σ x + b x • τ x⟩ : TangentBundle I M)) s :=
  fun x hx => continuousWithinAt_tangent_smul_add_smul (hσ x hx) (hτ x hx) (ha x hx) (hb x hx)

/-- If two lifts of `p : X → M` to the tangent bundle are continuous, then so is the lift obtained
from a linear combination of them with continuous real coefficients. -/
theorem continuous_tangent_smul_add_smul
    (hσ : Continuous (fun x => (⟨p x, σ x⟩ : TangentBundle I M)))
    (hτ : Continuous (fun x => (⟨p x, τ x⟩ : TangentBundle I M)))
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => (⟨p x, a x • σ x + b x • τ x⟩ : TangentBundle I M)) := by
  rw [← continuousOn_univ] at hσ hτ ha hb ⊢
  exact continuousOn_tangent_smul_add_smul hσ hτ ha hb

/-- If a lift of `p : X → M` to the tangent bundle is continuous on `s`, then so is its product
with a real function continuous on `s`. -/
theorem continuousOn_tangent_smul
    (hσ : ContinuousOn (fun x => (⟨p x, σ x⟩ : TangentBundle I M)) s) (ha : ContinuousOn a s) :
    ContinuousOn (fun x => (⟨p x, a x • σ x⟩ : TangentBundle I M)) s := by
  have h := continuousOn_tangent_smul_add_smul hσ hσ ha (continuousOn_const (c := (0 : ℝ)))
  simpa using h

/-- If a lift of `p : X → M` to the tangent bundle is continuous on `s`, then so is the lift by
the opposite tangent vectors. -/
theorem continuousOn_tangent_neg
    (hσ : ContinuousOn (fun x => (⟨p x, σ x⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun x => (⟨p x, -σ x⟩ : TangentBundle I M)) s := by
  have h := continuousOn_tangent_smul hσ (continuousOn_const (c := (-1 : ℝ)))
  simpa using h

/-- If a lift of `p : X → M` to the tangent bundle is continuous, then so is the lift by the
opposite tangent vectors. -/
theorem continuous_tangent_neg
    (hσ : Continuous (fun x => (⟨p x, σ x⟩ : TangentBundle I M))) :
    Continuous (fun x => (⟨p x, -σ x⟩ : TangentBundle I M)) := by
  rw [← continuousOn_univ] at hσ ⊢
  exact continuousOn_tangent_neg hσ

/-- A family of tangent vectors at one fixed point `y`, viewed in the tangent bundle, is
continuous on `s` exactly when it is continuous on `s` as a family of vectors of the tangent
space at `y`. -/
theorem continuousOn_tangent_const_base_iff {y : M} {σ : X → TangentSpace I y} :
    ContinuousOn (fun a => (⟨y, σ a⟩ : TangentBundle I M)) s ↔ ContinuousOn σ s :=
  (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I) y).continuousOn_iff.symm

/-- On the model space `H`, seen as a manifold over itself, a lift `a ↦ (p a, σ a)` to the
tangent bundle is continuous on `s` exactly when `p` and the vector part `σ : X → E` are. -/
theorem continuousOn_tangent_modelSpace_iff {p : X → H} {σ : X → E} :
    ContinuousOn (fun a => (⟨p a, σ a⟩ : TangentBundle I H)) s ↔
      ContinuousOn p s ∧ ContinuousOn σ s := by
  rw [(tangentBundleModelSpaceHomeomorph I).isInducing.continuousOn_iff]
  constructor
  · intro h
    exact ⟨continuous_fst.comp_continuousOn h, continuous_snd.comp_continuousOn h⟩
  · intro h
    exact h.1.prodMk h.2

/-- On the model space `H`, seen as a manifold over itself, a vector field with vector part
`V : H → E` is a continuous section of the tangent bundle exactly when `V` is continuous. -/
theorem continuous_tangent_modelSpace_iff {V : H → E} :
    Continuous (fun x => (⟨x, V x⟩ : TangentBundle I H)) ↔ Continuous V := by
  rw [← continuousOn_univ, continuousOn_tangent_modelSpace_iff, continuousOn_univ,
    continuousOn_univ]
  exact ⟨fun h => h.2, fun h => ⟨continuous_id, h⟩⟩

end TangentSection

section InvariantVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]

/-- A left-invariant vector field on a Lie group is a continuous section of the tangent bundle. -/
theorem continuous_mulInvariantVectorField (v : GroupLieAlgebra I G) :
    Continuous (fun g : G => (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G)) :=
  (contMDiff_mulInvariantVectorField v).continuous

/-- The left-invariant vector field of a nonzero vector of the Lie algebra has no zeros: the
differential of a left translation is invertible. -/
theorem mulInvariantVectorField_ne_zero {v : GroupLieAlgebra I G} (hv : v ≠ 0) (g : G) :
    mulInvariantVectorField v g ≠ 0 := by
  intro h0
  apply hv
  have M : minSmoothness ℝ 3 ≠ 0 := lt_of_lt_of_le (by simp) le_minSmoothness |>.ne'
  have A : mfderiv I I ((fun x : G => g⁻¹ * x) ∘ (fun x => g * x)) 1 =
      ContinuousLinearMap.id _ _ := by
    have : (fun x : G => g⁻¹ * x) ∘ (fun x => g * x) = id := by ext x; simp
    rw [this, id_eq, mfderiv_id]
  rw [mfderiv_comp (I' := I) _ (contMDiff_mul_left.contMDiffAt.mdifferentiableAt M)
    (contMDiff_mul_left.contMDiffAt.mdifferentiableAt M)] at A
  have B := congrArg (fun L => L v) A
  simp only [ContinuousLinearMap.comp_apply] at B
  have h0' : mfderiv I I (fun x : G => g * x) 1 v = 0 := h0
  rw [h0', map_zero] at B
  exact B.symm

omit [LieGroup I (minSmoothness ℝ 3) G] in
/-- The left-invariant vector field of a linear combination of two vectors of the Lie algebra is
the same linear combination of their left-invariant vector fields, at every point. -/
theorem mulInvariantVectorField_smul_add_smul (a b : ℝ) (v w : GroupLieAlgebra I G) (g : G) :
    mulInvariantVectorField (a • v + b • w) g =
      a • mulInvariantVectorField v g + b • mulInvariantVectorField w g := by
  rw [mulInvariantVectorField_add, mulInvariantVectorField_smul, mulInvariantVectorField_smul]
  rfl

omit [LieGroup I (minSmoothness ℝ 3) G] in
/-- The left-invariant vector field of `-v` is the opposite of the left-invariant vector field
of `v`, at every point. -/
theorem mulInvariantVectorField_neg (v : GroupLieAlgebra I G) (g : G) :
    mulInvariantVectorField (-v) g = -mulInvariantVectorField v g :=
  map_neg (mfderiv I I (fun x : G => g * x) 1) v

end InvariantVectorField

section HalfSpace

variable {n : ℕ} [NeZero n]

/-- A point of the half-space `{x | 0 ≤ x 0}` lies on its boundary exactly when its coordinate of
index `0` vanishes. -/
theorem euclideanHalfSpace_mem_boundary_iff (x : EuclideanHalfSpace n) :
    x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) ↔ x.1 0 = 0 := by
  change (𝓡∂ n).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [chartAt_self_eq, eq_comm]

/-- In the half-space, the preferred extended chart at a point sends the point to itself, as a
vector of the ambient Euclidean space. -/
theorem extChartAt_euclideanHalfSpace_self (x : EuclideanHalfSpace n) :
    extChartAt (𝓡∂ n) x x = x.1 := by
  simp [chartAt_self_eq]

/-- From a boundary point `x` of the half-space, the points `x + t • v` lie in the interior of
the half-space for all small `t > 0` exactly when `0 < v 0`. -/
theorem eventually_add_smul_mem_interior_range_iff (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt (𝓡∂ n) x x + t • v ∈ interior (range (𝓡∂ n))) ↔
      0 < v 0 := by
  rw [extChartAt_euclideanHalfSpace_self, interior_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro h
    obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, zero_add] at ht
    exact (mul_pos_iff_of_pos_left ht0').1 ht
  · intro hv
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, zero_add]
    exact mul_pos ht0 hv

/-- From a boundary point `x` of the half-space, the points `x - t • v` lie in the interior of
the half-space for all small `t > 0` exactly when `v 0 < 0`. -/
theorem eventually_sub_smul_mem_interior_range_iff (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt (𝓡∂ n) x x - t • v ∈ interior (range (𝓡∂ n))) ↔
      v 0 < 0 := by
  have h := eventually_add_smul_mem_interior_range_iff x hx (-v)
  simp only [smul_neg, ← sub_eq_add_neg, PiLp.neg_apply, neg_pos] at h
  exact h

/-- From a boundary point `x` of the half-space, the points `x + t • v` stay in the half-space
for all small `t > 0` exactly when `0 ≤ v 0`. -/
theorem eventually_add_smul_mem_range_iff (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt (𝓡∂ n) x x + t • v ∈ range (𝓡∂ n)) ↔ 0 ≤ v 0 := by
  rw [extChartAt_euclideanHalfSpace_self, range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro h
    obtain ⟨t, ht, ht0⟩ := (h.and self_mem_nhdsWithin).exists
    have ht0' : (0 : ℝ) < t := ht0
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, zero_add] at ht
    exact (mul_nonneg_iff_of_pos_left ht0').1 ht
  · intro hv
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, zero_add]
    exact mul_nonneg ht0.le hv

/-- From a boundary point `x` of the half-space, the points `x - t • v` stay in the half-space
for all small `t > 0` exactly when `v 0 ≤ 0`. -/
theorem eventually_sub_smul_mem_range_iff (x : EuclideanHalfSpace n) (hx : x.1 0 = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt (𝓡∂ n) x x - t • v ∈ range (𝓡∂ n)) ↔ v 0 ≤ 0 := by
  have h := eventually_add_smul_mem_range_iff x hx (-v)
  simp only [smul_neg, ← sub_eq_add_neg, PiLp.neg_apply, Left.nonneg_neg_iff] at h
  exact h

end HalfSpace

end Manifold
