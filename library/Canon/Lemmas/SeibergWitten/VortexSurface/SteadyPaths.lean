/-
Paths of functions that come to rest, as bounded paths of continuous functions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# The limits of paths that come to rest

Let a path of functions on a closed three-manifold come to rest.  It is a bounded path of continuous
functions.  If it has limits at every point, then it converges with its derivatives.

## Main definition

* `SeibergWitten.VortexSurface.IsSteady.boundedPath`: the path of continuous functions.

## Main results

* `SeibergWitten.VortexSurface.IsSteady.tendsSmoothly`: **the limits.**
* `SeibergWitten.VortexSurface.IsSteady.continuous_boundedPath`: families of paths.
-/

open Filter MonopoleFloer Set
open scoped BoundedContinuousFunction ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface.IsSteady

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → Y → F} {g : Y → F}

section Path

variable [CompactSpace Y]

/-- A path that comes to rest as a bounded path of continuous functions. -/
def boundedPath (h : IsSteady e f) : ℝ →ᵇ C(Y, F) where
  toFun t := ⟨f t, h.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)⟩
  continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ h.contMDiff.continuous
  map_bounded' := by
    obtain ⟨C, hC⟩ := h.exists_norm_le []
    have hC' (t : ℝ) (y : Y) : ‖f t y‖ ≤ |C| := (hC t y).trans (le_abs_self C)
    refine ⟨|C| + |C|, fun s t => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      ((ContinuousMap.norm_le _ (abs_nonneg C)).2 (hC' s))
      ((ContinuousMap.norm_le _ (abs_nonneg C)).2 (hC' t)))

@[simp]
theorem boundedPath_apply (h : IsSteady e f) (t : ℝ) (y : Y) : h.boundedPath t y = f t y := rfl

/-- Families of paths which are Lipschitz in the parameter. -/
theorem continuous_boundedPath {f : unitInterval → ℝ → Y → F} (h : ∀ r, IsSteady e (f r)) {C : ℝ}
    (hC : ∀ r r' t y, ‖f r t y - f r' t y‖ ≤ C * |(r : ℝ) - r'|) :
    Continuous fun r => (h r).boundedPath := by
  refine (LipschitzWith.of_dist_le' (K := |C|) fun r r' => ?_).continuous
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  refine (ContinuousMap.dist_le (by positivity)).2 fun y => ?_
  rw [dist_eq_norm]
  exact (hC r r' t y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))

end Path

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The reversed time. -/
theorem neg_time (h : IsSteady e f) : IsSteady e fun t => f (-t) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f (-p.1) p.2 :=
    h.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  refine ⟨⟨h1, fun l => (h.exists_norm_le l).imp fun C hC t y => ?_⟩,
    h.exists_velocity.imp fun δ hδ => ⟨hδ.1, fun l => (hδ.2 l).imp fun C hC p _ => ?_⟩⟩
  · rw [norm_pathDerivs_neg_time he h.contMDiff]
    exact hC _ _
  · change ‖pathDerivs e (pathDerivs e (fun t => f (-t)) [0]) l p.1 p.2‖ ≤
      C * Real.exp (-(δ * |p.1|))
    rw [← pathDerivs_append, norm_pathDerivs_neg_time he h.contMDiff, pathDerivs_append,
      ← abs_neg p.1]
    exact hC (-p.1, p.2) trivial

variable [CompactSpace Y] [CompleteSpace F] {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)

/-- The late limit of a path that comes to rest. -/
private theorem tendsSmoothly_atTop (h : IsSteady e f)
    (hg : ∀ y, Tendsto (fun t => f t y) atTop (𝓝 (g y))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g ∧ TendsSmoothly e atTop f g := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_velocity
  obtain ⟨x, hx, h2⟩ := exists_tendsSmoothly he (f := f) h.contMDiff hδ fun w => by
    obtain ⟨C, hC⟩ := h1 (w.map Fin.succ)
    refine ⟨C, fun t ht y => ?_⟩
    simpa only [pathDerivs_map_succ, pathDeriv_unit_zero, abs_of_nonneg ht] using hC (t, y) trivial
  have h3 : x = g := funext fun y => by
    refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun ε hε => ?_) (hg y)
    filter_upwards [h2 [] ε hε] with t ht
    rw [dist_eq_norm]
    exact ht y
  exact h3 ▸ ⟨hx, h2⟩

include hl

/-- **The limit of a path that comes to rest** is smooth, and the derivatives converge. -/
theorem tendsSmoothly (h : IsSteady e f) (hg : ∀ y, Tendsto (fun t => f t y) l (𝓝 (g y))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ g ∧ TendsSmoothly e l f g := by
  rcases hl with rfl | rfl
  · exact h.tendsSmoothly_atTop he hg
  obtain ⟨h1, h2⟩ := (h.neg_time he).tendsSmoothly_atTop he (g := g) fun y =>
    (hg y).comp tendsto_neg_atTop_atBot
  exact ⟨h1, fun w ε hε => by simpa using tendsto_neg_atBot_atTop.eventually (h2 w ε hε)⟩

theorem tendsto_boundedPath (h : IsSteady e f) {g : C(Y, F)}
    (hg : ∀ y, Tendsto (fun t => f t y) l (𝓝 (g y))) : Tendsto h.boundedPath l (𝓝 g) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(h.tendsSmoothly he hl hg).2 [] ε hε] with t ht
  refine (ContinuousMap.dist_lt_iff hε).2 fun y => ?_
  rw [dist_eq_norm]
  exact ht y

/-- The derivatives converge to those of the limit. -/
theorem tendsto_pathDeriv_unit (h : IsSteady e f) (hg : ∀ y, Tendsto (fun t => f t y) l (𝓝 (g y)))
    (k : Fin 4) (y : Y) : Tendsto (fun t => VortexSurface.pathDeriv e f t y (unit k)) l
      (𝓝 (VortexSurface.pathDeriv e (fun _ => g) 0 y (unit k))) := by
  revert k
  refine Fin.cases ?_ fun k => ?_
  · obtain ⟨δ, hδ, h1⟩ := h.exists_velocity
    obtain ⟨C, hC⟩ := h1 []
    have h2 : Tendsto (fun t : ℝ => |t|) l atTop := by
      rcases hl with rfl | rfl
      exacts [tendsto_abs_atTop_atTop, tendsto_abs_atBot_atTop]
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h2.const_mul_atTop hδ)).const_mul C
    rw [mul_zero] at h3
    have h4 : VortexSurface.pathDeriv e (fun _ => g) 0 y (unit 0) = 0 := by
      simp [pathDeriv_unit_zero]
    rw [h4]
    exact squeeze_zero_norm (fun t => hC (t, y) trivial) h3
  · simp only [pathDeriv_unit_succ]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(h.tendsSmoothly he hl hg).2 [k] ε hε] with t ht
    rw [dist_eq_norm]
    exact ht y

end SeibergWitten.VortexSurface.IsSteady
