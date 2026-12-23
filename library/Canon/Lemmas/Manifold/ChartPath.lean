/-
Straight paths in a chart of a manifold, and paths in manifolds modelled on a closed half-space.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Straight paths in a chart

For a point `x` of a manifold `M` and a vector `v` of the model vector space, the straight path
`t ↦ φ⁻¹(φ x + t v)` in the preferred chart `φ` at `x` is smooth where it is defined and leaves
`x` with velocity `v` (`Manifold.contMDiffOn_chartPath`, `Manifold.mfderivWithin_chartPath`).

For a manifold `W` modelled on the closed half-space `{y | 0 ≤ y 0}` of `ℝᵐ` this gives the
paths that a vector at a boundary point admits:

* `Manifold.exists_boundary_path`: a vector with `v 0 = 0` at a boundary point is the velocity of
  a path in the boundary;
* `Manifold.exists_path_Ico`: a vector with `0 ≤ v 0` is the velocity of a path that starts at
  the point;
* `Manifold.zero_le_mfderivWithin_apply_zero`: conversely the velocity of a path that starts at
  a boundary point has `0 ≤ v 0`;
* `Manifold.exists_reversed_path`: a path run backwards has the opposite velocity, which gives
  the paths that end at the point.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The straight path through `x` with velocity `v`, in the preferred chart at `x`:
`t ↦ φ⁻¹(φ x + t v)`. -/
noncomputable def chartPath (I : ModelWithCorners ℝ E H) (x : M) (v : E) (t : ℝ) : M :=
  (extChartAt I x).symm (extChartAt I x x + t • v)

/-- The straight path `chartPath I x v` is at `x` at time `0`. -/
@[simp] theorem chartPath_zero (x : M) (v : E) : chartPath I x v 0 = x := by
  simp [chartPath]

/-- The straight path in the chart stays in the domain of the chart for the times of a set `s`
close to `0`, if it stays in the range of the model for the times of `s`. -/
theorem exists_forall_mem_target (x : M) (v : E) {s : Set ℝ}
    (hs : ∀ t ∈ s, extChartAt I x x + t • v ∈ range I) :
    ∃ ε > (0 : ℝ), ∀ t ∈ s ∩ Ioo (-ε) ε, extChartAt I x x + t • v ∈ (extChartAt I x).target := by
  have hcont : Continuous fun t : ℝ => extChartAt I x x + t • v := by fun_prop
  have htend : Tendsto (fun t : ℝ => extChartAt I x x + t • v) (𝓝[s] 0)
      (𝓝[range I] (extChartAt I x x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hs⟩
    have h := hcont.continuousAt (x := (0 : ℝ))
    simp only [ContinuousAt, zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmem := htend (extChartAt_target_mem_nhdsWithin (I := I) x)
  rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨u, hu, hus⟩ := hmem
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨ε, hε, fun t ht => hus ⟨hεu ?_, ht.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ht.2

variable [IsManifold I ∞ M]

/-- The straight path in the chart is smooth on every set of times at which it stays in the
domain of the chart. -/
theorem contMDiffOn_chartPath (x : M) (v : E) {J : Set ℝ}
    (hJ : ∀ t ∈ J, extChartAt I x x + t • v ∈ (extChartAt I x).target) :
    ContMDiffOn 𝓘(ℝ) I ∞ (chartPath I x v) J := by
  have ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => extChartAt I x x + t • v := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).comp ha.contMDiffOn hJ

/-- The velocity at time `0` of the straight path in the chart with velocity `v` is `v`, on every
set of times with a unique derivative at `0` on which the path stays in the domain of the
chart. -/
theorem mfderivWithin_chartPath (x : M) (v : E) {J : Set ℝ} (h0 : (0 : ℝ) ∈ J)
    (hJ : ∀ t ∈ J, extChartAt I x x + t • v ∈ (extChartAt I x).target)
    (hU : UniqueDiffWithinAt ℝ J 0) :
    mfderivWithin 𝓘(ℝ) I (chartPath I x v) J 0 (1 : ℝ) = v := by
  have hmd : MDifferentiableWithinAt 𝓘(ℝ) I (chartPath I x v) J 0 :=
    (contMDiffOn_chartPath x v hJ 0 h0).mdifferentiableWithinAt (by simp)
  have hder : HasFDerivWithinAt (fun t : ℝ => extChartAt I x x + t • v)
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) J 0 := by
    have h1 : HasFDerivAt (fun t : ℝ => t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const v
    exact (h1.const_add _).hasFDerivWithinAt
  have hcongr : fderivWithin ℝ (extChartAt I x ∘ chartPath I x v) J 0 =
      fderivWithin ℝ (fun t : ℝ => extChartAt I x x + t • v) J 0 := by
    refine fderivWithin_congr (fun t ht => ?_) ?_
    · simp only [Function.comp_apply, chartPath]
      exact (extChartAt I x).right_inv (hJ t ht)
    · simp
  have key : fderivWithin ℝ (extChartAt I x ∘ chartPath I x v) J 0 (1 : ℝ) = v := by
    rw [hcongr, hder.fderivWithin hU]
    simp
  rw [hmd.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, preimage_id, id, modelWithCornersSelf_coe, range_id,
    inter_univ, chartPath_zero]
  exact key

omit [IsManifold I ∞ M] in
/-- The velocity of a path within a set of times is the derivative of the path read in the
preferred chart at its point. -/
theorem mfderivWithin_path_apply_one {p : ℝ → M} {J : Set ℝ} {t₀ : ℝ}
    (hp : MDifferentiableWithinAt 𝓘(ℝ) I p J t₀) :
    (mfderivWithin 𝓘(ℝ) I p J t₀ (1 : ℝ) : E) =
      fderivWithin ℝ (fun t => extChartAt I (p t₀) (p t)) J t₀ (1 : ℝ) := by
  rw [hp.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, preimage_id, id, modelWithCornersSelf_coe, range_id,
    inter_univ]
  rfl

omit [IsManifold I ∞ M] in
/-- A path that is differentiable within a set of times is differentiable there when read in
the preferred chart at its point. -/
theorem differentiableWithinAt_path {p : ℝ → M} {J : Set ℝ} {t₀ : ℝ}
    (hp : MDifferentiableWithinAt 𝓘(ℝ) I p J t₀) :
    DifferentiableWithinAt ℝ (fun t => extChartAt I (p t₀) (p t)) J t₀ := by
  have h := hp.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, preimage_id, id, modelWithCornersSelf_coe, range_id,
    inter_univ] at h
  exact h

omit [IsManifold I ∞ M] in
/-- Reversing the time of a path reverses its velocity at time `0`. -/
theorem mfderivWithin_comp_neg_apply_one {p : ℝ → M} {J : Set ℝ}
    (hp : MDifferentiableWithinAt 𝓘(ℝ) I p J 0)
    (hq : MDifferentiableWithinAt 𝓘(ℝ) I (fun t => p (-t)) (-J) 0) :
    (mfderivWithin 𝓘(ℝ) I (fun t => p (-t)) (-J) 0 (1 : ℝ) : E) =
      -(mfderivWithin 𝓘(ℝ) I p J 0 (1 : ℝ) : E) := by
  rw [mfderivWithin_path_apply_one hq, mfderivWithin_path_apply_one hp]
  simp only [neg_zero]
  rw [fderivWithin_comp_neg (f := fun t => extChartAt I (p 0) (p t))]
  simp only [neg_neg, neg_zero]
  rfl

omit [IsManifold I ∞ M] in
/-- A smooth path on a set `J` of times through `x` with velocity `v` at time `0`, run
backwards, is a smooth path on `-J` through `x` with velocity `-v`. -/
theorem exists_reversed_path {x : M} {v : E} {J : Set ℝ} (h0 : (0 : ℝ) ∈ J)
    (h : ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ p J ∧ p 0 = x ∧
      (mfderivWithin 𝓘(ℝ) I p J 0 (1 : ℝ) : E) = v) :
    ∃ q : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ q (-J) ∧ q 0 = x ∧
      (mfderivWithin 𝓘(ℝ) I q (-J) 0 (1 : ℝ) : E) = -v := by
  obtain ⟨p, hp, hp0, hpv⟩ := h
  have hneg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => -t) (-J) :=
    (contMDiff_iff_contDiff.2 contDiff_neg).contMDiffOn
  have hq : ContMDiffOn 𝓘(ℝ) I ∞ (fun t => p (-t)) (-J) := hp.comp hneg fun t ht => ht
  have h0' : (0 : ℝ) ∈ -J := by simpa using h0
  refine ⟨fun t => p (-t), hq, by simpa using hp0, ?_⟩
  rw [mfderivWithin_comp_neg_apply_one ((hp 0 h0).mdifferentiableWithinAt (by simp))
    ((hq 0 h0').mdifferentiableWithinAt (by simp)), hpv]
  rfl

end General

section HalfSpace

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]

/-- In the preferred chart at a boundary point of a manifold modelled on the closed half-space
`{y | 0 ≤ y 0}`, the coordinate `0` of the point vanishes. -/
theorem extChartAt_apply_zero_of_isBoundaryPoint {x : W} (hx : (𝓡∂ m).IsBoundaryPoint x) :
    (extChartAt (𝓡∂ m) x x) 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    at hx
  exact hx.symm

/-- The coordinate `0` of every value of a chart of a manifold modelled on the closed half-space
is nonnegative. -/
theorem zero_le_extChartAt_apply_zero (x y : W) : 0 ≤ (extChartAt (𝓡∂ m) x y) 0 := by
  have hr : extChartAt (𝓡∂ m) x y ∈ range (𝓡∂ m) := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
      ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe]
    exact mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  exact hr

/-- The velocity at time `0` of a path `[0, ε) → W` that starts at a boundary point of a
manifold modelled on the closed half-space `{y | 0 ≤ y 0}` has a nonnegative coordinate `0`:
read in the chart, the coordinate `0` of the path is nowhere negative and vanishes at time
`0`. -/
theorem zero_le_mfderivWithin_apply_zero {p : ℝ → W} {ε : ℝ} (hε : 0 < ε)
    (hp : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0)
    (hb : (𝓡∂ m).IsBoundaryPoint (p 0)) :
    0 ≤ @id (EuclideanSpace ℝ (Fin m)) (mfderivWithin 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0 (1 : ℝ)) 0 := by
  show 0 ≤ (mfderivWithin 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin m)).ofLp 0
  rw [mfderivWithin_path_apply_one hp]
  set g : ℝ → EuclideanSpace ℝ (Fin m) := fun t => extChartAt (𝓡∂ m) (p 0) (p t) with hg
  have hg0 : (g 0) 0 = 0 := extChartAt_apply_zero_of_isBoundaryPoint hb
  have hd : DifferentiableWithinAt ℝ g (Ico 0 ε) 0 := differentiableWithinAt_path hp
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin m)
  have hderiv : HasDerivWithinAt (fun t => (g t) 0)
      ((fderivWithin ℝ g (Ico 0 ε) 0 (1 : ℝ)) 0) (Ico 0 ε) 0 := by
    have h1 : HasFDerivWithinAt (ℓ ∘ g) (ℓ.comp (fderivWithin ℝ g (Ico 0 ε) 0)) (Ico 0 ε) 0 :=
      ℓ.hasFDerivAt.comp_hasFDerivWithinAt 0 hd.hasFDerivWithinAt
    exact h1.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hset : Ico (0 : ℝ) ε \ {0} = Ioo 0 ε := by
    ext t
    simp only [Set.mem_sdiff, mem_Ico, mem_singleton_iff, mem_Ioo]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2⟩,
      fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
  rw [hset] at hderiv
  have hnebot : (𝓝[Ioo 0 ε] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hε]
    infer_instance
  refine ge_of_tendsto hderiv (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
  rw [slope_def_field, hg0, sub_zero, sub_zero]
  exact div_nonneg (zero_le_extChartAt_apply_zero _ _) ht.1.le

variable [IsManifold (𝓡∂ m) ∞ W]

/-- A point of a straight path in the chart at a boundary point whose velocity has vanishing
coordinate `0` is a boundary point. -/
theorem chartPath_mem_boundary {x : W} {v : EuclideanSpace ℝ (Fin m)}
    (hx0 : (extChartAt (𝓡∂ m) x x) 0 = 0) (hv : v 0 = 0) {t : ℝ}
    (ht : extChartAt (𝓡∂ m) x x + t • v ∈ (extChartAt (𝓡∂ m) x).target) :
    chartPath (𝓡∂ m) x v t ∈ (𝓡∂ m).boundary W := by
  have hy : chartPath (𝓡∂ m) x v t ∈ (chartAt (EuclideanHalfSpace m) x).source := by
    have := (extChartAt (𝓡∂ m) x).map_target ht
    rwa [extChartAt_source] at this
  have hval : (chartAt (EuclideanHalfSpace m) x).extend (𝓡∂ m) (chartPath (𝓡∂ m) x v t) =
      extChartAt (𝓡∂ m) x x + t • v := (extChartAt (𝓡∂ m) x).right_inv ht
  show (𝓡∂ m).IsBoundaryPoint (chartPath (𝓡∂ m) x v t)
  rw [ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) hy, hval]
  refine ⟨subset_closure ht, fun hint => ?_⟩
  have h1 : extChartAt (𝓡∂ m) x x + t • v ∈ interior (range (𝓡∂ m)) :=
    interior_mono (extChartAt_target_subset_range x) hint
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  have h2 : (0 : ℝ) < (extChartAt (𝓡∂ m) x x + t • v) 0 := h1
  rw [PiLp.add_apply, PiLp.smul_apply, hx0, hv, smul_zero, add_zero] at h2
  exact lt_irrefl _ h2

/-- At a boundary point `x` of a smooth manifold modelled on the closed half-space
`{y | 0 ≤ y 0}`, every vector `v` with `v 0 = 0` is the velocity at time `0` of a smooth path
`(-ε, ε) → W` that passes through `x` at time `0` and stays in the boundary. -/
theorem exists_boundary_path {x : W} (hx : (𝓡∂ m).IsBoundaryPoint x)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v 0 = 0) :
    ∃ ε > (0 : ℝ), ∃ p : ℝ → W, ContMDiffOn 𝓘(ℝ) (𝓡∂ m) ∞ p (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, p t ∈ (𝓡∂ m).boundary W) ∧ p 0 = x ∧
      (mfderiv 𝓘(ℝ) (𝓡∂ m) p 0 (1 : ℝ) : EuclideanSpace ℝ (Fin m)) = v := by
  have hx0 := extChartAt_apply_zero_of_isBoundaryPoint hx
  obtain ⟨ε, hε, hεt⟩ := exists_forall_mem_target (I := 𝓡∂ m) x v (s := univ) (fun t _ => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (extChartAt (𝓡∂ m) x x + t • v) 0
    rw [PiLp.add_apply, PiLp.smul_apply, hx0, hv, smul_zero, add_zero])
  have hJ : ∀ t ∈ Ioo (-ε) ε,
      extChartAt (𝓡∂ m) x x + t • v ∈ (extChartAt (𝓡∂ m) x).target :=
    fun t ht => hεt t ⟨mem_univ t, ht⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨ε, hε, chartPath (𝓡∂ m) x v, contMDiffOn_chartPath x v hJ,
    fun t ht => chartPath_mem_boundary hx0 hv (hJ t ht), chartPath_zero x v, ?_⟩
  rw [← mfderivWithin_of_isOpen isOpen_Ioo h0]
  exact mfderivWithin_chartPath x v h0 hJ (isOpen_Ioo.uniqueDiffWithinAt h0)

/-- At a point `x` of a smooth manifold modelled on the closed half-space `{y | 0 ≤ y 0}`, every
vector `v` with `0 ≤ v 0` is the velocity at time `0` of a smooth path `[0, ε) → W` that starts
at `x`. -/
theorem exists_path_Ico (x : W) {v : EuclideanSpace ℝ (Fin m)} (hv : 0 ≤ v 0) :
    ∃ ε > (0 : ℝ), ∃ p : ℝ → W, ContMDiffOn 𝓘(ℝ) (𝓡∂ m) ∞ p (Ico 0 ε) ∧ p 0 = x ∧
      (mfderivWithin 𝓘(ℝ) (𝓡∂ m) p (Ico 0 ε) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin m)) = v := by
  obtain ⟨ε, hε, hεt⟩ := exists_forall_mem_target (I := 𝓡∂ m) x v (s := Ici 0) (fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    have ht0 : (0 : ℝ) ≤ t := ht
    show (0 : ℝ) ≤ (extChartAt (𝓡∂ m) x x + t • v) 0
    rw [PiLp.add_apply, PiLp.smul_apply]
    exact add_nonneg (zero_le_extChartAt_apply_zero x x) (mul_nonneg ht0 hv))
  have hset : Ici (0 : ℝ) ∩ Ioo (-ε) ε = Ico 0 ε := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith, h.2⟩⟩
  rw [hset] at hεt
  exact ⟨ε, hε, chartPath (𝓡∂ m) x v, contMDiffOn_chartPath x v hεt, chartPath_zero x v,
    mfderivWithin_chartPath x v ⟨le_rfl, hε⟩ hεt (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩)⟩

end HalfSpace

end Manifold
