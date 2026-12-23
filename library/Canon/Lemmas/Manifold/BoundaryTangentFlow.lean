/-
The flow of a vector field tangent to the boundary of a compact manifold with boundary.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Canon.Lemmas.Analysis.FlowInvariance
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.ChartPath
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The flow of a field tangent to the boundary

Let `W` be a smooth manifold modelled on the closed half-space and `v` a continuously
differentiable vector field on `W` whose coordinate `0` vanishes at the boundary points: the field
is tangent to the boundary.  In a chart the field, put constant outside a small box, is a bounded
Lipschitz field of the whole space that leaves the closed half-space invariant, so it has a local
flow.  On a compact `W` the local flows give a flow for all times, continuous in time and initial
point together.

## Main results

* `Manifold.tangentCoordChange_apply_zero`: tangency to the boundary can be read in any chart.
* `Manifold.exists_continuous_flow_of_tangent`: the global flow.
-/

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter

namespace Manifold

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- A point whose coordinate `0` in some chart vanishes is a boundary point, and conversely. -/
theorem isBoundaryPoint_iff_extChartAt_apply_zero {x₀ z : W}
    (hz : z ∈ (extChartAt (𝓡∂ n) x₀).source) :
    (𝓡∂ n).IsBoundaryPoint z ↔ (extChartAt (𝓡∂ n) x₀ z) 0 = 0 := by
  have hsrc : z ∈ (chartAt (EuclideanHalfSpace n) x₀).source := by
    rwa [extChartAt_source] at hz
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x₀)
      hsrc]
  change extChartAt (𝓡∂ n) x₀ z ∈ interior (extChartAt (𝓡∂ n) x₀).target ↔ _
  constructor
  · intro h h0
    have h1 := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ n) x₀) h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
    exact (ne_of_gt (show (0 : ℝ) < (extChartAt (𝓡∂ n) x₀ z) 0 from h1)) h0
  · intro h0
    have hpos : 0 < (extChartAt (𝓡∂ n) x₀ z) 0 :=
      lt_of_le_of_ne (zero_le_extChartAt_apply_zero x₀ z) (Ne.symm h0)
    have hr : range (𝓡∂ n) ∈ 𝓝 (extChartAt (𝓡∂ n) x₀ z) := by
      rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hr]
    exact extChartAt_target_mem_nhdsWithin' hz

/-- A vector at a boundary point whose coordinate `0` vanishes in the preferred chart at that
point has vanishing coordinate `0` in every chart. -/
theorem tangentCoordChange_apply_zero {x₀ z : W} (hz : z ∈ (extChartAt (𝓡∂ n) x₀).source)
    (hzb : (𝓡∂ n).IsBoundaryPoint z) {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) :
    (tangentCoordChange (𝓡∂ n) z x₀ z v) 0 = 0 := by
  set ψ := extChartAt (𝓡∂ n) z with hψ
  set φ := extChartAt (𝓡∂ n) x₀ with hφ
  have hz0 := extChartAt_apply_zero_of_isBoundaryPoint hzb
  have hline : ∀ t : ℝ, ψ z + t • v ∈ range (𝓡∂ n) := by
    intro t
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (ψ z + t • v) 0
    rw [PiLp.add_apply, PiLp.smul_apply, hz0, hv, smul_zero, add_zero]
  obtain ⟨ε, hε, hεt⟩ := exists_forall_mem_target (I := 𝓡∂ n) z v (s := univ) fun t _ => hline t
  have hder : HasDerivAt (fun t : ℝ => φ (ψ.symm (ψ z + t • v)))
      (tangentCoordChange (𝓡∂ n) z x₀ z v) 0 := by
    have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ n)
      ⟨mem_extChartAt_source z, hz⟩
    have h2 : HasDerivAt (fun t : ℝ => ψ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ψ z)
    have h1' : HasFDerivWithinAt (φ ∘ ψ.symm) (tangentCoordChange (𝓡∂ n) z x₀ z) (range (𝓡∂ n))
        ((fun t : ℝ => ψ z + t • v) 0) := by
      show HasFDerivWithinAt _ _ _ (ψ z + (0 : ℝ) • v)
      rw [zero_smul, add_zero]
      exact h1
    exact h1'.comp_hasDerivAt 0 h2 (Eventually.of_forall hline)
  have hcont : ContinuousAt (fun t : ℝ => ψ.symm (ψ z + t • v)) 0 := by
    have hc := (contMDiffOn_chartPath (I := 𝓡∂ n) z v (J := Ioo (-ε) ε)
      fun t ht => hεt t ⟨mem_univ t, ht⟩).continuousOn
    exact hc.continuousAt (Ioo_mem_nhds (by linarith) hε)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (φ (ψ.symm (ψ z + t • v))) 0 = 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ψ.symm (ψ z + t • v) ∈ φ.source := by
      refine hcont.preimage_mem_nhds ?_
      rw [zero_smul, add_zero, ψ.left_inv (mem_extChartAt_source z)]
      exact (isOpen_extChartAt_source x₀).mem_nhds hz
    filter_upwards [h1, Ioo_mem_nhds (show -ε < (0 : ℝ) by linarith) hε] with t ht htε
    exact (isBoundaryPoint_iff_extChartAt_apply_zero ht).1
      (chartPath_mem_boundary hz0 hv (hεt t ⟨mem_univ t, htε⟩))
  have h0 : HasDerivAt (fun t : ℝ => (φ (ψ.symm (ψ z + t • v))) 0)
      ((tangentCoordChange (𝓡∂ n) z x₀ z v) 0) 0 :=
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      0 hder
  exact h0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

section Box

/-- The coordinatewise clamp of a point into the box `{y | a i ≤ y i ≤ b i}`. -/
noncomputable def clampBox (a b : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => max (a i) (min (b i) (y i))

omit [NeZero n] in
/-- Clamping into a box does not increase distances. -/
theorem lipschitzWith_clampBox (a b : Fin n → ℝ) : LipschitzWith 1 (clampBox a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  simp only [clampBox, Real.dist_eq]
  refine (abs_max_sub_max_le_max (a i) _ (a i) _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max (b i) _ (b i) _).trans (max_le (by simp) le_rfl)

omit [NeZero n] in
/-- A point of a box is its own clamp. -/
theorem clampBox_of_mem {a b : Fin n → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≤ y i) (hb : ∀ i, y i ≤ b i) : clampBox a b y = y := by
  refine PiLp.ext fun i => ?_
  simp only [clampBox]
  rw [min_eq_right (hb i), max_eq_right (ha i)]

end Box

/-- Solutions of a Lipschitz field whose coordinate `0` vanishes on the hyperplane `y 0 = 0` do
not leave the closed half-space. -/
theorem nonneg_of_isSol {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hK : LipschitzWith K w) (h0 : ∀ y : EuclideanSpace ℝ (Fin n), y 0 = 0 → (w y) 0 = 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : LipschitzFlow.IsSol (fun _ => w) x)
    (hx0 : 0 ≤ x 0 0) (t : ℝ) : 0 ≤ x t 0 := by
  have main : ∀ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      LipschitzWith K w → (∀ y : EuclideanSpace ℝ (Fin n), y 0 = 0 → (w y) 0 = 0) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), LipschitzFlow.IsSol (fun _ => w) x → 0 ≤ x 0 0 →
        ∀ t, 0 ≤ t → 0 ≤ x t 0 := by
    intro w K hK h0 x hx hx0 t ht
    have hS : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
      isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
    refine FlowInvariance.mem_of_subtangent hK hS (fun q hq => ?_) hx.continuous.continuousOn
      (fun s _ => (hx s).hasDerivWithinAt) hx0 t ⟨ht, le_rfl⟩
    refine ⟨fun s => q + s • w q, by simp, ?_,
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w q)).const_add q :
        HasDerivAt (fun s : ℝ => q + s • w q) (w q) 0).hasDerivWithinAt⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ q 0 from hq) with hq0 | hq0
    · filter_upwards with s
      show (0 : ℝ) ≤ (q + s • w q) 0
      rw [PiLp.add_apply, PiLp.smul_apply, h0 q hq0.symm, smul_zero, add_zero, ← hq0]
    · have hc : Tendsto (fun s : ℝ => q 0 + s * (w q) 0) (𝓝 0) (𝓝 (q 0)) := by
        have hcc : Continuous fun s : ℝ => q 0 + s * (w q) 0 :=
          (continuous_const (y := q 0)).add (continuous_mul_const ((w q) 0))
        exact hcc.tendsto' 0 (q 0) (by simp)
      have h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ (q + s • w q) 0 :=
        (hc.eventually (lt_mem_nhds hq0)).mono fun s hs => by simpa using le_of_lt hs
      exact nhdsWithin_le_nhds h
  rcases le_total 0 t with ht | ht
  · exact main w K hK h0 x hx hx0 t ht
  · have h := main (fun y => -w y) K hK.neg (fun y hy => by simp [h0 y hy]) (fun s => x (-s))
      hx.neg (by simpa using hx0) (-t) (neg_nonneg.2 ht)
    simpa using h

variable {v : (x : W) → TangentSpace (𝓡∂ n) x}

/-- A vector field read in the chart at `x₀`. -/
noncomputable def chartField (v : (x : W) → TangentSpace (𝓡∂ n) x) (x₀ : W)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  tangentCoordChange (𝓡∂ n) ((extChartAt (𝓡∂ n) x₀).symm y) x₀
    ((extChartAt (𝓡∂ n) x₀).symm y) (v ((extChartAt (𝓡∂ n) x₀).symm y))

/-- The chart reading of a continuously differentiable field is Lipschitz near the point. -/
theorem exists_lipschitzOnWith_chartField
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (x₀ : W) : ∃ K, ∃ S ∈ 𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x₀ x₀),
      S ⊆ (extChartAt (𝓡∂ n) x₀).target ∧ LipschitzOnWith K (chartField v x₀) S := by
  have h := hv x₀
  rw [contMDiffAt_iff] at h
  obtain ⟨K, S, hS, hlip⟩ : ∃ K, ∃ S ∈ 𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x₀ x₀),
      LipschitzOnWith K (chartField v x₀) S :=
    h.2.snd.exists_lipschitzOnWith (𝓡∂ n).convex_range
  exact ⟨K, S ∩ (extChartAt (𝓡∂ n) x₀).target,
    inter_mem hS (extChartAt_target_mem_nhdsWithin x₀), inter_subset_right,
    hlip.mono inter_subset_left⟩

set_option backward.isDefEq.respectTransparency false in
/-- A curve that stays in the target of a chart and solves there the chart reading of a field is
an integral curve of it.  The curve may run in the boundary. -/
theorem isMIntegralCurveOn_extChartAt_symm {x₀ : W} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ t ∈ s, HasDerivAt f (chartField v x₀ (f t)) t ∧
      f t ∈ (extChartAt (𝓡∂ n) x₀).target) :
    IsMIntegralCurveOn ((extChartAt (𝓡∂ n) x₀).symm ∘ f) v s := by
  intro t ht
  set φ := extChartAt (𝓡∂ n) x₀ with hφ
  set z : W := φ.symm (f t) with hz
  obtain ⟨hd, htar⟩ := hf t ht
  have hsrc : z ∈ φ.source := φ.map_target htar
  have hmem : ∀ᶠ r in 𝓝 t, f r ∈ φ.target := eventually_of_mem (hs.mem_nhds ht) fun r hr =>
    (hf r hr).2
  have hcont : ContinuousAt (φ.symm ∘ f) t := by
    have h1 : ContinuousWithinAt φ.symm φ.target (f t) := continuousOn_extChartAt_symm x₀ _ htar
    exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hd.continuousAt, hmem⟩)
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨hcont, HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt (𝓡∂ n) z ∘ φ.symm) ∘ f) (v z) t
  have hzz : z ∈ (extChartAt (𝓡∂ n) z).source := mem_extChartAt_source z
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ n) (x := x₀) (y := z) (z := z)
    ⟨hsrc, hzz⟩
  rw [← hφ, hz, φ.right_inv htar, ← hz] at h1
  have h2 : HasDerivAt ((extChartAt (𝓡∂ n) z ∘ φ.symm) ∘ f)
      (tangentCoordChange (𝓡∂ n) x₀ z z (chartField v x₀ (f t))) t :=
    h1.comp_hasDerivAt t hd (hmem.mono fun r hr => extChartAt_target_subset_range x₀ hr)
  convert h2 using 1
  show v z = tangentCoordChange (𝓡∂ n) x₀ z z (tangentCoordChange (𝓡∂ n) z x₀ z (v z))
  rw [tangentCoordChange_comp ⟨⟨hzz, hsrc⟩, hzz⟩, tangentCoordChange_self hzz]

/-- Two integral curves of a continuously differentiable field that agree at one time of an open
interval agree on it; they may run in the boundary. -/
theorem eqOn_Ioo_of_isMIntegralCurveOn [T2Space W]
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    {γ γ' : ℝ → W} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (hγ' : IsMIntegralCurveOn γ' v (Ioo a b)) (h : γ t₀ = γ' t₀) :
    EqOn γ γ' (Ioo a b) := by
  suffices hsub : Ioo a b ⊆ {t | γ t = γ' t} ∩ Ioo a b from fun t ht => (hsub ht).1
  refine isPreconnected_Ioo.subset_of_closure_inter_subset ?_ ⟨t₀, ht₀, h, ht₀⟩ ?_
  · rw [isOpen_iff_mem_nhds]
    rintro t₁ ⟨ht₁, ht₁'⟩
    have hmem := Ioo_mem_nhds ht₁'.1 ht₁'.2
    set x₀ := γ t₁ with hx₀
    set φ := extChartAt (𝓡∂ n) x₀ with hφ
    obtain ⟨K, S, hS, hST, hlip⟩ := exists_lipschitzOnWith_chartField hv x₀
    have hnear : ∀ {g : ℝ → W}, IsMIntegralCurveOn g v (Ioo a b) → g t₁ = x₀ →
        ∀ᶠ t in 𝓝 t₁, t ∈ Ioo a b ∧ g t ∈ φ.source ∧ φ (g t) ∈ S ∧
          HasDerivAt (φ ∘ g) (chartField v x₀ (φ (g t))) t := by
      intro g hg hg0
      have hc : ContinuousAt g t₁ := (hg.continuousWithinAt ht₁').continuousAt hmem
      have hd := (hg.isMIntegralCurveAt hmem).eventually_hasDerivAt
      rw [hg0] at hd
      have h1 : ∀ᶠ t in 𝓝 t₁, g t ∈ φ.source :=
        hc.preimage_mem_nhds (by rw [hg0]; exact extChartAt_source_mem_nhds x₀)
      have h2 : Tendsto (fun t => φ (g t)) (𝓝 t₁) (𝓝[range (𝓡∂ n)] (φ x₀)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
        · have hc2 : ContinuousAt φ (g t₁) := hg0 ▸ continuousAt_extChartAt x₀
          have := hc2.tendsto.comp hc.tendsto
          rwa [hg0] at this
        · rw [hφ, extChartAt_coe]
          exact mem_range_self _
      filter_upwards [hmem, h1, h2 hS, hd] with t ht ht1 ht2 ht3
      refine ⟨ht, ht1, ht2, ?_⟩
      rw [chartField, φ.left_inv ht1]
      exact ht3
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hnear hγ rfl).and (hnear hγ' ht₁.symm))
    rw [Real.ball_eq_Ioo] at hball
    have heq : EqOn (φ ∘ γ) (φ ∘ γ') (Ioo (t₁ - δ) (t₁ + δ)) :=
      ODE_solution_unique_of_mem_Ioo (v := fun _ => chartField v x₀) (s := fun _ => S)
        (fun _ _ => hlip) (show t₁ ∈ Ioo (t₁ - δ) (t₁ + δ) from ⟨by linarith, by linarith⟩)
        (fun t ht => ⟨(hball t ht).1.2.2.2, (hball t ht).1.2.2.1⟩)
        (fun t ht => ⟨(hball t ht).2.2.2.2, (hball t ht).2.2.2.1⟩)
        (by simp only [Function.comp_apply, ← hx₀, ht₁.symm])
    filter_upwards [Ioo_mem_nhds (show t₁ - δ < t₁ by linarith) (show t₁ < t₁ + δ by linarith)]
      with t ht
    exact ⟨φ.injOn (hball t ht).1.2.1 (hball t ht).2.2.1 (heq ht), (hball t ht).1.1⟩
  · rintro s ⟨hs, hs'⟩
    refine ⟨?_, hs'⟩
    have hc : ContinuousAt γ s :=
      (hγ.continuousWithinAt hs').continuousAt (Ioo_mem_nhds hs'.1 hs'.2)
    have hc' : ContinuousAt γ' s :=
      (hγ'.continuousWithinAt hs').continuousAt (Ioo_mem_nhds hs'.1 hs'.2)
    have hne : (𝓝[{t | γ t = γ' t} ∩ Ioo a b] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{t | γ t = γ' t} ∩ Ioo a b] s)
      (hc.mono_left nhdsWithin_le_nhds) (hc'.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : t ∈ {t | γ t = γ' t} ∩ Ioo a b) => ht.1)

/-- The local flow of a field tangent to the boundary, near any point. -/
theorem exists_local_flow_of_tangent
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) (x₀ : W) :
    ∃ U : Set W, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > (0 : ℝ), ∃ θ : ℝ → W → W,
      (∀ x ∈ U, θ 0 x = x) ∧
      (∀ x ∈ U, IsMIntegralCurveOn (fun t => θ t x) v (Ioo (-δ) δ)) ∧
      ContinuousOn (fun p : ℝ × W => θ p.1 p.2) (Ioo (-δ) δ ×ˢ U) := by
  set φ := extChartAt (𝓡∂ n) x₀ with hφ
  set c := φ x₀ with hc
  obtain ⟨K, S, hS, hST, hlip⟩ := exists_lipschitzOnWith_chartField hv x₀
  obtain ⟨O, hO, hcO, hOS⟩ := mem_nhdsWithin.1 hS
  -- a box about the point, inside the half-space, on which the field is Lipschitz
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO c hcO
  have hc0 : 0 ≤ c 0 := zero_le_extChartAt_apply_zero x₀ x₀
  obtain ⟨r, hr, hrρ, hrc⟩ : ∃ r : ℝ, 0 < r ∧ r * (n + 1) < ρ ∧ (0 < c 0 → r < c 0) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases eq_or_lt_of_le hc0 with h | h
    · exact ⟨ρ / (2 * (n + 1)), by positivity, by field_simp; linarith,
        fun h' => absurd h h'.ne⟩
    · refine ⟨min (ρ / (2 * (n + 1))) (c 0 / 2), lt_min (by positivity) (by linarith), ?_,
        fun _ => (min_le_right _ _).trans_lt (by linarith)⟩
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le).trans_lt ?_
      field_simp
      linarith
  set a : Fin n → ℝ := fun i => if i = 0 then max 0 (c i - r) else c i - r with ha
  set b : Fin n → ℝ := fun i => c i + r with hb
  have hab : ∀ i, c i - r ≤ a i ∧ a i ≤ c i := fun i => by
    by_cases h : i = 0
    · subst h
      simp only [ha, if_pos]
      exact ⟨le_max_right _ _, max_le hc0 (by linarith)⟩
    · simp only [ha, if_neg h]
      exact ⟨le_rfl, by linarith⟩
  have hin : ∀ y, clampBox a b y ∈ Metric.ball c ρ := by
    intro y
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    refine lt_of_le_of_lt ?_ hrρ
    rw [Real.sqrt_le_left (by positivity)]
    have hterm : ∀ i, dist ((clampBox a b y) i) (c i) ^ 2 ≤ r ^ 2 := fun i => by
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      simp only [clampBox, hb, Real.dist_eq, abs_le]
      refine ⟨by linarith [(hab i).1, le_max_left (a i) (min (c i + r) (y i))], ?_⟩
      have : max (a i) (min (c i + r) (y i)) ≤ c i + r :=
        max_le (by linarith [(hab i).2]) (min_le_left _ _)
      linarith
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [sq_nonneg r, Nat.cast_nonneg (α := ℝ) n, mul_nonneg (mul_nonneg
      (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) n)) (sq_nonneg r)]
  have hbox : ∀ y, clampBox a b y ∈ S := by
    intro y
    refine hOS ⟨hρO (hin y), ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (clampBox a b y) 0
    simp only [clampBox, ha, if_pos]
    exact le_max_of_le_left (le_max_left _ _)
  set w := fun y => chartField v x₀ (clampBox a b y) with hw
  have hwlip : LipschitzWith K w := by
    intro y z
    refine (hlip (hbox y) (hbox z)).trans ?_
    gcongr
    simpa using lipschitzWith_clampBox a b y z
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ y, ‖w y‖ ≤ C := by
    set c' := clampBox a b c
    refine ⟨⟨‖w c‖ + K * (2 * ρ), by positivity⟩, fun y => ?_⟩
    have h1 := hlip.dist_le_mul _ (hbox y) _ (hbox c)
    have h2 : dist (clampBox a b y) c' ≤ 2 * ρ := by
      have hy := Metric.mem_ball.1 (hin y)
      have hc' := Metric.mem_ball.1 (hin c)
      linarith [dist_triangle_right (clampBox a b y) c' c]
    have h3 : ‖w y - w c‖ ≤ K * (2 * ρ) := by
      rw [← dist_eq_norm]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    show ‖w y‖ ≤ ‖w c‖ + K * (2 * ρ)
    linarith [norm_le_insert' (w y) (w c)]
  -- the local flow stays in the half-space
  have hlipt : ∀ _ : ℝ, LipschitzWith K w := fun _ => hwlip
  have hcontt : ∀ x, Continuous fun _ : ℝ => w x := fun _ => continuous_const
  set Φ := LipschitzFlow.flow (v := fun _ => w) hlipt hcontt (fun _ => hC) 0 with hΦ
  have hΦc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => Φ p.1 p.2 :=
    LipschitzFlow.continuous_flow _ _ _ 0
  have hΦ0 : ∀ y, Φ 0 y = y := LipschitzFlow.flow_self _ _ _ 0
  have hΦd : ∀ y t, HasDerivAt (fun s => Φ s y) (w (Φ t y)) t := fun y =>
    LipschitzFlow.isSol_flow _ _ _ 0 y
  have hhalf : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y 0 → ∀ t, 0 < c 0 ∨ 0 ≤ Φ t y 0 := by
    intro y hy t
    rcases eq_or_lt_of_le hc0 with h | h
    swap
    · exact Or.inl h
    refine Or.inr (nonneg_of_isSol hwlip (fun z hz => ?_) (fun s => hΦd y s)
      (by rw [hΦ0]; exact hy) t)
    have hz0 : (clampBox a b z) 0 = 0 := by
      simp only [clampBox, ha, hb, if_pos, hz, ← h]
      rw [max_eq_left (by linarith : (0 : ℝ) - r ≤ 0), min_eq_right (by linarith), max_self]
    have htar := hST (hbox z)
    refine tangentCoordChange_apply_zero (φ.map_target htar) ?_ (htan _ ?_) <;>
    · rw [isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target htar), φ.right_inv htar]
      exact hz0
  -- the neighbourhood and the time
  set B : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, c i - r < y i ∧ y i < c i + r} with hB
  have hBopen : IsOpen B := by
    have : B = ⋂ i, (fun y : EuclideanSpace ℝ (Fin n) => y i) ⁻¹' Ioo (c i - r) (c i + r) := by
      ext y
      simp [hB]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hnhds : (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Φ p.1 p.2) ⁻¹' B ∈ 𝓝 ((0 : ℝ), c) :=
    (hBopen.preimage hΦc).mem_nhds (by
      show Φ 0 c ∈ B
      rw [hΦ0]
      exact fun i => ⟨by linarith, by linarith⟩)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
  have hgood : ∀ t ∈ Ioo (-δ) δ, ∀ y ∈ Metric.ball c δ, 0 ≤ y 0 →
      clampBox a b (Φ t y) = Φ t y ∧ Φ t y ∈ φ.target := by
    intro t ht y hy hy0
    have hmem : ((t, y) : ℝ × EuclideanSpace ℝ (Fin n)) ∈ Metric.ball ((0 : ℝ), c) δ := by
      rw [← ball_prod_same]
      exact ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht, hy⟩
    have hb' : ∀ i, c i - r < Φ t y i ∧ Φ t y i < c i + r := hδsub hmem
    have hid : clampBox a b (Φ t y) = Φ t y := by
      refine clampBox_of_mem (fun i => ?_) fun i => (hb' i).2.le
      by_cases h : i = 0
      · subst h
        simp only [ha, if_pos]
        refine max_le ?_ (hb' 0).1.le
        rcases hhalf y hy0 t with h | h
        · linarith [hrc h, (hb' 0).1]
        · exact h
      · simp only [ha, if_neg h]
        exact (hb' i).1.le
    exact ⟨hid, hid ▸ hST (hbox _)⟩
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball c δ,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hδ⟩, δ, hδ,
    fun t x => φ.symm (Φ t (φ x)), ?_, ?_, ?_⟩
  · rintro x ⟨hxs, -⟩
    simp only [hΦ0]
    exact φ.left_inv hxs
  · rintro x ⟨hxs, hxb⟩
    refine isMIntegralCurveOn_extChartAt_symm (f := fun t => Φ t (φ x)) isOpen_Ioo fun t ht => ?_
    obtain ⟨hid, htar⟩ := hgood t ht _ hxb (zero_le_extChartAt_apply_zero x₀ x)
    have hd := hΦd (φ x) t
    simp only [hw, hid] at hd
    exact ⟨hd, htar⟩
  · have h1 : ContinuousOn (fun p : ℝ × W => ((p.1, φ p.2) : ℝ × EuclideanSpace ℝ (Fin n)))
        (Ioo (-δ) δ ×ˢ (φ.source ∩ φ ⁻¹' Metric.ball c δ)) :=
      continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
        fun p hp => hp.2.1)
    exact (continuousOn_extChartAt_symm x₀).comp (hΦc.comp_continuousOn h1) fun p hp =>
      (hgood p.1 hp.1 _ hp.2.2 (zero_le_extChartAt_apply_zero x₀ p.2)).2

/-- **The flow of a field tangent to the boundary.**  A continuously differentiable vector field
on a compact manifold with boundary whose coordinate `0` vanishes at the boundary points has a
flow for all times, continuous in time and initial point together. -/
theorem exists_continuous_flow_of_tangent [T2Space W] [CompactSpace W]
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0) :
    ∃ Θ : ℝ → W → W, Continuous (fun p : ℝ × W => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (fun t => Θ t x) v) ∧ ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := by
  have huniq : ∀ (γ γ' : ℝ → W) (a b t₀ : ℝ), t₀ ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      IsMIntegralCurveOn γ' v (Ioo a b) → γ t₀ = γ' t₀ → EqOn γ γ' (Ioo a b) :=
    fun γ γ' a b t₀ ht₀ hγ hγ' h => eqOn_Ioo_of_isMIntegralCurveOn hv ht₀ hγ hγ' h
  -- local flows with a uniform time
  obtain ⟨ε, hε, hloc⟩ : ∃ ε > (0 : ℝ), ∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧
      ∃ θ : ℝ → W → W, (∀ y ∈ U, θ 0 y = y) ∧
        (∀ y ∈ U, IsMIntegralCurveOn (fun t => θ t y) v (Ioo (-ε) ε)) ∧
        ContinuousOn (fun p : ℝ × W => θ p.1 p.2) (Ioo (-ε) ε ×ˢ U) := by
    choose U hU hxU δ hδ θ hθ0 hθ hθc using fun x => exists_local_flow_of_tangent hv htan x
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU
      (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
    have hTsub : (insert 1 (T.image δ)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨(insert 1 (T.image δ)).min' hTsub, ?_, fun x => ?_⟩
    · refine (Finset.lt_min'_iff _ _).2 fun d hd => ?_
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact one_pos
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hd
        exact hδ z
    · obtain ⟨z, hzT, hz⟩ := mem_iUnion₂.1 (hT (mem_univ x))
      have hle : (insert 1 (T.image δ)).min' hTsub ≤ δ z :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hzT))
      have hsub : Ioo (-(insert 1 (T.image δ)).min' hTsub) ((insert 1 (T.image δ)).min' hTsub) ⊆
          Ioo (-δ z) (δ z) := Ioo_subset_Ioo (neg_le_neg hle) hle
      exact ⟨U z, hU z, hz, θ z, hθ0 z, fun y hy => (hθ z y hy).mono hsub,
        (hθc z).mono (prod_mono hsub subset_rfl)⟩
  choose U hU hxU θ hθ0 hθ hθc using hloc
  choose Γ hΓ0 hΓ using fun x =>
    exists_isMIntegralCurve_of_isMIntegralCurveOn_of_eqOn huniq hε
      (fun y => ⟨fun t => θ y t y, hθ0 y y (hxU y), hθ y y (hxU y)⟩) x
  have hglob : ∀ γ : ℝ → W, IsMIntegralCurve γ v → ∀ t, γ t = Γ (γ 0) t := fun γ hγ t =>
    huniq γ (Γ (γ 0)) (-(|t| + 1)) (|t| + 1) 0
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hγ.isMIntegralCurveOn _) ((hΓ (γ 0)).isMIntegralCurveOn _) (hΓ0 (γ 0)).symm
      (abs_lt.1 (lt_add_one _))
  have hadd : ∀ s t x, Γ x (s + t) = Γ (Γ x t) s := by
    intro s t x
    have h := hglob _ ((hΓ x).comp_add t) s
    simpa using h
  have hcont0 : ContinuousOn (fun p : ℝ × W => Γ p.2 p.1) (Ioo (-ε) ε ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have hmem : Ioo (-ε) ε ×ˢ U x ∈ 𝓝 (t, x) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds ht) ((hU x).mem_nhds (hxU x))
    refine (((hθc x).continuousAt hmem).congr ?_).continuousWithinAt
    filter_upwards [hmem] with p hp
    exact huniq (fun s => θ x s p.2) (Γ p.2) _ _ 0 ⟨neg_lt_zero.2 hε, hε⟩ (hθ x p.2 hp.2)
      ((hΓ p.2).isMIntegralCurveOn _) (by rw [hΓ0]; exact hθ0 x p.2 hp.2) hp.1
  refine ⟨fun t x => Γ x t, ?_, hΓ0, hΓ, hadd⟩
  -- continuity for all times: a short step iterated
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / ε)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd hm (not_lt.2 (by rw [Nat.cast_zero]; positivity))
    · exact h
  set s : Set (ℝ × W) := {p | |p.1| < m * ε} with hs
  set q : ℝ × W → ℝ × W := fun p => (p.1, Γ p.2 (p.1 / m)) with hq
  have hmaps : MapsTo q s s := fun p hp => hp
  have hqc : ContinuousOn q s := by
    refine continuousOn_fst.prodMk (hcont0.comp (f := fun p : ℝ × W => (p.1 / (m : ℝ), p.2))
      ((continuous_fst.div_const _).prodMk continuous_snd).continuousOn fun p hp => ⟨?_, trivial⟩)
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    rw [mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hm', mul_comm]
    exact hp
  have hit : ∀ (k : ℕ) (p : ℝ × W), q^[k] p = (p.1, Γ p.2 (k * (p.1 / m))) := by
    intro k p
    induction k with
    | zero => simp [hΓ0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [hq, ← hadd]
      congr 1
      congr 1
      push_cast
      ring
  have hsopen : IsOpen s := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hts : (t, x) ∈ s := by
    show |t| < m * ε
    rwa [div_lt_iff₀ hε] at hm
  refine ((hqc.iterate hmaps m).continuousAt (hsopen.mem_nhds hts)).snd.congr
    (Eventually.of_forall fun p => ?_)
  show (q^[m] p).2 = Γ p.2 p.1
  rw [hit]
  show Γ p.2 ((m : ℝ) * (p.1 / m)) = Γ p.2 p.1
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm0.ne')]

end Manifold
