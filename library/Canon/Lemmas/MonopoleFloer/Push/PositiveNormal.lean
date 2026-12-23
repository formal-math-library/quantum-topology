/-
The sign of the component normal to the boundary over a cylinder which is cut in a neck.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Push.NormalLimits
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PositivePart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PieceSlices

/-!
# The sign of the component normal to the boundary

Along a trajectory in the boundary of the blow-up which begins at a boundary stable point, the
linearised equation determines the component normal to the boundary from early to late times.  So
this component has the sign of the right side.  The cylinder is cut late, and an obstructing vector
of the trajectory, which points out of the blow-up, is added on the left side.  If its factor is not
positive, then the late piece of a solution has no positive normal component in the limit.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.line_eq_zero_of_forall_add_smul`: solutions without right
  side have no normal component.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_inner_fst_cut_le`: **the late piece**.
-/

open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology
open Filter MeasureTheory MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}

/-- The rate is positive early if the early end is boundary stable. -/
private theorem exists_le_rate (hγ : IsTrajectory _ _ _ a b γ) (ha : a ∈ stableClasses _ _ _) :
    ∃ ε > 0, ∀ᶠ t in atBot, ε ≤ rate D.isLocalFrameOn D.field D.perturbation (γ t) := by
  obtain ⟨x, hx, -, hx0⟩ := ha
  obtain ⟨y, hy, h⟩ := hγ.2.2.2.1
  rw [← (hx.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hy).2] at hx0
  exact ⟨_, half_pos hx0, (tendsto_rate_of_isConfiguration D.contMDiff_field D.field_ne_zero
    D.isTame hγ.2.1 hy.1.1 h).eventually_const_le (half_lt_self hx0)⟩

/-- **Solutions along a trajectory in the boundary** which begins at a boundary stable point have no
normal component, so they solve the equations with other rates. -/
theorem line_eq_zero_of_forall_add_smul (hγ : IsTrajectory _ _ _ a b γ)
    (h0 : ∀ t, (γ t).radius = 0) (ha : a ∈ stableClasses _ _ _) {c c' : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {f : ℝ → ℝ}
    (hc' : ∀ t, c' t = c t + f t • D.normalTerm (γ t)) {v : D.spinc.pairs.jets}
    (hv : D.line c v = 0) : D.line c' v = 0 := by
  obtain ⟨σ, hσ, h1, -, h3, h4⟩ := exists_normal hγ h0
  obtain ⟨ε, hε, h5⟩ := exists_le_rate hγ ha
  have h6 : D.pairs.evolution slicePairSymbol c (D.pairJets v) = 0 := by
    rw [evolution_pairJets, hv, map_zero]
  have h7 := evolution_add_eq_zero D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hσ (B := c)
    (l := fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t))
    (fun t v => h4 t _ (hc t) v)
    (contDiff_rate D.contMDiff_field D.field_ne_zero D.isTame hγ.1).continuous h1 hε h5
    (P := c' - c) (m := f) (fun t v => ?_) h6
  · rw [add_sub_cancel, evolution_pairJets] at h7
    exact D.pairLp.injective (h7.trans (map_zero D.pairLp).symm)
  · rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hc', add_sub_cancel_left, smul_apply, h3,
      smul_smul]

/-- Multiples of the spinors of a path as a path of triples. -/
private def spinorPath (γ : ℝ → BlownUp D.Slice) (χ : ℝ → ℝ) : ExtendedPath D.Slice :=
  fun t => (0, (0, fun y => χ t • (γ t).spinor y))

/-- They decay at both ends. -/
private theorem spinorPath_mem (hγ : IsTrajectory _ _ _ a b γ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) : spinorPath γ χ ∈ decayingPaths D.Slice := by
  have h1 := smul_mem_decayingPaths hχ hχc (v := fun t => (0, (0, (γ t).spinor))) contMDiff_const
    ⟨contMDiff_const, hγ.1.1.2⟩
  convert h1 using 2 with t
  exact Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)

/-- The slices of these multiples. -/
private theorem sliceEquiv_spinorPath (hγ : IsTrajectory _ _ _ a b γ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor))) :
    D.pairs.sliceEquiv (D.pairLp (D.pathLp (spinorPath γ χ))) =ᵐ[volume] fun t =>
      χ t • (D.sectionEquiv (w t) : Completion (SmoothSection D.pairs)) := by
  have h1 := spinorPath_mem hγ hχ hχc
  have h2 : D.pairLp (D.pathLp (spinorPath γ χ)) = D.decayingSpaces.value ⟨_, h1⟩ := by
    rw [pathLp, dif_pos h1]
    exact D.pairLp.apply_symm_apply _
  rw [h2]
  filter_upwards [isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨_, h1⟩]
    with t h3
  refine h3.trans ?_
  rw [Real.exp_zero, one_smul, ← Completion.coe_smul, ← map_smul]
  refine congrArg (fun v => ((D.sectionEquiv v : SmoothSection D.pairs) :
    Completion (SmoothSection D.pairs))) (FrameFields.ext' ?_)
  have h4 : spinorPath γ χ t = χ t • (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor)) :=
    Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)
  exact (congrArg extendedSection h4).trans
    ((map_smul extendedSection _ _).trans (congrArg (χ t • ·) (hw t).symm))

/-- Multiples of vectors which are near one vector. -/
private theorem norm_sub_le_of_ae_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : Lp G 2 (volume : Measure ℝ)} {χ : ℝ → ℝ} {u : ℝ → G} {v : G}
    (hf : f =ᵐ[volume] fun t => χ t • u t) (hg : g =ᵐ[volume] fun t => χ t • v) (hv : ‖v‖ = 1)
    {δ : ℝ} (h : ∀ t, χ t ≠ 0 → ‖u t - v‖ ≤ δ) : ‖f - g‖ ≤ δ * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with t h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← smul_sub, norm_smul, norm_smul, hv, mul_one, mul_comm]
  by_cases ht : χ t = 0
  · simp [ht]
  · exact mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _)

private theorem norm_pairLp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    ‖D.pairLp f‖ = ‖f‖ := by
  rw [norm_eq_sqrt_real_inner, inner_pairLp, ← norm_eq_sqrt_real_inner]

/-- Multiples of spinors near one spinor. -/
private theorem norm_sub_le_of_sliceEquiv {F F₀ : Lp PairSpace 2 D.metric.cylinder.volume}
    {χ : ℝ → ℝ} {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    {w₀ : FrameFields D.isLocalFrameOn SpinorPair}
    (hF : D.pairs.sliceEquiv (D.pairLp F) =ᵐ[volume] fun t =>
      χ t • (D.sectionEquiv (w t) : Completion (SmoothSection D.pairs)))
    (hF₀ : D.pairs.sliceEquiv (D.pairLp F₀) =ᵐ[volume] fun t =>
      χ t • (D.sectionEquiv w₀ : Completion (SmoothSection D.pairs)))
    (h1 : ‖D.sectionEquiv w₀‖ = 1) {δ : ℝ} (h : ∀ t, χ t ≠ 0 → dist (w t) w₀ ≤ δ) :
    ‖F - F₀‖ ≤ δ * ‖F₀‖ := by
  have h2 := norm_sub_le_of_ae_eq hF hF₀ ((Completion.norm_coe _).trans h1) fun t ht => by
    rw [← Completion.coe_sub, Completion.norm_coe, ← map_sub, LinearIsometryEquiv.norm_map,
      ← dist_eq_norm]
    exact h t ht
  have h3 (f : Lp PairSpace 2 D.metric.cylinder.volume) :
      ‖D.pairs.sliceEquiv (D.pairLp f)‖ = ‖f‖ :=
    (LinearIsometryEquiv.norm_map _ _).trans (norm_pairLp f)
  have h4 := h3 (F - F₀)
  rw [map_sub, map_sub] at h4
  exact (h4.ge.trans h2).trans_eq (congrArg (δ * ·) (h3 F₀))

/-- **These multiples converge** as the path is moved in time. -/
private theorem tendsto_spinorPath (hγ : IsTrajectory _ _ _ a b γ) {y : BlownUp D.Slice}
    (h₁ : TendsToPoint D.frame atTop γ y) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor)))
    {w₀ : FrameFields D.isLocalFrameOn SpinorPair}
    (hw₀ : ⇑w₀ = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), y.spinor)))
    (h1 : ‖D.sectionEquiv w₀‖ = 1) {F : Lp PairSpace 2 D.metric.cylinder.volume}
    (hF : D.pairs.sliceEquiv (D.pairLp F) =ᵐ[volume] fun t =>
      χ t • (D.sectionEquiv w₀ : Completion (SmoothSection D.pairs))) :
    Tendsto (fun s => D.pathLp (spinorPath (fun t => γ (t + s)) χ)) atTop (𝓝 F) := by
  have h2 := tendsto_of_spinor hw hw₀ (l := atTop) fun ε hε => h₁.2.2 [] ε hε
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / (‖F‖ + 1) := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h2 _ hδ)
  filter_upwards [eventually_ge_atTop (T + R)] with s hs
  have h4 := norm_sub_le_of_sliceEquiv (sliceEquiv_spinorPath (hγ.comp_add_const s) hχ hχc
    (w := fun t => w (t + s)) fun t => hw _) hF h1 fun t ht => by
      have h6 := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ ht))
      exact (hT (t + s) (by linarith [neg_abs_le t, Real.norm_eq_abs t])).le
  rw [dist_eq_norm]
  refine h4.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- The product with a multiple of a vector depends on the times where the factor is not zero. -/
private theorem inner_eq_of_ae_eq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {f g g' : Lp G 2 (volume : Measure ℝ)} {χ θ : ℝ → ℝ} {e : G}
    (hf : f =ᵐ[volume] fun t => χ t • e) (hg : g' =ᵐ[volume] fun t => θ t • g t)
    (h : ∀ t, χ t ≠ 0 → θ t = 1) : ⟪f, g'⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with t h2 h3
  rw [h2, h3]
  by_cases ht : χ t = 0
  · rw [ht, zero_smul, inner_zero_left, inner_zero_left]
  · rw [h t ht, one_smul]

private theorem inner_eq_of_sliceEquiv {F G G' : Lp PairSpace 2 D.metric.cylinder.volume}
    {χ θ : ℝ → ℝ} {e : Completion (SmoothSection D.pairs)}
    (hF : D.pairs.sliceEquiv (D.pairLp F) =ᵐ[volume] fun t => χ t • e)
    (hG : D.pairs.sliceEquiv (D.pairLp G') =ᵐ[volume] fun t =>
      θ t • D.pairs.sliceEquiv (D.pairLp G) t) (h : ∀ t, χ t ≠ 0 → θ t = 1) :
    ⟪F, G'⟫ = ⟪F, G⟫ := by
  have h1 := inner_eq_of_ae_eq hF hG h
  have h2 := (D.pairs.sliceEquiv.inner_map_map (D.pairLp F) (D.pairLp G')).trans (inner_pairLp F G')
  have h3 := (D.pairs.sliceEquiv.inner_map_map (D.pairLp F) (D.pairLp G)).trans (inner_pairLp F G)
  exact h2.symm.trans (h1.trans h3)

/-- Fields far from the cut are not changed. -/
private theorem eventually_inner_fst_cut {F : Lp PairSpace 2 D.metric.cylinder.volume}
    {χ : ℝ → ℝ} (hχ : HasCompactSupport χ) {e : Completion (SmoothSection D.pairs)}
    (hF : D.pairs.sliceEquiv (D.pairLp F) =ᵐ[volume] fun t => χ t • e) (d : ℝ) :
    ∀ᶠ i in atTop, ∀ v, ⟪F, D.spinc.pairs.jetValue
      ((D.cuts (-1) (by norm_num) d i).cut v).1⟫ = ⟪F, D.spinc.pairs.jetValue v⟫ := by
  obtain ⟨R, hR⟩ := hχ.isCompact.isBounded.subset_closedBall 0
  obtain ⟨θ, -, -, h1, h2⟩ := MetricBundle.exists_sliceEquiv_fst_cut (F := D.pairs)
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) D.isIdentification_pairs d (W := PairSpace)
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [h1 R] with i h3 v
  refine inner_eq_of_sliceEquiv hF (h2 i v) fun t ht => h3 t ?_
  have h4 := hR (subset_tsupport _ ht)
  rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at h4

/-- The slices of an obstructing vector which is glued in. -/
private theorem exists_sliceEquiv_glueF (hγ : IsTrajectory _ _ _ a b γ) {ψ : ExtendedPath D.Slice}
    (hψ : IsObstructingVector γ ψ) {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hw : ∀ t, ⇑(w t) = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor)))
    (d : ℝ) (i : Ioi (0 : ℝ)) : ∃ η : ℝ → ℝ, (∀ t, 0 ≤ η t) ∧
      D.pairs.sliceEquiv (D.pairLp ((D.cuts (-1) (by norm_num) d i).glueF (0, D.pathLp ψ)))
        =ᵐ[volume] fun t => -η t • (D.sectionEquiv (w (t + (2 * i - 2 * d))) :
          Completion (SmoothSection D.pairs)) := by
  obtain ⟨χ, h1, h2, h3, -, rfl⟩ := hψ
  obtain ⟨θ, h4, h5⟩ := MetricBundle.exists_sliceEquiv_glueF (F := D.pairs)
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) D.isIdentification_pairs d (W := PairSpace)
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap
  have h6 := sliceEquiv_spinorPath hγ h1.neg h2.neg hw
  refine ⟨fun t => θ i t * χ (t + (2 * i - 2 * d)), fun t => mul_nonneg (h4 i t) (h3 _), ?_⟩
  filter_upwards [h5 i (D.pathLp (spinorPath γ fun t => -χ t)),
    (measurePreserving_add_right volume (2 * (i : ℝ) - 2 * d)).quasiMeasurePreserving.ae h6]
    with t h7 h8
  have h9 : t + -((-1 : ℝ) * (2 * i - 2 * d)) = t + (2 * i - 2 * d) := by ring
  refine h7.trans ((congrArg (θ i t • ·) ((congrArg _ h9).trans h8)).trans ?_)
  rw [neg_mul_eq_mul_neg, mul_smul]
  rfl

/-- The right side of an equation with one further vector. -/
private theorem ae_eq_smul_of_neg {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (Φ : E →ₗ[ℝ] Lp G 2 (volume : Measure ℝ)) {x g : E}
    {η : ℝ → ℝ} {u : ℝ → G} {p : ℝ} (h : x + p • g = 0)
    (hg : Φ g =ᵐ[volume] fun t => -η t • u t) :
    Φ (-x) =ᵐ[volume] fun t => (-p * η t) • u t := by
  rw [← eq_neg_of_add_eq_zero_right h, map_smul]
  filter_upwards [Lp.coeFn_smul p (Φ g), hg] with t h1 h2
  rw [h1, Pi.smul_apply, h2, smul_smul, mul_neg, neg_mul]

variable (hγ : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0)
  (ha : a ∈ stableClasses _ _ _) {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))
  {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ᶠ t in atBot, f t = 0)
  {w : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
  (hw : ∀ t, ⇑(w t) = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), (γ t).spinor)))
  {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)

include hγ h0 ha hc hf hf0 hw hχ hχc hχ0

/-- **The component normal to the boundary is not negative** if the right side of the equation is
not. -/
private theorem inner_spinorPath_nonneg {β : ℝ →ᵇ D.ZeroTerm}
    (hβ : ∀ t, β t = c t + f t • D.normalTerm (γ t)) {v : D.spinc.pairs.jets} {η : ℝ → ℝ}
    (hη : ∀ t, 0 ≤ η t) (hv : D.pairs.sliceEquiv (D.pairLp (D.line β v)) =ᵐ[volume] fun t =>
      η t • (D.sectionEquiv (w t) : Completion (SmoothSection D.pairs))) :
    0 ≤ ⟪D.pathLp (spinorPath γ χ), D.spinc.pairs.jetValue v⟫ := by
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_normal hγ h0
  obtain ⟨ε, hε, h5⟩ := exists_le_rate hγ ha
  have h6 (t : ℝ) : D.sectionEquiv (w t) = hσ.path t := by
    obtain ⟨u, h, hu⟩ := h2 t
    rw [h, FrameFields.ext' ((hw t).trans hu.symm)]
  have h7 := inner_jetValue_nonneg D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol hσ (B := β)
    (l := fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t) + f t) (fun t v => by
      rw [hβ]
      exact inner_add_smul (h1 t) (h3 t v) (h4 t _ (hc t) v) (f t))
    ((contDiff_rate D.contMDiff_field D.field_ne_zero D.isTame hγ.1).continuous.add hf)
    hχ.continuous (f := D.pairLp (D.pathLp (spinorPath γ χ)))
    ((sliceEquiv_spinorPath hγ hχ hχc hw).trans (.of_forall fun t => by simp only [h6 t])) h1 hε
    (by filter_upwards [h5, hf0] with t h5 h6 using by rwa [h6, add_zero]) hχc hχ0
    (J := D.pairJets v) hη (by
      rw [evolution_pairJets]
      exact hv.trans (.of_forall fun t => by simp only [h6 t]))
  rwa [jetValue_pairJets, inner_pairLp] at h7

/-- **The component normal to the boundary is not positive** if an obstructing vector is added with
a factor which is not positive. -/
private theorem inner_spinorPath_nonpos {β : ℝ →ᵇ D.ZeroTerm} {d : ℝ} {i : Ioi (0 : ℝ)}
    (hβ : ∀ t, β t = c (t + (2 * i - 2 * d)) + f t • D.normalTerm (γ (t + (2 * i - 2 * d))))
    {ψ : ExtendedPath D.Slice} (hψ : IsObstructingVector γ ψ) {v : D.spinc.pairs.jets} {p : ℝ}
    (hp : p ≤ 0)
    (hv : D.line β v + p • (D.cuts (-1) (by norm_num) d i).glueF (0, D.pathLp ψ) = 0) :
    ⟪D.pathLp (spinorPath (fun t => γ (t + (2 * i - 2 * d))) χ),
      D.spinc.pairs.jetValue v⟫ ≤ 0 := by
  obtain ⟨η, h1, h2⟩ := exists_sliceEquiv_glueF hγ hψ hw d i
  have h3 := ae_eq_smul_of_neg (D.pairs.sliceEquiv.toLinearEquiv.toLinearMap ∘ₗ
    D.pairLp.toLinearEquiv.toLinearMap) hv h2
  rw [← map_neg] at h3
  have h4 := inner_spinorPath_nonneg (hγ.comp_add_const (2 * i - 2 * d)) (fun t => h0 _) ha
    (c := c.compContinuous ⟨_, continuous_add_const (2 * (i : ℝ) - 2 * d)⟩) (fun t => hc _) hf hf0
    (fun t => hw _) hχ hχc hχ0 hβ (v := -v) (fun t => mul_nonneg (neg_nonneg.2 hp) (h1 t)) h3
  rwa [map_neg, inner_neg_right, neg_nonneg] at h4

omit hw in
/-- **The component normal to the boundary of the late piece** of a solution is not positive in the
limit, if an obstructing vector is added with a factor which is not positive. -/
theorem eventually_inner_fst_cut_le {y : D.Point} (hy : y.1.radius = 0)
    (h₁ : TendsToPoint D.frame atTop γ y.1) {ψ : ExtendedPath D.Slice}
    (hψ : IsObstructingVector γ ψ) {d : ℝ} {β : Ioi (0 : ℝ) → ℝ →ᵇ D.ZeroTerm}
    (hβ : ∀ i t, β i t =
      c (t + (2 * i - 2 * d)) + f t • D.normalTerm (γ (t + (2 * i - 2 * d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v, ∀ p ≤ (0 : ℝ),
      D.line (β i) v + p • (D.cuts (-1) (by norm_num) d i).glueF (0, D.pathLp ψ) = 0 →
        ⟪D.pathLp fun t => (0, (0, fun z => χ t • y.1.spinor z)), D.spinc.pairs.jetValue
          ((D.cuts (-1) (by norm_num) d i).cut v).1⟫ ≤ ε * ‖v‖ := by
  obtain ⟨σ, hσ, -, h2, -⟩ := exists_normal hγ h0
  choose w hw using fun t => (h2 t).imp fun _ h => h.2
  obtain ⟨w₀, hw₀, h1, -⟩ := exists_normal_fields y hy
  have h3 := sliceEquiv_pathLp hw₀ hχ hχc
  have h4 : Tendsto (fun i : Ioi (0 : ℝ) => 2 * (i : ℝ) - 2 * d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (.const_mul_atTop two_pos (map_val_Ioi_atTop (0 : ℝ)).le)
  have h5 := (tendsto_spinorPath hγ h₁ hχ hχc hw hw₀ h1 h3).comp h4
  filter_upwards [eventually_inner_fst_cut hχc h3 d, Metric.tendsto_nhds.1 h5 ε hε] with i h6 h7
    v p hp hv
  rw [h6]
  have h8 := inner_spinorPath_nonpos hγ h0 ha hc hf hf0 hw hχ hχc hχ0 (hβ i) hψ hp hv
  rw [dist_comm, dist_eq_norm] at h7
  have h9 := (real_inner_le_norm _ (D.spinc.pairs.jetValue v)).trans
    (mul_le_mul h7.le (D.spinc.pairs.norm_jetValue_le v) (norm_nonneg _) hε.le)
  rw [inner_sub_left] at h9
  exact (sub_add_cancel _ _).ge.trans ((add_le_add h9 h8).trans_eq (add_zero _))

end FurtherProofs.MonopoleKnot.SliceDatum
