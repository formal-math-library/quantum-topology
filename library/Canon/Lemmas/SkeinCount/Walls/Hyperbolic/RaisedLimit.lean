/-
Lemmas only: the limit of the raised boundaries at a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Crossing
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Raised

/-!
# The limit of the raised boundaries

At the time of the crossing the raised reference boundary is smooth, and at the last stage it is
the core of the bands with hills.  The raised boundaries of the nearby lifts tend to it; so they
have lifts from the nearby lifts to curves near one lift of that core, with derivatives.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.tendsto_raisedBoundary`: the limit.
* `SkeinsOnBranes.HyperbolicData.Reference.exists_raisedLift`: the lifts.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- Whether a lift near a point is smooth depends on the image of the point only. -/
theorem mem_nearPairs_congr {p p' : ℝ × ℂ} (h : SolidTorus.cover p = SolidTorus.cover p')
    (m : Circle × ℂ) : (p, m) ∈ nearPairs ↔ (p', m) ∈ nearPairs := by
  have e : Circle.exp p.1 = Circle.exp p'.1 := congrArg Prod.fst h
  simp only [nearPairs, mem_ofPred_eq, e]

/-- What holds near a point, for the late parameters, holds near each nearby point. -/
theorem eventually_eventually_snd {Λ β : Type*} [TopologicalSpace β] {l : Filter Λ} {y₀ : β}
    {P : Λ → β → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 y₀, P z.1 z.2) :
    ∀ᶠ z in l ×ˢ 𝓝 y₀, ∀ᶠ y in 𝓝 z.2, P z.1 y := by
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h
  filter_upwards [hpa.prod_mk (eventually_eventually_nhds.2 hpb)] with z hz
  exact hz.2.mono fun y hy => hp hz.1 hy

/-- The derivative of a moved line read by a map. -/
theorem hasDerivAt_comp_raisedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin 3) → F} {ζ μ g v b Θ' θ : ℝ} {w : Fin 2} {Θ : ℝ → ℝ}
    (hΘ : HasDerivAt Θ Θ' ((θ - b) / v))
    (hG : DifferentiableAt ℝ G (raisedPoint ζ μ g 1 w (Θ ((θ - b) / v)))) :
    HasDerivAt (fun x => G (raisedPoint ζ μ g 1 w (Θ ((x - b) / v))))
      (fderiv ℝ G (raisedPoint ζ μ g 1 w (Θ ((θ - b) / v)))
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ => raisedPoint ζ μ p.1 p.2.1 w p.2.2)
          (g, 1, Θ ((θ - b) / v)) (0, 0, Θ' * v⁻¹))) θ := by
  have hA : HasDerivAt (fun x => (x - b) / v) v⁻¹ θ := by
    simpa [div_eq_inv_mul] using ((hasDerivAt_id θ).sub_const b).div_const v
  have h1 : HasDerivAt (fun x => ((g, 1, Θ ((x - b) / v)) : ℝ × ℝ × ℝ)) (0, 0, Θ' * v⁻¹) θ :=
    (hasDerivAt_const θ g).prodMk ((hasDerivAt_const θ (1 : ℝ)).prodMk
      (HasDerivAt.comp (h := fun x => (x - b) / v) θ hΘ hA))
  have h2 := ((contDiff_raisedPoint ζ μ w).differentiable (by simp)
    (g, 1, Θ ((θ - b) / v))).hasFDerivAt.comp_hasDerivAt
      (f := fun x => ((g, 1, Θ ((x - b) / v)) : ℝ × ℝ × ℝ)) θ h1
  exact hG.hasFDerivAt.comp_hasDerivAt
    (f := fun x => raisedPoint ζ μ g 1 w (Θ ((x - b) / v))) θ h2

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData.Reference

variable (R : d.Reference)

/-- On the crossing curve the coordinate along a branch is that of the window. -/
theorem windowCoord_core (w : Fin 2) {θ : ℝ} (hθ : |θ| ≤ R.wins.half) :
    R.windowCoord t₀ R.core w θ = θ := by
  simp [windowCoord, (R.map_core_window_mem w hθ).2, point]

/-- In a window the core of the reference is a line of the chart. -/
theorem cover_core_coord {w : Fin 2} {k : Fin R.count} {x : ℝ}
    (hw : R.wins.Mem R.wins.half w k x) :
    SolidTorus.cover (R.core k x) =
      d.chart t₀ (point (strandSign w * R.wins.coord w x) (R.wins.coord w x) 0) := by
  obtain ⟨m, hm⟩ := R.wins.exists_eq_coord w x
  conv_lhs => rw [hm, ← hw.1]
  exact R.cover_core_window w m hw.2.le

/-- The raised boundary of the crossing curve in a window. -/
theorem raisedBoundary_core_of_mem (ζ μ : ℝ) {w : Fin 2} {k : Fin R.count} {x : ℝ}
    (hw : R.wins.Mem R.wins.half w k x) (u : ℝ) :
    R.raisedBoundary ζ μ t₀ R.core k (x, u) =
      d.chart t₀ (raisedPoint ζ μ 0 u w (R.wins.coord w x)) := by
  rw [raisedBoundary, R.wins.glue_of_mem hw]
  simp only [R.windowCoord_core w hw.2.le, d.param_zero]

/-- The raised boundary of the crossing curve away from the double point. -/
theorem raisedBoundary_core_of_le (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) {k : Fin R.count} {x : ℝ}
    (hx : ∀ w, R.wins.idx w = k → 3 * μ ≤ |R.wins.coord w x|) (u : ℝ) :
    R.raisedBoundary ζ μ t₀ R.core k (x, u) = SolidTorus.cover (R.core k x) := by
  by_cases h : ∃ w, R.wins.Mem R.wins.half w k x
  · obtain ⟨w, hw⟩ := h
    rw [R.raisedBoundary_core_of_mem ζ μ hw, raisedPoint_of_le hμ _ _ _ _ (hx w hw.1),
      R.cover_core_coord hw]
    congr 2
    fin_cases w <;> simp [level]
  · push Not at h
    rw [raisedBoundary, R.wins.glue_of_notMem h]

/-- Nothing is moved at the stage `0`. -/
theorem raisedBoundary_core_zero (ζ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (k : Fin R.count) (x : ℝ) :
    R.raisedBoundary ζ μ t₀ R.core k (x, 0) = SolidTorus.cover (R.core k x) := by
  by_cases h : ∃ w, R.wins.Mem R.wins.half w k x
  · obtain ⟨w, hw⟩ := h
    rw [R.raisedBoundary_core_of_mem ζ μ hw, raisedPoint_stage_zero hμ, R.cover_core_coord hw]
    congr 2
    fin_cases w <;> simp [level]
  · push Not at h
    rw [raisedBoundary, R.wins.glue_of_notMem h]

/-- At the last stage it is the core of the bands with hills. -/
theorem raisedBoundary_core_one (ζ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (k : Fin R.count) (x : ℝ) :
    R.raisedBoundary ζ μ t₀ R.core k (x, 1) =
      crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k (x, 0) := by
  by_cases h : ∃ w, R.wins.Mem R.wins.half w k x
  · obtain ⟨w, hw⟩ := h
    rw [R.raisedBoundary_core_of_mem ζ μ hw, crossingBand, R.wins.glue_of_mem hw]
    simp only [raisedPoint, zero_div, raised_zero_one, smul_crossingPoint hμ, mul_zero, add_zero]
  · push Not at h
    rw [raisedBoundary, R.wins.glue_of_notMem h, crossingBand, R.wins.glue_of_notMem h]
    simp only [mul_zero, R.strip_core]

/-- The raised boundary of the crossing curve is smooth. -/
theorem contMDiff_raisedBoundary_core (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) (hle : 3 * μ < R.wins.half)
    (k : Fin R.count) : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (R.raisedBoundary ζ μ t₀ R.core k) := by
  refine R.wins.contMDiff_glue hle (fun w θ u h1 h2 => ?_)
    (fun i x _ => (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (R.core_add_one i x))
    (fun i => (SolidTorus.contMDiff_cover.comp
      ((R.contDiff_core i).comp contDiff_fst).contMDiff :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun p : ℝ × ℝ =>
          SolidTorus.cover (R.core i p.1))) (fun w p hp => ?_) k
  · rw [R.windowCoord_core w h2, d.param_zero, raisedPoint_of_le hμ _ _ _ _ h1]
    have h := R.cover_core_window w 0 h2
    rw [Int.cast_zero, add_zero] at h
    show d.chart t₀ _ =
      SolidTorus.cover (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))
    rw [h]
    congr 2
    fin_cases w <;> simp [level]
  · refine ((HyperbolicData.contMDiff_chart d.mem_times _).comp p
      (((contDiff_raisedPoint ζ μ w).comp (contDiff_const.prodMk
        (contDiff_snd.prodMk contDiff_fst))).contDiffAt.contMDiffAt)).congr_of_eventuallyEq
      (f := fun p : ℝ × ℝ => d.chart t₀ (raisedPoint ζ μ (d.param t₀) p.2 w p.1)) ?_
    filter_upwards [(continuous_fst.abs.continuousAt (x := p)).eventually_lt continuousAt_const hp]
      with q hq
    rw [R.windowCoord_core w hq.le]

/-- Away from the double point the raised boundaries are the nearby boundaries. -/
theorem eventually_raisedBoundary_of_le (hγ : Continuous γ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ q in R.nearby, ∀ k x u, (∀ w, R.wins.idx w = k → 4 * μ ≤ |R.wins.coord w x|) →
      R.raisedBoundary ζ μ q.1 q.2 k (x, u) = SolidTorus.cover (q.2 k x) := by
  filter_upwards [R.eventually_raisedBoundary_eq hγ ζ hμ, R.eventually_isNearby one_pos]
    with q hq hn k x u hx
  by_cases h : ∃ w, R.wins.Mem R.wins.half w k x
  · obtain ⟨w, hw⟩ := h
    obtain ⟨m, hm⟩ := R.wins.exists_eq_coord w x
    rw [raisedBoundary, R.wins.glue_of_mem hw]
    refine (hq.2 w _ u (hx w hw.1) hw.2.le).trans ?_
    conv_rhs => rw [hm, ← hw.1]
    exact (cover_add_int (hn.periodic _) _ m).symm
  · push Not at h
    rw [raisedBoundary, R.wins.glue_of_notMem h]

/-- The times of the nearby lifts tend to that of the crossing within those of the data. -/
theorem tendsto_fst_nearby_times : Tendsto Prod.fst R.nearby (𝓝[d.times] t₀) :=
  R.tendsto_fst_nearby.mono_right (nhdsWithin_mono _ sdiff_subset)

/-- The parameters of the nearby lifts tend to zero. -/
theorem tendsto_param : Tendsto (fun q : ℝ × (Fin R.count → ℝ → ℝ × ℂ) => d.param q.1) R.nearby
    (𝓝 0) :=
  d.param_zero ▸ (d.continuousOn_param t₀ d.mem_times).tendsto.comp R.tendsto_fst_nearby_times

/-- A parameter outside the windows is outside smaller windows with its neighbours. -/
theorem eventually_le_abs_coord {a : ℝ} (ha : a < R.wins.half) {k : Fin R.count} {x : ℝ}
    (hx : ∀ w, ¬ R.wins.Mem R.wins.half w k x) :
    ∀ᶠ y in 𝓝 x, ∀ w, R.wins.idx w = k → a ≤ |R.wins.coord w y| := by
  refine eventually_all.2 fun w => ?_
  by_cases hw : R.wins.idx w = k
  · exact (continuousAt_const.eventually_lt (R.wins.continuous_abs_coord w).continuousAt
      (ha.trans_le (not_lt.1 fun hlt => hx w ⟨hw, hlt⟩))).mono fun _ h _ => h.le
  · exact Eventually.of_forall fun _ h => absurd h hw

/-- **The limit of the raised boundaries.** -/
theorem tendsto_raisedBoundary (hγ : Continuous γ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hle : 4 * μ < R.wins.half) (k : Fin R.count) (z₀ : ℝ × ℝ) :
    Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × (ℝ × ℝ) =>
        R.raisedBoundary ζ μ z.1.1 z.1.2 k z.2) (R.nearby ×ˢ 𝓝 z₀)
      (𝓝 (R.raisedBoundary ζ μ t₀ R.core k z₀)) := by
  obtain ⟨x₀, u₀⟩ := z₀
  have hfst : Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × (ℝ × ℝ) => (z.1, z.2.1))
      (R.nearby ×ˢ 𝓝 (x₀, u₀)) (R.nearby ×ˢ 𝓝 x₀) :=
    tendsto_id.prodMap (continuous_fst.tendsto _)
  by_cases hwin : ∃ w, R.wins.Mem R.wins.half w k x₀
  · obtain ⟨w, hw⟩ := hwin
    obtain ⟨m, hm⟩ := R.wins.coord_eventually_eq hw.2.le
    rw [R.raisedBoundary_core_of_mem ζ μ hw]
    have hc : Tendsto (R.wins.coord w) (𝓝 x₀) (𝓝 (R.wins.coord w x₀)) := by
      rw [hm.self_of_nhds]
      exact ((((continuous_id.sub continuous_const).sub continuous_const).div_const _).tendsto
        x₀).congr' (hm.mono fun y hy => hy.symm)
    have hΘ := (R.tendsto_windowCoord hγ w hw.2).fst_nhds.comp
      ((tendsto_id.prodMap hc).comp hfst)
    have hpt := ((contDiff_raisedPoint ζ μ w).continuous.tendsto (0, u₀, R.wins.coord w x₀)).comp
      ((R.tendsto_param.comp tendsto_fst).prodMk_nhds
        (((continuous_snd.tendsto (x₀, u₀)).comp tendsto_snd).prodMk_nhds hΘ))
    refine ((d.tendsto_chart hγ _).comp
      ((R.tendsto_fst_nearby_times.comp tendsto_fst).prodMk hpt)).congr' ?_
    filter_upwards [hfst.eventually
      (((R.wins.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const
        hw.2).prod_inr R.nearby)] with z hz
    show _ = R.raisedBoundary ζ μ z.1.1 z.1.2 k (z.2.1, z.2.2)
    rw [raisedBoundary, R.wins.glue_of_mem ⟨hw.1, hz⟩]
    rfl
  · push Not at hwin
    rw [R.raisedBoundary_core_of_le ζ hμ
      (fun w hw => (R.eventually_le_abs_coord (a := 3 * μ) (by linarith) hwin).self_of_nhds w hw)]
    refine ((SolidTorus.contMDiff_cover.continuous.tendsto _).comp
      ((R.tendsto_nearby k x₀).fst_nhds.comp hfst)).congr' ?_
    filter_upwards [(R.eventually_raisedBoundary_of_le hγ ζ hμ).prod_inl (𝓝 (x₀, u₀)),
      hfst.eventually ((R.eventually_le_abs_coord hle hwin).prod_inr R.nearby)] with z hz hz'
    exact (hz k z.2.1 z.2.2 hz').symm

/-- **Lifts of the raised boundaries.**  There is a lift of the core of the bands with hills such
that the raised boundaries of late nearby lifts have lifts from these to curves as close to it, with
derivatives, as wished. -/
theorem exists_raisedLift (hγ : Continuous γ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hle : 4 * μ < R.wins.half) :
    ∃ f : Fin R.count → ℝ → ℝ × ℂ, (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k θ, f k (θ + 1) - f k θ ∈ SolidTorus.deck) ∧
      (∀ k θ, SolidTorus.cover (f k θ) =
        crossingBand (d.chart t₀) R.wins R.width R.strip ζ μ k (θ, 0)) ∧
      ∀ ε > 0, ∀ᶠ q in R.nearby, ∃ F : ℝ → Fin R.count → ℝ → ℝ × ℂ,
        (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 k p.2) ∧
        (∀ u k θ, F u k (θ + 1) - F u k θ ∈ SolidTorus.deck) ∧
        (∀ u k θ, SolidTorus.cover (F u k θ) =
          R.raisedBoundary ζ μ q.1 q.2 k (θ, Real.smoothTransition u)) ∧
        F 0 = q.2 ∧
        ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖F 1 k θ - f k θ‖ < ε ∧ ‖deriv (F 1 k) θ - deriv (f k) θ‖ < ε := by
  have hπ := SolidTorus.isLatticeCover_cover
  -- periods of the raised boundaries
  have hper : ∀ (t : ℝ) (a : Fin R.count → ℝ → ℝ × ℂ),
      (∀ k θ, a k (θ + 1) - a k θ ∈ SolidTorus.deck) → ∀ k x u,
      R.raisedBoundary ζ μ t a k (x + 1, u) = R.raisedBoundary ζ μ t a k (x, u) :=
    fun t a ha k x u => R.wins.glue_add_one (fun i s _ => (hπ.2.2.2 _ _).2 (ha i s)) k x u
  -- a lift at the crossing
  have hL := R.contMDiff_raisedBoundary_core ζ hμ (by linarith : 3 * μ < R.wins.half)
  choose g₀ hg₀ hg₀c using fun k => SolidTorus.exists_lift (hL k)
  set F₀ : Fin R.count → ℝ × ℝ → ℝ × ℂ := fun k p =>
    g₀ k p - (g₀ k (0, 0) - R.core k 0) with hF₀def
  have hF₀ : ∀ k, ContDiff ℝ ∞ (F₀ k) := fun k => (hg₀ k).sub contDiff_const
  have hF₀c : ∀ k p, SolidTorus.cover (F₀ k p) = R.raisedBoundary ζ μ t₀ R.core k p := fun k p => by
    rw [← hg₀c k p]
    refine (hπ.2.2.2 _ _).2 ?_
    simpa [hF₀def] using neg_mem ((hπ.2.2.2 _ _).1 (by
      rw [hg₀c, R.raisedBoundary_core_zero ζ hμ.ne'] : SolidTorus.cover (g₀ k (0, 0)) =
        SolidTorus.cover (R.core k 0)))
  have hF₀0 : ∀ k x, F₀ k (x, 0) = R.core k x := fun k x => by
    have h := hπ.eq_of_forall_sub_mem (g := fun x => F₀ k (x, 0) - R.core k x)
      (((hF₀ k).continuous.comp (continuous_id.prodMk continuous_const)).sub
        (R.contDiff_core k).continuous)
      (fun x => (hπ.2.2.2 _ _).1 (by rw [hF₀c, R.raisedBoundary_core_zero ζ hμ.ne'])) x 0
    simpa [hF₀def, sub_eq_zero] using h
  have hF₀per : ∀ k x u, SolidTorus.cover (F₀ k (x + 1, u)) = SolidTorus.cover (F₀ k (x, u)) :=
    fun k x u => by rw [hF₀c, hF₀c, hper t₀ R.core R.core_add_one]
  let f : Fin R.count → ℝ → ℝ × ℂ := fun k θ => F₀ k (θ, 1)
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := fun k =>
    (hF₀ k).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨f, hf, fun k θ => (hπ.2.2.2 _ _).1 (hF₀per k θ 1),
    fun k θ => (hF₀c k _).trans (R.raisedBoundary_core_one ζ hμ.ne' k θ), fun ε hε => ?_⟩
  -- the lifts are smooth up to the last stage
  have hnear : ∀ᶠ q in R.nearby, ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (F₀ k z, R.raisedBoundary ζ μ q.1 q.2 k z) ∈ nearPairs := by
    refine eventually_all.2 fun k =>
      eventually_forall_mem_of_isCompact (isCompact_Icc.prod isCompact_Icc) fun z₀ _ => ?_
    have h := (((hF₀ k).continuous.tendsto z₀).comp tendsto_snd).prodMk_nhds
      ((hF₀c k z₀).symm ▸ R.tendsto_raisedBoundary hγ ζ hμ hle k z₀)
    exact (h.eventually (isOpen_nearPairs.mem_nhds (mem_nearPairs _))).filter_mono
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  -- the last stage converges with derivatives
  have hlim : ∀ k θ₀, Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
      (liftNear (f k z.2) (R.raisedBoundary ζ μ z.1.1 z.1.2 k (z.2, 1)),
        deriv (fun θ => liftNear (f k θ) (R.raisedBoundary ζ μ z.1.1 z.1.2 k (θ, 1))) z.2))
      (R.nearby ×ˢ 𝓝 θ₀) (𝓝 (f k θ₀, deriv (f k) θ₀)) := by
    intro k θ₀
    have hz : Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ => (z.1, ((z.2, 1) : ℝ × ℝ)))
        (R.nearby ×ˢ 𝓝 θ₀) (R.nearby ×ˢ 𝓝 (θ₀, 1)) :=
      tendsto_id.prodMap ((continuous_id.prodMk continuous_const).tendsto θ₀)
    have hc0 : SolidTorus.cover (f k θ₀) = R.raisedBoundary ζ μ t₀ R.core k (θ₀, 1) := hF₀c k _
    have hval := (tendsto_liftNear (f k θ₀)).comp
      ((((hf k).continuous.tendsto θ₀).comp tendsto_snd).prodMk_nhds
        (hc0 ▸ (R.tendsto_raisedBoundary hγ ζ hμ hle k (θ₀, 1)).comp hz))
    refine Tendsto.prodMk_nhds hval ?_
    by_cases hwin : ∃ w, R.wins.Mem R.wins.half w k θ₀
    · -- in a window both are read in the chart
      obtain ⟨w, hw⟩ := hwin
      obtain ⟨m, hm⟩ := R.wins.coord_eventually_eq hw.2.le
      set b := R.wins.pos w + (m : ℝ) with hb
      set v := R.wins.speed w
      set p₀ := f k θ₀ with hp₀
      set θ₁ := R.wins.coord w θ₀
      set P : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
        raisedPoint ζ μ p.1 p.2.1 w p.2.2
      set g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun t y => liftNear p₀ (d.chart t y)
      have hco : ∀ᶠ y in 𝓝 θ₀, R.wins.Mem R.wins.half w k y ∧ R.wins.coord w y = (y - b) / v := by
        filter_upwards [hm, (R.wins.continuous_abs_coord w).continuousAt.eventually_lt
          continuousAt_const hw.2] with y hy hy'
        exact ⟨⟨hw.1, hy'⟩, hy.trans (by rw [hb]; ring)⟩
      have hθ₁ : (θ₀ - b) / v = θ₁ := hco.self_of_nhds.2.symm
      have hchart : SolidTorus.cover p₀ = d.chart t₀ (P (0, 1, θ₁)) :=
        hc0.trans (R.raisedBoundary_core_of_mem ζ μ hw 1)
      have hgd : ∀ {t : ℝ} {y : EuclideanSpace ℝ (Fin 3)}, t ∈ d.times →
          (p₀, d.chart t y) ∈ nearPairs → DifferentiableAt ℝ (g t) y := fun ht hn =>
        ((contMDiffAt_liftNear contMDiffAt_const
          (HyperbolicData.contMDiff_chart ht).contMDiffAt hn).mdifferentiableAt
            (by simp)).differentiableAt
      have hcont : ∀ y, ‖y - p₀‖ < Real.pi / 2 → ∀ y', ‖y' - p₀‖ < Real.pi / 2 →
          |y.1 - y'.1| < Real.pi := fun y hy y' hy' => by
        have h1 := (norm_fst_le (y - p₀)).trans_lt hy
        have h2 := (norm_fst_le (y' - p₀)).trans_lt hy'
        simp only [Prod.fst_sub, Real.norm_eq_abs] at h1 h2
        have := abs_sub_le y.1 p₀.1 y'.1
        rw [abs_sub_comm p₀.1] at this
        linarith
      have hball := Metric.ball_mem_nhds p₀ (half_pos Real.pi_pos)
      -- the limit
      have hd0 : HasDerivAt (f k) (fderiv ℝ (g t₀) (P (0, 1, θ₁))
          (fderiv ℝ P (0, 1, θ₁) (0, 0, 1 * v⁻¹))) θ₀ := by
        have hd := hasDerivAt_comp_raisedPoint (G := g t₀) (ζ := ζ) (μ := μ) (g := 0) (w := w)
          (b := b) (v := v) (θ := θ₀) (Θ := fun x => x) (hasDerivAt_id' _)
          (hgd d.mem_times (by rw [hθ₁, ← hchart]; exact mem_nearPairs p₀))
        simp only [hθ₁] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [hco, ((hf k).continuous.tendsto θ₀).eventually hball] with y hy hy'
        refine (liftNear_eq ?_ (hcont _ (by simpa [dist_eq_norm] using hy') _
          (by simpa using half_pos Real.pi_pos))).symm
        rw [hF₀c, R.raisedBoundary_core_of_mem ζ μ hy.1, hy.2]
      rw [hd0.deriv]
      -- the coordinates along the branch
      have hA : Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ => (z.1, (z.2 - b) / v))
          (R.nearby ×ˢ 𝓝 θ₀) (R.nearby ×ˢ 𝓝 θ₁) := by
        refine tendsto_fst.prodMk (Tendsto.comp (g := fun x => (x - b) / v) ?_ tendsto_snd)
        rw [← hθ₁]
        exact (((continuous_id.sub continuous_const).div_const v).tendsto θ₀)
      have hΘ := (R.tendsto_windowCoord hγ w hw.2).comp hA
      have harg := (R.tendsto_param.comp (tendsto_fst (g := 𝓝 θ₀))).prodMk_nhds
        ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds hΘ.fst_nhds)
      have hpt := ((contDiff_raisedPoint ζ μ w).continuous.tendsto _).comp harg
      have hτ := R.tendsto_fst_nearby_times.comp (tendsto_fst (g := 𝓝 θ₀))
      have hgl := d.tendsto_liftNear_chart hγ hchart
      have hdir : Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
          ((0 : ℝ), (0 : ℝ), deriv (R.windowCoord z.1.1 z.1.2 w) ((z.2 - b) / v) * v⁻¹))
          (R.nearby ×ˢ 𝓝 θ₀) (𝓝 (0, 0, 1 * v⁻¹)) :=
        tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (hΘ.snd_nhds.mul_const v⁻¹))
      have hDP := (((contDiff_raisedPoint ζ μ w).continuous_fderiv (by simp)).tendsto _).comp harg
      have hz2 : Tendsto (fun z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
          (z.1.1, P (d.param z.1.1, 1, R.windowCoord z.1.1 z.1.2 w ((z.2 - b) / v))))
          (R.nearby ×ˢ 𝓝 θ₀) (𝓝[d.times] t₀ ×ˢ 𝓝 (P (0, 1, θ₁))) := hτ.prodMk hpt
      have hfin := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((hgl.snd_nhds.comp hz2).prodMk_nhds
          ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hDP.prodMk_nhds hdir)))
      refine hfin.congr' ?_
      -- the raised boundary is a line of the chart
      have hval' := (tendsto_liftNear p₀).comp ((tendsto_const_nhds (x := p₀)).prodMk_nhds
        (hchart.symm ▸ (d.tendsto_chart hγ _).comp hz2))
      have heq : ∀ᶠ z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ in R.nearby ×ˢ 𝓝 θ₀,
          liftNear (f k z.2) (R.raisedBoundary ζ μ z.1.1 z.1.2 k (z.2, 1)) =
            g z.1.1 (P (d.param z.1.1, 1, R.windowCoord z.1.1 z.1.2 w ((z.2 - b) / v))) := by
        filter_upwards [hco.prod_inr R.nearby, hval'.eventually hball,
          (((hf k).continuous.tendsto θ₀).eventually hball).prod_inr R.nearby] with z hz1 hz3 hz4
        refine liftNear_eq ?_ (hcont _ (by simpa [dist_eq_norm] using hz3) _
          (by simpa [dist_eq_norm] using hz4))
        rw [cover_liftNear, raisedBoundary, R.wins.glue_of_mem hz1.1, hz1.2]
      have hmem : ∀ᶠ z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ in R.nearby ×ˢ 𝓝 θ₀,
          (p₀, d.chart z.1.1
            (P (d.param z.1.1, 1, R.windowCoord z.1.1 z.1.2 w ((z.2 - b) / v)))) ∈ nearPairs :=
        ((tendsto_const_nhds (x := p₀)).prodMk_nhds (hchart.symm ▸
          (d.tendsto_chart hγ _).comp hz2)).eventually
            (isOpen_nearPairs.mem_nhds (mem_nearPairs p₀))
      filter_upwards [eventually_eventually_snd
        (P := fun (q : ℝ × (Fin R.count → ℝ → ℝ × ℂ)) y =>
          liftNear (f k y) (R.raisedBoundary ζ μ q.1 q.2 k (y, 1)) =
            g q.1 (P (d.param q.1, 1, R.windowCoord q.1 q.2 w ((y - b) / v)))) heq, hmem,
        R.eventually_times.prod_inl (𝓝 θ₀),
        hΘ.snd_nhds.eventually (Ioi_mem_nhds one_pos)] with z hz1 hz3 hz4 hz5
      refine ((HasDerivAt.congr_of_eventuallyEq ?_ hz1).deriv).symm
      exact hasDerivAt_comp_raisedPoint
        (differentiableAt_of_deriv_ne_zero (ne_of_gt hz5)).hasDerivAt (hgd hz4.1 hz3)
    · -- elsewhere nothing is moved
      push Not at hwin
      have hout := R.eventually_le_abs_coord hle hwin
      set δ := f k θ₀ - R.core k θ₀ with hδdef
      have hδ : δ ∈ SolidTorus.deck := (hπ.2.2.2 _ _).1 (by
        rw [hF₀c, R.raisedBoundary_core_of_le ζ hμ
          (fun w hw => le_trans (by linarith) (hout.self_of_nhds w hw))])
      have hshift : ∀ x : ℝ × ℂ, SolidTorus.cover (x + δ) = SolidTorus.cover x := fun x =>
        (hπ.2.2.2 _ _).2 (by simpa using hδ)
      have hsmall : Tendsto (fun θ => R.core k θ + δ - f k θ) (𝓝 θ₀) (𝓝 0) := by
        have h : Continuous fun θ => R.core k θ + δ - f k θ :=
          ((R.contDiff_core k).continuous.add continuous_const).sub (hf k).continuous
        simpa [hδdef] using h.tendsto θ₀
      have hd0 : deriv (f k) θ₀ = deriv (R.core k) θ₀ := by
        rw [← deriv_add_const δ (f := R.core k)]
        refine EventuallyEq.deriv_eq ?_
        filter_upwards [hout, hsmall.eventually
          (Metric.ball_mem_nhds 0 Real.pi_pos)] with y hy hy'
        rw [← liftNear_cover (f k y)]
        refine liftNear_eq ?_ ?_
        · rw [hshift, hF₀c, R.raisedBoundary_core_of_le ζ hμ
            (fun w hw => le_trans (by linarith) (hy w hw))]
        · rw [dist_zero_right] at hy'
          exact (Real.norm_eq_abs _).symm.trans_lt ((norm_fst_le _).trans_lt hy')
      rw [hd0]
      refine (R.tendsto_nearby k θ₀).snd_nhds.congr' ?_
      have heq : ∀ᶠ z : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ in R.nearby ×ˢ 𝓝 θ₀,
          liftNear (f k z.2) (R.raisedBoundary ζ μ z.1.1 z.1.2 k (z.2, 1)) = z.1.2 k z.2 + δ := by
        have h1 := ((R.tendsto_nearby k θ₀).fst_nhds.add
          (tendsto_const_nhds (x := δ))).sub (((hf k).continuous.tendsto θ₀).comp tendsto_snd)
        simp only [hδdef, add_sub_cancel, sub_self, Function.comp_def] at h1
        filter_upwards [hout.prod_inr R.nearby,
          (R.eventually_raisedBoundary_of_le hγ ζ hμ).prod_inl (𝓝 θ₀),
          h1.eventually (Metric.ball_mem_nhds 0 Real.pi_pos)] with z hz1 hz2 hz3
        rw [dist_zero_right, ← hδdef] at hz3
        exact liftNear_eq (by rw [hshift, hz2 k z.2 1 hz1])
          ((Real.norm_eq_abs _).symm.trans_lt ((norm_fst_le _).trans_lt hz3))
      filter_upwards [eventually_eventually_snd
        (P := fun (q : ℝ × (Fin R.count → ℝ → ℝ × ℂ)) y =>
          liftNear (f k y) (R.raisedBoundary ζ μ q.1 q.2 k (y, 1)) = q.2 k y + δ) heq] with z hz1
      rw [EventuallyEq.deriv_eq (f := fun θ => z.1.2 k θ + δ) hz1, deriv_add_const]
  have hclose : ∀ᶠ q in R.nearby, ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖liftNear (f k θ) (R.raisedBoundary ζ μ q.1 q.2 k (θ, 1)) - f k θ‖ < ε ∧
        ‖deriv (fun θ => liftNear (f k θ) (R.raisedBoundary ζ μ q.1 q.2 k (θ, 1))) θ -
          deriv (f k) θ‖ < ε := by
    refine eventually_all.2 fun k => eventually_forall_mem_of_isCompact isCompact_Icc fun θ₀ _ => ?_
    have h0 := (((hf k).continuous.prodMk ((hf k).continuous_deriv (by simp))).tendsto θ₀).comp
      (tendsto_snd (f := R.nearby))
    have h := (hlim k θ₀).sub h0
    rw [sub_self] at h
    refine ((h.norm.eventually (Iio_mem_nhds (by simpa using hε))).mono fun z hz => ?_).filter_mono
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    exact ⟨(norm_fst_le _).trans_lt hz, (norm_snd_le _).trans_lt hz⟩
  filter_upwards [hnear, hclose, R.eventually_contMDiff_raisedBoundary hγ ζ hμ hle,
    R.eventually_raisedBoundary_eq hγ ζ hμ, R.eventually_isNearby one_pos]
    with q hqn hqc hqs hq0 hn
  let F : ℝ → Fin R.count → ℝ → ℝ × ℂ := fun u k θ =>
    liftNear (F₀ k (θ, Real.smoothTransition u))
      (R.raisedBoundary ζ μ q.1 q.2 k (θ, Real.smoothTransition u))
  have hpairs : ∀ k θ u,
      (F₀ k (θ, Real.smoothTransition u),
        R.raisedBoundary ζ μ q.1 q.2 k (θ, Real.smoothTransition u)) ∈ nearPairs := fun k θ u => by
    have hmem := hqn k (Int.fract θ, Real.smoothTransition u)
      ⟨⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, Real.smoothTransition.nonneg u,
        Real.smoothTransition.le_one u⟩
    have p1 : Function.Periodic
        (fun x => SolidTorus.cover (F₀ k (x, Real.smoothTransition u))) 1 := fun x => hF₀per k x _
    have p2 : Function.Periodic
        (fun x => R.raisedBoundary ζ μ q.1 q.2 k (x, Real.smoothTransition u)) 1 := fun x =>
      hper q.1 q.2 hn.periodic k x _
    have e1 := p1.int_mul ⌊θ⌋ (Int.fract θ)
    have e2 := p2.int_mul ⌊θ⌋ (Int.fract θ)
    simp only [mul_one, Int.fract_add_floor] at e1 e2
    rw [e2, mem_nearPairs_congr e1]
    exact hmem
  refine ⟨F, fun k => ?_, fun u k θ => (hπ.2.2.2 _ _).1 ?_, fun u k θ => cover_liftNear _ _, ?_,
    fun k θ hθ => ?_⟩
  · have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, Real.smoothTransition p.1) :=
      contDiff_snd.prodMk (Real.smoothTransition.contDiff.comp contDiff_fst)
    exact contMDiff_iff_contDiff.1 fun p => contMDiffAt_liftNear
      (((hF₀ k).comp hst).contMDiff _) (((hqs k).comp hst.contMDiff) _) (hpairs k p.2 p.1)
  · rw [cover_liftNear, cover_liftNear, hper q.1 q.2 hn.periodic]
  · funext k θ
    show liftNear _ _ = _
    rw [Real.smoothTransition.zero, hF₀0, hq0.1]
    refine liftNear_eq rfl ((Real.norm_eq_abs _).symm.trans_lt ?_)
    have := (norm_fst_le (q.2 k θ - R.core k θ)).trans_lt (hn.close k θ).1
    simp only [Prod.fst_sub] at this
    linarith [Real.pi_gt_three]
  · have e : F 1 k = fun θ => liftNear (f k θ) (R.raisedBoundary ζ μ q.1 q.2 k (θ, 1)) := by
      funext θ
      simp [F, f, Real.smoothTransition.one]
    rw [e]
    exact hqc k θ hθ

end HyperbolicData.Reference

end SkeinsOnBranes

end
