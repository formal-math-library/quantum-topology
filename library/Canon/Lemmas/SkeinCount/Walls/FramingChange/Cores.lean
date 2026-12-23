/-
Lemmas only: cores upstairs near those of a framing change, and the class of their bands.
-/
import Canon.Lemmas.SkeinCount.Bands.Germs
import Canon.Lemmas.SkeinCount.Scalars
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Window
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Systems
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cores near a framing change

Let the cores upstairs at a framing change run along the boundary of the tangency model in a
window and be transverse to the vector field elsewhere.  At a nearby time, cores near them in the
first derivatives which run along the boundary of that time's model give, with the vector field,
bands of the class of one fixed germ times `a` to the power `0` or `e`
(`SkeinsOnBranes.FramingChangeData.exists_pos_eventually_ofClass`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- Linear maps of finite dimensional spaces converge when their values do. -/
theorem tendsto_clm_of_forall {α V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : α → V →L[ℝ] W} {L : V →L[ℝ] W} {l : Filter α}
    (h : ∀ v, Tendsto (fun a => f a v) l (𝓝 (L v))) : Tendsto f l (𝓝 L) := by
  let b := Module.finBasis ℝ V
  let ev : (V →L[ℝ] W) →ₗ[ℝ] (Fin (Module.finrank ℝ V) → W) :=
    LinearMap.pi fun i => (ContinuousLinearMap.apply ℝ W (b i)).toLinearMap
  have hev : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot.2 fun S T hST =>
    ContinuousLinearMap.coe_injective (b.ext fun i => congrFun hST i)
  rw [(LinearMap.isClosedEmbedding_of_injective hev).isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
  exact fun i => h (b i)

/-- Curves periodic modulo deck translations which are close on a period are close everywhere,
with their derivatives. -/
theorem norm_sub_lt_of_forall_mem_Icc {A a : ℝ → ℝ × ℂ} (hA : ContDiff ℝ ∞ A)
    (ha : ContDiff ℝ ∞ a) (hAp : ∀ θ, A (θ + 1) - A θ ∈ SolidTorus.deck)
    (hap : ∀ θ, a (θ + 1) - a θ ∈ SolidTorus.deck) {ε : ℝ} (hε : ε ≤ 1)
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, ‖A θ - a θ‖ < ε ∧ ‖deriv A θ - deriv a θ‖ < ε) (θ : ℝ) :
    ‖A θ - a θ‖ < ε ∧ ‖deriv A θ - deriv a θ‖ < ε := by
  have hAs := Hyperbolic.add_sub_eq hA.continuous hAp
  have has := Hyperbolic.add_sub_eq ha.continuous hap
  have heq : (A 1 - A 0) - (a 1 - a 0) = 0 := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1
      (sub_mem (by simpa using hAp 0) (by simpa using hap 0) :
        (A 1 - A 0) - (a 1 - a 0) ∈ SolidTorus.deck)
    have hlt : ‖(A 1 - A 0) - (a 1 - a 0)‖ < 2 * Real.pi := by
      rw [show (A 1 - A 0) - (a 1 - a 0) = (A 1 - a 1) - (A 0 - a 0) by abel]
      have := norm_sub_le (A 1 - a 1) (A 0 - a 0)
      have := (h 1 (right_mem_Icc.2 zero_le_one)).1
      have := (h 0 (left_mem_Icc.2 zero_le_one)).1
      linarith [Real.pi_gt_three]
    rw [← hz] at hlt ⊢
    rw [SolidTorus.eq_zero_of_norm_zsmul_deck_lt hlt, zero_smul]
  have p1 : Function.Periodic (fun θ => A θ - a θ) 1 := fun x => by
    simp only [hAs x, has x, sub_eq_zero.1 heq]
    abel
  have p2 : Function.Periodic (fun θ => deriv A θ - deriv a θ) 1 := fun x => by
    simp only [Hyperbolic.deriv_periodic hA.continuous hAp x,
      Hyperbolic.deriv_periodic ha.continuous hap x]
  have e1 := p1.sub_int_mul_eq ⌊θ⌋ (x := θ)
  have e2 := p2.sub_int_mul_eq ⌊θ⌋ (x := θ)
  simp only [mul_one, Int.self_sub_floor] at e1 e2
  rw [← e1, ← e2]
  exact h _ ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩

/-- A property of the times and of the points near a graph over a compact set, eventual at each
point of the graph, holds of all points uniformly near it, eventually. -/
theorem eventually_forall_near_graph {Λ Z W : Type*} [MetricSpace Z] [MetricSpace W]
    {l : Filter Λ} {K : Set Z} (hK : IsCompact K) {f : Z → W} (hf : Continuous f)
    {P : Λ → Z → W → Prop}
    (h : ∀ z ∈ K, ∀ᶠ q : Λ × Z × W in l ×ˢ 𝓝 (z, f z), P q.1 q.2.1 q.2.2) :
    ∀ᶠ p : Λ × ℝ in l ×ˢ 𝓝[>] 0, ∀ z ∈ K, ∀ w, dist w (f z) < p.2 → P p.1 z w := by
  refine Hyperbolic.eventually_forall_mem_of_isCompact hK fun z₀ hz₀ => ?_
  obtain ⟨pt, hpt, pz, hpz, hp⟩ := eventually_prod_iff.1 (h z₀ hz₀)
  obtain ⟨ν, hν, hball⟩ := Metric.eventually_nhds_iff.1 hpz
  have hx : ∀ᶠ z in 𝓝[K] z₀, dist (z, f z) (z₀, f z₀) < ν / 2 :=
    nhdsWithin_le_nhds (((continuous_id.prodMk hf).tendsto z₀).eventually
      (Metric.ball_mem_nhds _ (half_pos hν)))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ν / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos hν))
  filter_upwards [(hpt.prod_mk hsmall).prod_mk hx] with q ⟨⟨hqt, hqε⟩, hqx⟩ w hw
  have hd : dist (q.2, w) (q.2, f q.2) < ν / 2 := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt (half_pos hν) (hw.trans hqε)
  exact hp hqt (hball ((dist_triangle _ (q.2, f q.2) _).trans_lt (by linarith)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c)

/-- The coordinates upstairs of the nearby times converge with their differentials. -/
theorem tendsto_coverCoord (hγ : Continuous γ) {p₀ : ℝ × ℂ}
    (hp₀ : B.map (S.time (γ t₀)) (SolidTorus.cover p₀) ∈ d.dom t₀) :
    (∀ᶠ q : ℝ × (ℝ × ℂ) in 𝓝[d.times] t₀ ×ˢ 𝓝 p₀,
      q.1 ∈ d.times ∧ B.map (S.time (γ q.1)) (SolidTorus.cover q.2) ∈ d.dom q.1) ∧
    Tendsto (fun q : ℝ × (ℝ × ℂ) => coverCoord B (S.time (γ q.1)) (d.coord q.1) q.2)
      (𝓝[d.times] t₀ ×ˢ 𝓝 p₀) (𝓝 (coverCoord B (S.time (γ t₀)) (d.coord t₀) p₀)) ∧
    Tendsto (fun q : ℝ × (ℝ × ℂ) =>
        fderiv ℝ (coverCoord B (S.time (γ q.1)) (d.coord q.1)) q.2)
      (𝓝[d.times] t₀ ×ˢ 𝓝 p₀)
      (𝓝 (fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) p₀)) := by
  have hτc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  obtain ⟨R, hR, hev⟩ := ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times hp₀
  have hcont : Continuous fun q : ℝ × (ℝ × ℂ) => B.map (S.time (γ q.1)) (SolidTorus.cover q.2) :=
    B.contMDiff_map.continuous.comp ((hτc.comp continuous_fst).prodMk
      (SolidTorus.contMDiff_cover.continuous.comp continuous_snd))
  have hin : ∀ᶠ q : ℝ × (ℝ × ℂ) in 𝓝[d.times] t₀ ×ˢ 𝓝 p₀,
      q.1 ∈ d.times ∧ B.map (S.time (γ q.1)) (SolidTorus.cover q.2) ∈ d.dom q.1 := by
    filter_upwards [hev.prod_inl (𝓝 p₀), ((hcont.tendsto (t₀, p₀)).mono_left
      (nhds_prod_eq (x := t₀) (y := p₀) ▸ prod_mono nhdsWithin_le_nhds le_rfl)).eventually hR]
      with q hq hq'
    exact ⟨hq.1, hq.2 _ hq'⟩
  have hH := ChartFamily.tendstoC1At_lagrangianCoord d.isOpen_region d.mem_dom_iff
    d.continuousOn_coord d.isAdaptedChart hτc.continuousWithinAt d.mem_times hp₀
  refine ⟨hin, hH.tendsto.comp (tendsto_id.prodMap
    (SolidTorus.contMDiff_cover.continuous.tendsto p₀)), tendsto_clm_of_forall fun w => ?_⟩
  have hcv : Continuous fun p : ℝ × ℂ => tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      SolidTorus.cover ⟨p, w⟩ :=
    (SolidTorus.contMDiff_cover.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  have h1 := ((continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℝ)).continuous).tendsto _).comp
    ((hH.2 _ rfl).comp ((tendsto_id (x := 𝓝[d.times] t₀)).prodMap (hcv.tendsto p₀)))
  have e₀ := fderiv_coverCoord_apply (d.isAdaptedChart t₀ d.mem_times) hp₀ w
  rw [e₀]
  refine h1.congr' ?_
  filter_upwards [hin] with q hq
  exact (fderiv_coverCoord_apply (d.isAdaptedChart q.1 hq.1) hq.2 w).symm

/-- **The window of a framing change.**  Near the parameter of the tangency the core stays in
the chart and the parameter of the model increases, the vector field going to one side of the
third axis. -/
theorem exists_window {a₀ : ℝ → ℝ × ℂ} (ha₀ : ContDiff ℝ ∞ a₀) {m : ℝ}
    (hmem : B.map (S.time (γ t₀)) (SolidTorus.cover (a₀ m)) ∈ d.dom t₀)
    (hzero : coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ m) = 0)
    (hspeed : 0 < d.sgn *
      fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ m) (deriv a₀ m) 2)
    {v : ℝ × ℂ → ℝ × ℂ} (hv : Continuous v)
    (hvξ : (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a₀ m)) (v (a₀ m)) =
        B.vectorField (S.time (γ t₀)) (SolidTorus.cover (a₀ m))) :
    ∃ ρ l δ : ℝ, ρ * ρ = 1 ∧ 0 < l ∧ l ≤ 1 / 6 ∧ 0 < δ ∧
      (∀ x, |x| ≤ 3 * l →
        B.map (S.time (γ t₀)) (SolidTorus.cover (a₀ (m + x))) ∈ d.dom t₀ ∧
        0 < d.sgn *
          fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ (m + x)) (deriv a₀ (m + x)) 2 ∧
        0 < ρ *
          fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ (m + x)) (v (a₀ (m + x))) 2) ∧
      ∀ x, l / 2 ≤ |x| → |x| ≤ 3 * l →
        (x < 0 → d.sgn * coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ (m + x)) 2 ≤ -(2 * δ)) ∧
        (0 < x → 2 * δ ≤ d.sgn * coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ (m + x)) 2) := by
  set s₀ := S.time (γ t₀)
  have hch₀ := d.isAdaptedChart t₀ d.mem_times
  set y₀ := coverCoord B s₀ (d.coord t₀)
  obtain ⟨r₀, hr₀, hPv₀⟩ := exists_fderiv_coverCoord_field hch₀ hmem hvξ
  set ρ : ℝ := if 0 < r₀ then 1 else -1 with hρdef
  have hρr : 0 < ρ * fderiv ℝ y₀ (a₀ m) (v (a₀ m)) 2 := by
    rw [hPv₀]
    show 0 < ρ * r₀
    rw [hρdef]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) hr₀
  have h0 : Tendsto (fun x => a₀ (m + x)) (𝓝 0) (𝓝 (a₀ m)) :=
    ((ha₀.continuous.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp))
  have hP : Tendsto (fun x => fderiv ℝ y₀ (a₀ (m + x))) (𝓝 0) (𝓝 (fderiv ℝ y₀ (a₀ m))) :=
    ((contDiffAt_coverCoord hch₀ hmem).fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp h0
  have hd : Tendsto (fun x => deriv a₀ (m + x)) (𝓝 0) (𝓝 (deriv a₀ m)) :=
    (((ha₀.continuous_deriv (by simp)).comp
      (continuous_const.add continuous_id)).tendsto' 0 _ (by simp))
  have happ : Continuous fun q : ((ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ)) × (ℝ × ℂ) => q.1 q.2 2 :=
    (continuous_apply 2).comp isBoundedBilinearMap_apply.continuous
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), B.map s₀ (SolidTorus.cover (a₀ (m + x))) ∈ d.dom t₀ ∧
      0 < d.sgn * fderiv ℝ y₀ (a₀ (m + x)) (deriv a₀ (m + x)) 2 ∧
      0 < ρ * fderiv ℝ y₀ (a₀ (m + x)) (v (a₀ (m + x))) 2 :=
    ((((B.contMDiff_map_time s₀).continuous.comp
      SolidTorus.contMDiff_cover.continuous).tendsto _).comp h0).eventually
      (hch₀.1.mem_nhds hmem) |>.and
    ((((happ.tendsto _).comp (hP.prodMk_nhds hd)).const_mul d.sgn).eventually (lt_mem_nhds hspeed)
      |>.and
    (((happ.tendsto _).comp (hP.prodMk_nhds ((hv.tendsto _).comp h0))).const_mul ρ |>.eventually
      (lt_mem_nhds hρr)))
  obtain ⟨η, hη, hgood⟩ := Metric.eventually_nhds_iff.1 hev
  set l : ℝ := min (η / 4) (1 / 6)
  have hl : 0 < l := lt_min (by positivity) (by norm_num)
  have h3l : ∀ x, |x| ≤ 3 * l → dist x 0 < η := fun x hx => by
    have : l ≤ η / 4 := min_le_left _ _
    rw [Real.dist_0_eq_abs]
    linarith
  set κ : ℝ → ℝ := fun x => d.sgn * y₀ (a₀ (m + x)) 2
  have hκd : ∀ x, |x| ≤ 3 * l →
      HasDerivAt κ (d.sgn * fderiv ℝ y₀ (a₀ (m + x)) (deriv a₀ (m + x)) 2) x := by
    intro x hx
    have h2 := ((contDiffAt_coverCoord hch₀ (hgood (h3l x hx)).1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x
        ((ha₀.differentiable (by simp) (m + x)).hasDerivAt.comp_const_add m x)
    exact (hasDerivAt_pi.1 h2 2).const_mul d.sgn
  have hmono : StrictMonoOn κ (Icc (-(3 * l)) (3 * l)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hκd x (abs_le.2 hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hκd x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)).deriv]
    exact (hgood (h3l x (abs_le.2 ⟨hx.1.le, hx.2.le⟩))).2.1
  have hκ0 : κ 0 = 0 := by simp [κ, hzero]
  have hpos : 0 < κ (l / 2) := hκ0.symm.trans_lt
    (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  have hneg : κ (-(l / 2)) < 0 := (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith : -(l / 2) < 0)).trans_eq hκ0
  refine ⟨ρ, l, min (κ (l / 2)) (-κ (-(l / 2))) / 2, ?_, hl, min_le_right _ _,
    half_pos (lt_min hpos (neg_pos.2 hneg)), fun x hx => hgood (h3l x hx),
    fun x hx hx3 => ⟨fun hx0 => ?_, fun hx0 => ?_⟩⟩
  · rw [hρdef]
    split_ifs <;> norm_num
  · rw [abs_of_neg hx0] at hx
    have := hmono.monotoneOn (abs_le.1 hx3) ⟨by linarith, by linarith⟩
      (by linarith : x ≤ -(l / 2))
    linarith [min_le_right (κ (l / 2)) (-κ (-(l / 2)))]
  · rw [abs_of_pos hx0] at hx
    have := hmono.monotoneOn ⟨by linarith, by linarith⟩ (abs_le.1 hx3) hx
    linarith [min_le_left (κ (l / 2)) (-κ (-(l / 2)))]

/-- Along the tangency the flattened vector field is transverse to the core. -/
theorem linearIndependent_tangencyField {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ}
    (hch : B.IsAdaptedChart s U Φ) {e : ℝ} (he : e * e = 1) {χ : ℝ → ℝ} (hχ : χ 0 = 1)
    {a : ℝ → ℝ × ℂ} {θ : ℝ} (ha : DifferentiableAt ℝ a θ)
    (hmem : B.map s (SolidTorus.cover (a θ)) ∈ U)
    (harc : ∀ᶠ x in 𝓝 θ, ∃ b, coverCoord B s Φ (a x) = tangencyArc e 0 b)
    (hspeed : 0 < e * fderiv ℝ (coverCoord B s Φ) (a θ) (deriv a θ) 2) {w : ℝ × ℂ}
    (hw : (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a θ)) w =
        B.vectorField s (SolidTorus.cover (a θ))) :
    LinearIndependent ℝ ![deriv a θ, tangencyField B s Φ e χ (a θ) w] := by
  set y := coverCoord B s Φ
  set P := fderiv ℝ y (a θ)
  set D := e * P (deriv a θ) 2
  set κ := e * y (a θ) 2 with hκ
  obtain ⟨c', hc', hPv⟩ := exists_fderiv_coverCoord_field hch hmem hw
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hyarc : ∀ᶠ x in 𝓝 θ, y (a x) = tangencyArc e 0 (e * y (a x) 2) := by
    filter_upwards [harc] with x ⟨b, hb⟩
    rw [hb, show tangencyArc e 0 b 2 = e * b from rfl, ← mul_assoc, he, one_mul]
  have hdy : HasDerivAt (fun x => y (a x)) (P (deriv a θ)) θ :=
    ((contDiffAt_coverCoord hch hmem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      θ ha.hasDerivAt
  have hκd : HasDerivAt (fun x => e * y (a x) 2) D θ := (hasDerivAt_pi.1 hdy 2).const_mul e
  have hPd : P (deriv a θ) = ![2 * κ * D, 3 * κ ^ 2 * D, e * D] := by
    have harcd : HasDerivAt (fun x => tangencyArc e 0 (e * y (a x) 2))
        ![2 * κ * D, 3 * κ ^ 2 * D, e * D] θ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [tangencyArc, hκ] using hκd.fun_pow 2
      · simpa [tangencyArc, hκ] using hκd.fun_pow 3
      · simpa [tangencyArc] using hκd.const_mul e
    exact hdy.unique (harcd.congr_of_eventuallyEq hyarc)
  have hPw : P (tangencyField B s Φ e χ (a θ) w) = ![0, -(χ κ * e * c'), (1 - χ κ) * c'] := by
    rw [tangencyField, map_add, map_smul, map_sub,
      (isInvertible_fderiv_coverCoord hch hmem).self_apply_inverse, hPv]
    funext i
    fin_cases i <;> simp [hκ, y] <;> ring
  refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
  have h3 := congrArg P hpq
  rw [map_add, map_smul, map_smul, map_zero, hPd, hPw] at h3
  have c0 : p * (2 * κ * D) = 0 := by simpa using congrFun h3 0
  have c1 : p * (3 * κ ^ 2 * D) - q * (χ κ * e * c') = 0 := by
    simpa [sub_eq_add_neg] using congrFun h3 1
  have c2 : p * (e * D) + q * ((1 - χ κ) * c') = 0 := by simpa using congrFun h3 2
  have hp : p = 0 := by
    by_cases hκz : κ = 0
    · rw [hκz, hχ, sub_self, zero_mul, mul_zero, add_zero] at c2
      exact (mul_eq_zero.1 c2).resolve_right (mul_ne_zero he0 hspeed.ne')
    · exact (mul_eq_zero.1 c0).resolve_right
        (mul_ne_zero (mul_ne_zero two_ne_zero hκz) hspeed.ne')
  subst hp
  refine ⟨rfl, ?_⟩
  have q1 : q * (χ κ) = 0 := by
    have : q * χ κ * (e * c') = 0 := by linear_combination -c1
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero he0 hc')
  have q2 : q * (1 - χ κ) = 0 := by
    have : q * (1 - χ κ) * c' = 0 := by linear_combination c2
    exact (mul_eq_zero.1 this).resolve_right hc'
  linear_combination q1 + q2

/-- The field flattened in a window of the tangency gives a germ of bands. -/
theorem isBandGermMod_windowField {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ}
    (hch : B.IsAdaptedChart s U Φ) {e : ℝ} (he : e * e = 1) {χ : ℝ → ℝ} (hχ : χ 0 = 1) {n : ℕ}
    {a v : Fin n → ℝ → ℝ × ℂ} {k₀ : Fin n} {m l : ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hw : ∀ k, ContDiff ℝ ∞ (windowField B s Φ e χ k₀ m l a v k))
    (hap : ∀ k θ, a k (θ + 1) - a k θ ∈ SolidTorus.deck)
    (hwp : ∀ k θ, windowField B s Φ e χ k₀ m l a v k (θ + 1) =
      windowField B s Φ e χ k₀ m l a v k θ)
    (hinj : ∀ i j θ θ', SolidTorus.cover (a i θ) = SolidTorus.cover (a j θ') →
      i = j ∧ ∃ z : ℤ, θ' = θ + z)
    (hl : 0 < l)
    (hξ : ∀ k θ, (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a k θ)) (v k θ) =
        B.vectorField s (SolidTorus.cover (a k θ)))
    (hwin : ∀ x, |x| < l → B.map s (SolidTorus.cover (a k₀ (m + x))) ∈ U ∧
      0 < e * fderiv ℝ (coverCoord B s Φ) (a k₀ (m + x)) (deriv (a k₀) (m + x)) 2)
    (harc : ∀ θ, B.map s (SolidTorus.cover (a k₀ θ)) ∈ U →
      ∃ b, coverCoord B s Φ (a k₀ θ) = tangencyArc e 0 b)
    (hind : ∀ k θ, (k ≠ k₀ ∨ ∀ j : ℤ, θ ≠ m + j) →
      LinearIndependent ℝ ![deriv (a k) θ, v k θ]) :
    IsBandGermMod SolidTorus.deck
      fun k => SolidTorus.fieldLift (a k) (windowField B s Φ e χ k₀ m l a v k) := by
  have hπ := SolidTorus.isLatticeCover_cover
  refine ⟨fun k => SolidTorus.contDiff_fieldLift (ha k) (hw k), fun k θ t => ?_,
    fun k θ => ?_, fun i j θ θ' h => ?_⟩
  · simp only [SolidTorus.fieldLift, hwp k θ, add_sub_add_right_eq_sub]
    exact hap k θ
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [SolidTorus.fderiv_fieldLift (ha k) (hw k)] at hx
    suffices h : LinearIndependent ℝ ![deriv (a k) θ, windowField B s Φ e χ k₀ m l a v k θ] by
      obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 h _ _ hx
      exact Prod.ext e1 e2
    by_cases hin : k = k₀ ∧ |StripSurgery.coord m 1 θ| < l
    swap
    · rw [show windowField B s Φ e χ k₀ m l a v k θ = v k θ from if_neg hin]
      refine hind k θ ?_
      by_cases hk : k = k₀
      · refine Or.inr fun j hj => hin ⟨hk, ?_⟩
        have := StripSurgery.coord_apply one_ne_zero m (t := 0) (by norm_num) j
        rw [mul_zero, add_zero, ← hj] at this
        rw [this, abs_zero]
        exact hl
      · exact Or.inl hk
    obtain ⟨rfl, hx'⟩ := hin
    rw [show windowField B s Φ e χ k m l a v k θ = tangencyField B s Φ e χ (a k θ) (v k θ) from
      if_pos ⟨rfl, hx'⟩]
    have hsub := apply_coord_sub_mem (m := m) hap k θ
    obtain ⟨hmem, hsp⟩ := hwin _ hx'
    rw [(hπ.2.2.2 _ _).2 hsub] at hmem
    refine linearIndependent_tangencyField hch he hχ ((ha k).differentiable (by simp) θ) hmem ?_ ?_
      (hξ k θ)
    · filter_upwards [(((B.contMDiff_map_time s).continuous.comp
        SolidTorus.contMDiff_cover.continuous).comp (ha k).continuous).continuousAt.eventually
        (hch.1.mem_nhds hmem)] with θ' hθ'
      exact harc θ' hθ'
    · have he1 : deriv (a k) (m + StripSurgery.coord m 1 θ) = deriv (a k) θ := by
        rw [show m + StripSurgery.coord m 1 θ = θ + ((-round (θ - m) : ℤ) : ℝ) by
          rw [AxisWindow.coord_one]
          push_cast
          ring]
        simpa using (Hyperbolic.deriv_periodic (ha k).continuous (hap k)).int_mul
          (-round (θ - m)) θ
      rwa [he1, fderiv_coverCoord_eq_of_sub_mem hsub] at hsp
  · simp only [SolidTorus.fieldLift_core] at h
    exact hinj i j θ θ' ((hπ.2.2.2 _ _).2 h)

/-- **Estimates along the window.**  At nearby times and near the core of the framing change in
its window the coordinates, the speeds and the flattened field are near those of the framing
change. -/
theorem eventually_window (hγ : Continuous γ) {V : ℝ × (ℝ × ℂ) → ℝ × ℂ} (hV : Continuous V)
    {a₀ : ℝ → ℝ × ℂ} (ha₀ : ContDiff ℝ ∞ a₀) {m ρ : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {K : Set ℝ} (hK : IsCompact K)
    (hgood : ∀ x ∈ K, B.map (S.time (γ t₀)) (SolidTorus.cover (a₀ (m + x))) ∈ d.dom t₀ ∧
      0 < d.sgn * fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ (m + x))
        (deriv a₀ (m + x)) 2 ∧
      0 < ρ * fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ (m + x))
        (V (S.time (γ t₀), a₀ (m + x))) 2)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[d.times] t₀ ×ˢ 𝓝[>] 0, ∀ x ∈ K, ∀ w : (ℝ × ℂ) × (ℝ × ℂ),
      dist w (a₀ (m + x), deriv a₀ (m + x)) < p.2 →
      B.map (S.time (γ p.1)) (SolidTorus.cover w.1) ∈ d.dom p.1 ∧
      |d.sgn * coverCoord B (S.time (γ p.1)) (d.coord p.1) w.1 2 -
        d.sgn * coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ (m + x)) 2| < δ ∧
      0 < d.sgn * fderiv ℝ (coverCoord B (S.time (γ p.1)) (d.coord p.1)) w.1 w.2 2 ∧
      0 < ρ * fderiv ℝ (coverCoord B (S.time (γ p.1)) (d.coord p.1)) w.1
        (V (S.time (γ p.1), w.1)) 2 ∧
      ‖tangencyField B (S.time (γ p.1)) (d.coord p.1) d.sgn χ w.1 (V (S.time (γ p.1), w.1)) -
        tangencyField B (S.time (γ t₀)) (d.coord t₀) d.sgn χ (a₀ (m + x))
          (V (S.time (γ t₀), a₀ (m + x)))‖ < ε := by
  set τ : ℝ → ℝ := fun t => S.time (γ t)
  have hτc : Continuous τ := S.continuous_time.comp hγ
  set e := d.sgn
  have hch₀ := d.isAdaptedChart t₀ d.mem_times
  set y₀ := coverCoord B (τ t₀) (d.coord t₀)
  have hline : Continuous fun x => a₀ (m + x) :=
    ha₀.continuous.comp (continuous_const.add continuous_id)
  refine eventually_forall_near_graph hK
    (P := fun t x w => B.map (τ t) (SolidTorus.cover w.1) ∈ d.dom t ∧
      |e * coverCoord B (τ t) (d.coord t) w.1 2 - e * y₀ (a₀ (m + x)) 2| < δ ∧
      0 < e * fderiv ℝ (coverCoord B (τ t) (d.coord t)) w.1 w.2 2 ∧
      0 < ρ * fderiv ℝ (coverCoord B (τ t) (d.coord t)) w.1 (V (τ t, w.1)) 2 ∧
      ‖tangencyField B (τ t) (d.coord t) e χ w.1 (V (τ t, w.1)) -
        tangencyField B (τ t₀) (d.coord t₀) e χ (a₀ (m + x)) (V (τ t₀, a₀ (m + x)))‖ < ε)
    (hline.prodMk ((ha₀.continuous_deriv (by simp)).comp (continuous_const.add continuous_id)))
    fun x₀ hx₀ => ?_
  obtain ⟨hm₁, hspeed₁, hsign₁⟩ := hgood x₀ hx₀
  obtain ⟨hin, hy, hP⟩ := d.tendsto_coverCoord hγ hm₁
  set a₁ := a₀ (m + x₀) with ha₁
  set F : Filter (ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ)) :=
    𝓝[d.times] t₀ ×ˢ 𝓝 (x₀, a₁, deriv a₀ (m + x₀))
  have ha : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) => (q.1, q.2.2.1)) F
      (𝓝[d.times] t₀ ×ˢ 𝓝 a₁) :=
    tendsto_fst.prodMk ((continuous_snd.fst.tendsto _).comp tendsto_snd)
  have hb : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) => q.2.2.2) F
      (𝓝 (deriv a₀ (m + x₀))) := (continuous_snd.snd.tendsto _).comp tendsto_snd
  have hx : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) => q.2.1) F (𝓝 x₀) :=
    (continuous_fst.tendsto _).comp tendsto_snd
  have hv : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) => V (τ q.1, q.2.2.1)) F
      (𝓝 (V (τ t₀, a₁))) :=
    (hV.tendsto _).comp ((((hτc.tendsto t₀).mono_left nhdsWithin_le_nhds).comp
      tendsto_fst).prodMk_nhds ((continuous_snd.fst.tendsto _).comp tendsto_snd))
  have happ : Continuous fun q : ((ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ)) × (ℝ × ℂ) => q.1 q.2 :=
    isBoundedBilinearMap_apply.continuous
  have hPa := hP.comp ha
  have hPb := (happ.tendsto _).comp (hPa.prodMk_nhds hb)
  have hPv := (happ.tendsto _).comp (hPa.prodMk_nhds hv)
  have hinv := (isInvertible_fderiv_coverCoord hch₀ hm₁).contDiffAt_map_inverse
    (n := ∞) |>.continuousAt.tendsto.comp hPa
  have hvec : Continuous fun u : Fin 3 → ℝ => (![0, -(e * u 2), 0] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (continuous_const.mul (continuous_apply 2)).neg
    · exact continuous_const
  have hw : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) =>
      (fderiv ℝ (coverCoord B (τ q.1) (d.coord q.1)) q.2.2.1).inverse
        ![0, -(e * fderiv ℝ (coverCoord B (τ q.1) (d.coord q.1)) q.2.2.1 (V (τ q.1, q.2.2.1)) 2),
          0]) F
      (𝓝 ((fderiv ℝ y₀ a₁).inverse ![0, -(e * fderiv ℝ y₀ a₁ (V (τ t₀, a₁)) 2), 0])) :=
    ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hinv.prodMk_nhds ((hvec.tendsto _).comp hPv)) :)
  have hfield := hv.add ((((hχ.continuous.comp
    ((continuous_const (y := e)).mul (continuous_apply 2))).tendsto _).comp (hy.comp ha)).smul
    (hw.sub hv))
  have hline' : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) × (ℝ × ℂ) => a₀ (m + q.2.1)) F (𝓝 a₁) :=
    (hline.tendsto x₀).comp hx
  have hfield₀ := ((contDiffAt_tangencyField (e := e) hch₀ hm₁ hχ
    (V (τ t₀, a₁))).continuousAt.tendsto).comp (hline'.prodMk_nhds
      ((hV.tendsto _).comp ((tendsto_const_nhds (x := τ t₀)).prodMk_nhds hline')))
  have hκ := ((((continuous_apply 2).tendsto _).comp (hy.comp ha)).const_mul e).sub
    ((((continuous_apply 2).tendsto _).comp
      ((contDiffAt_coverCoord hch₀ hm₁).continuousAt.tendsto.comp hline')).const_mul e)
  filter_upwards [ha.eventually hin, hκ.eventually (Metric.ball_mem_nhds _ hδ),
    (((continuous_apply 2).tendsto _).comp hPb).const_mul e |>.eventually (lt_mem_nhds hspeed₁),
    (((continuous_apply 2).tendsto _).comp hPv).const_mul ρ |>.eventually (lt_mem_nhds hsign₁),
    (hfield.sub hfield₀).eventually (Metric.ball_mem_nhds _ hε)] with q hdom hk hsp hsg hf
  refine ⟨hdom.2, ?_, hsp, hsg, ?_⟩
  · simpa [Real.dist_eq, Metric.mem_ball, y₀] using hk
  · have hf' := mem_ball_iff_norm.1 hf
    simpa [tangencyField, y₀, τ, ha₁] using hf'

/-- **The class at nearby times.**  Let the cores at the time of the framing change run, near the
parameter `m` of the core `k₀`, along the boundary of the model through the point of tangency in
the direction of the model, and be transverse to the vector field elsewhere.  Then for nearby
times, cores near them in the first derivatives on a period which run along the model of their
time give with the vector field germs of bands of the class of one germ times `a` to the power `0`
or `e`. -/
theorem exists_pos_eventually_ofClass (hγ : Continuous γ) {V : ℝ × (ℝ × ℂ) → ℝ × ℂ}
    (hV : ContDiff ℝ ∞ V)
    (hVper : ∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x))
    (hVξ : ∀ s x, (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover x) (V (s, x)) =
        B.vectorField s (SolidTorus.cover x))
    {n : ℕ} {a₀ : Fin n → ℝ → ℝ × ℂ} (ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k))
    (ha₀p : ∀ k θ, a₀ k (θ + 1) - a₀ k θ ∈ SolidTorus.deck)
    (hinj₀ : ∀ i j θ θ', SolidTorus.cover (a₀ i θ) = SolidTorus.cover (a₀ j θ') →
      i = j ∧ ∃ z : ℤ, θ' = θ + z)
    {k₀ : Fin n} {m : ℝ}
    (hmem : B.map (S.time (γ t₀)) (SolidTorus.cover (a₀ k₀ m)) ∈ d.dom t₀)
    (hzero : coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ k₀ m) = 0)
    (hspeed : 0 < d.sgn *
      fderiv ℝ (coverCoord B (S.time (γ t₀)) (d.coord t₀)) (a₀ k₀ m) (deriv (a₀ k₀) m) 2)
    (harc₀ : ∀ θ, B.map (S.time (γ t₀)) (SolidTorus.cover (a₀ k₀ θ)) ∈ d.dom t₀ →
      ∃ a, coverCoord B (S.time (γ t₀)) (d.coord t₀) (a₀ k₀ θ) = tangencyArc d.sgn 0 a)
    (hind₀ : ∀ k θ, (k ≠ k₀ ∨ ∀ j : ℤ, θ ≠ m + j) →
      LinearIndependent ℝ ![deriv (a₀ k) θ, V (S.time (γ t₀), a₀ k θ)]) :
    ∃ (L₀ : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (ε : ℝ), 0 < ε ∧
      ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀, ∀ A' : Fin n → ℝ → ℝ × ℂ, (∀ k, ContDiff ℝ ∞ (A' k)) →
        (∀ k θ, A' k (θ + 1) - A' k θ ∈ SolidTorus.deck) →
        (∀ k, ∀ θ ∈ Icc (0 : ℝ) 1,
          ‖A' k θ - a₀ k θ‖ < ε ∧ ‖deriv (A' k) θ - deriv (a₀ k) θ‖ < ε) →
        (∀ θ, B.map (S.time (γ t)) (SolidTorus.cover (A' k₀ θ)) ∈ d.dom t →
          ∃ a, coverCoord B (S.time (γ t)) (d.coord t) (A' k₀ θ) =
            tangencyArc d.sgn (d.param t) a) →
        ∃ hgerm : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => SolidTorus.cover
            (SolidTorus.fieldLift (A' k) (fun θ => V (S.time (γ t), A' k θ)) p),
          Homfly.FramedSkein.ofClass B.orientation (framingVar (Circle × ℂ)) (genusVar (Circle × ℂ))
              (unknotValue (Circle × ℂ)) hgerm.linkClass =
            ((framingUnit (Circle × ℂ) ^ (if d.param t < 0 then d.idx else 0) : (Scalars _)ˣ) :
                Scalars (Circle × ℂ)) •
              Homfly.FramedSkein.ofClass B.orientation (framingVar (Circle × ℂ))
                (genusVar (Circle × ℂ)) (unknotValue (Circle × ℂ)) L₀ := by
  classical
  set τ : ℝ → ℝ := fun t => S.time (γ t)
  have hτc : Continuous τ := S.continuous_time.comp hγ
  set s₀ := τ t₀
  set e := d.sgn
  have hee : e * e = 1 := d.sgn_mul_self
  have hch₀ := d.isAdaptedChart t₀ d.mem_times
  obtain ⟨ρ, l, δ', hρ, hl, hl6, hδ', hwinx, hends⟩ := d.exists_window (ha₀ k₀) hmem hzero hspeed
    (v := fun p => V (s₀, p)) (hV.continuous.comp (continuous_const.prodMk continuous_id))
    (hVξ s₀ (a₀ k₀ m))
  set r : ℝ := l / 2 with hrdef
  have hr : 0 < r := half_pos hl
  have hrl : r < l := half_lt_self hl
  have hlt : ∀ {x : ℝ}, |x| < l → |x| ≤ 3 * l := fun {x} hx => by linarith
  -- the cut-off
  let bump : ContDiffBump (0 : ℝ) := ⟨δ' / 2, δ', by positivity, half_lt_self hδ'⟩
  set χ : ℝ → ℝ := fun a => bump a
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff
  have h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1 := fun a => ⟨bump.nonneg, bump.le_one⟩
  have h1 : ∀ a, |a| ≤ δ' / 2 → χ a = 1 := fun a ha =>
    bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_0_eq_abs] using ha)
  have h0 : ∀ a, δ' ≤ |a| → χ a = 0 := fun a ha =>
    bump.zero_of_le_dist (by simpa [Real.dist_0_eq_abs] using ha)
  -- the reference field
  set v₀ : Fin n → ℝ → ℝ × ℂ := fun k θ => V (s₀, a₀ k θ)
  have hv₀ : ∀ k, ContDiff ℝ ∞ (v₀ k) := fun k => hV.comp (contDiff_const.prodMk (ha₀ k))
  have hVp : ∀ (A' : ℝ → ℝ × ℂ), (∀ θ, A' (θ + 1) - A' θ ∈ SolidTorus.deck) → ∀ s θ,
      V (s, A' (θ + 1)) = V (s, A' θ) := fun A' hA' s θ => by
    rw [← hVper s (A' θ) _ (hA' θ), add_sub_cancel]
  have hv₀p : ∀ k θ, v₀ k (θ + 1) = v₀ k θ := fun k θ => hVp _ (ha₀p k) s₀ θ
  have hfar₀ : ∀ x, r ≤ |x| → |x| < l →
      χ (e * coverCoord B s₀ (d.coord t₀) (a₀ k₀ (m + x)) 2) = 0 := by
    intro x hx hxl
    refine h0 _ ?_
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact le_trans (by linarith [(hends x hx (hlt hxl)).1 hx0]) (neg_le_abs _)
    · linarith [abs_zero (α := ℝ)]
    · exact le_trans (by linarith [(hends x hx (hlt hxl)).2 hx0]) (le_abs_self _)
  set w₀ := windowField B s₀ (d.coord t₀) e χ k₀ m l a₀ v₀ with hw₀def
  have hw₀s : ∀ k, ContDiff ℝ ∞ (w₀ k) := fun k =>
    contDiff_windowField ha₀p hch₀ hrl hχ ha₀ hv₀ (fun x hx => (hwinx x (hlt hx)).1) hfar₀ k
  have hw₀p : ∀ k θ, w₀ k (θ + 1) = w₀ k θ := windowField_add_one ha₀p hv₀p
  have hπ := SolidTorus.isLatticeCover_cover
  have hshift : ∀ θ, m + StripSurgery.coord m 1 θ = θ + ((-round (θ - m) : ℤ) : ℝ) := fun θ => by
    rw [AxisWindow.coord_one]
    push_cast
    ring
  have hg₀ := isBandGermMod_windowField hch₀ hee (h1 0 (by rw [abs_zero]; positivity)) ha₀ hw₀s
    ha₀p hw₀p hinj₀ hl (fun k θ => hVξ s₀ (a₀ k θ))
    (fun x hx => ⟨(hwinx x (hlt hx)).1, (hwinx x (hlt hx)).2.1⟩) harc₀ hind₀
  obtain ⟨ε₀, hε₀, hclass⟩ :=
    SolidTorus.exists_pos_forall_fieldLift_near ha₀ hw₀s hw₀p hg₀
  have hgerm₀ := hπ.isBandGerm hg₀
  refine ⟨hgerm₀.linkClass, ?_⟩
  -- estimates uniform along the window and along a period
  have hQ := d.eventually_window hγ hV.continuous (ha₀ k₀) (m := m) (ρ := ρ) hχ
    (isCompact_Icc (a := -(3 * l)) (b := 3 * l)) (fun x hx => hwinx x (abs_le.2 hx)) hδ' hε₀
  have hper : ∀ᶠ p : ℝ × ℝ in 𝓝[d.times] t₀ ×ˢ 𝓝[>] 0, ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a : ℝ × ℂ,
      dist a (a₀ k θ) < p.2 → ‖V (τ p.1, a) - v₀ k θ‖ < ε₀ := by
    refine eventually_all.2 fun k => eventually_forall_near_graph isCompact_Icc
      (P := fun t θ a => ‖V (τ t, a) - v₀ k θ‖ < ε₀) (ha₀ k).continuous fun θ₀ _ => ?_
    have hv : Tendsto (fun q : ℝ × ℝ × (ℝ × ℂ) => V (τ q.1, q.2.2) - v₀ k q.2.1)
        (𝓝[d.times] t₀ ×ˢ 𝓝 (θ₀, a₀ k θ₀)) (𝓝 0) := by
      have h := ((hV.continuous.tendsto (s₀, a₀ k θ₀)).comp
        ((((hτc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := d.times))).comp
          (tendsto_fst (g := 𝓝 (θ₀, a₀ k θ₀)))).prodMk_nhds
          ((continuous_snd.tendsto _).comp tendsto_snd))).sub
        (((hv₀ k).continuous.tendsto θ₀).comp ((continuous_fst.tendsto _).comp tendsto_snd))
      rwa [sub_self] at h
    filter_upwards [hv.eventually (Metric.ball_mem_nhds _ hε₀)] with q hq
    simpa [Metric.mem_ball] using hq
  obtain ⟨pt, hpt, pε, hpε, hgood⟩ := eventually_prod_iff.1 (hQ.and hper)
  obtain ⟨ε₁, hε₁, hε₁0⟩ := (hpε.and self_mem_nhdsWithin).exists
  set ε := min ε₁ (min ε₀ 1)
  have hε₀' : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ε, lt_min hε₁0 (lt_min hε₀ one_pos), ?_⟩
  have hparam : Tendsto d.param (𝓝[d.times] t₀) (𝓝 0) := by
    simpa [ContinuousWithinAt, d.param_zero] using d.continuousOn_param t₀ d.mem_times
  have hsmall : ∀ᶠ t in 𝓝[d.times] t₀,
      -(3 * (δ' / 2) ^ 2) < d.param t ∧ -(1 / 3) < d.param t :=
    (hparam.eventually (lt_mem_nhds (neg_lt_zero.2 (by positivity)))).and
      (hparam.eventually (lt_mem_nhds (by norm_num)))
  filter_upwards [self_mem_nhdsWithin, (hpt.and hsmall).filter_mono
    (nhdsWithin_mono _ sdiff_subset)] with t ⟨htT, htne⟩ ⟨htgood, hgδ, hg3⟩ A' hA' hA'p hclose harc
  obtain ⟨hwinQ, hperQ⟩ := hgood htgood hε₁
  have hch := d.isAdaptedChart t htT
  set v' : Fin n → ℝ → ℝ × ℂ := fun k θ => V (τ t, A' k θ)
  have hv' : ∀ k, ContDiff ℝ ∞ (v' k) := fun k => hV.comp (contDiff_const.prodMk (hA' k))
  have hv'p : ∀ k θ, v' k (θ + 1) = v' k θ := fun k θ => hVp _ (hA'p k) (τ t) θ
  have hall : ∀ k θ, dist (A' k θ) (a₀ k θ) < ε₁ ∧
      dist (deriv (A' k) θ) (deriv (a₀ k) θ) < ε₁ := fun k θ => by
    obtain ⟨q1, q2⟩ := norm_sub_lt_of_forall_mem_Icc (hA' k) (ha₀ k) (hA'p k) (ha₀p k)
      ((min_le_right _ _).trans (min_le_right _ _)) (hclose k) θ
    rw [dist_eq_norm, dist_eq_norm]
    exact ⟨q1.trans_le (min_le_left _ _), q2.trans_le (min_le_left _ _)⟩
  have hwQ : ∀ x, |x| ≤ 3 * l → _ := fun x hx =>
    hwinQ x (abs_le.1 hx) (A' k₀ (m + x), deriv (A' k₀) (m + x))
      (max_lt (hall k₀ (m + x)).1 (hall k₀ (m + x)).2)
  have hleft : ∀ x, x ≤ -r → -l < x →
      e * coverCoord B (τ t) (d.coord t) (A' k₀ (m + x)) 2 ≤ -δ' := fun x hx hxl => by
    have hxa : |x| ≤ 3 * l := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := (abs_lt.1 (hwQ x hxa).2.1).2
    have h3 := (hends x (by rw [abs_of_neg (by linarith)]; linarith) hxa).1 (by linarith)
    linarith
  have hright : ∀ x, r ≤ x → x < l →
      δ' ≤ e * coverCoord B (τ t) (d.coord t) (A' k₀ (m + x)) 2 := fun x hx hxl => by
    have hxa : |x| ≤ 3 * l := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := (abs_lt.1 (hwQ x hxa).2.1).1
    have h3 := (hends x (hx.trans (le_abs_self x)) hxa).2 (by linarith)
    linarith
  have hfar : ∀ x, r ≤ |x| → |x| < l →
      χ (e * coverCoord B (τ t) (d.coord t) (A' k₀ (m + x)) 2) = 0 := fun x hx hxl => by
    refine h0 _ ?_
    rcases le_abs'.1 hx with h | h
    · exact (le_neg.1 (hleft x h (abs_lt.1 hxl).1)).trans (neg_le_abs _)
    · exact (hright x h (abs_lt.1 hxl).2).trans (le_abs_self _)
  set w := windowField B (τ t) (d.coord t) e χ k₀ m l A' v' with hwdef
  have hws : ∀ k, ContDiff ℝ ∞ (w k) := fun k =>
    contDiff_windowField hA'p hch hrl hχ hA' hv' (fun x hx => (hwQ x (hlt hx)).1) hfar k
  have hwp : ∀ k θ, w k (θ + 1) = w k θ := windowField_add_one hA'p hv'p
  have hwclose : ∀ k, ∀ θ ∈ Icc (0 : ℝ) 1, ‖w k θ - w₀ k θ‖ < ε₀ := by
    intro k θ hθ
    by_cases hin : k = k₀ ∧ |StripSurgery.coord m 1 θ| < l
    · obtain ⟨rfl, hx⟩ := hin
      set x := StripSurgery.coord m 1 θ with hxdef
      have e1 : w k (m + x) = w k θ := by
        rw [hxdef, hshift]
        simpa using (show Function.Periodic (w k) 1 from hwp k).int_mul (-round (θ - m)) θ
      have e2 : w₀ k (m + x) = w₀ k θ := by
        rw [hxdef, hshift]
        simpa using (show Function.Periodic (w₀ k) 1 from hw₀p k).int_mul (-round (θ - m)) θ
      have hco : StripSurgery.coord m 1 (m + x) = x := by
        simpa using StripSurgery.coord_apply one_ne_zero m (t := x)
          (by rw [one_mul]; linarith) 0
      rw [← e1, ← e2, hwdef, hw₀def]
      simp only [windowField, hco, and_self, hx, if_true]
      exact (hwQ x (hlt hx)).2.2.2.2
    · rw [show w k θ = v' k θ from if_neg hin, show w₀ k θ = v₀ k θ from if_neg hin]
      exact hperQ k θ hθ _ (hall k θ).1
  obtain ⟨W, hW, hfam₀, hfam, hcls⟩ := hclass A' w hA' hws hA'p hwp fun k θ hθ =>
    ⟨(hclose k θ hθ).1.trans_le hε₀', (hclose k θ hθ).2.trans_le hε₀', hwclose k θ hθ⟩
  -- the germ of the flattened field
  have hgw : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (A' k) (w k) p) := by
    have hf : ContDiff ℝ ∞ fun y : ℝ => W⁻¹ * y := contDiff_const.mul contDiff_id
    have hne : deriv (fun y : ℝ => W⁻¹ * y) 0 ≠ 0 := by simp [hW.ne']
    have h := hfam.isBandGerm.comp_width hf (by simp) hne
    simpa [thinBand, widthAffine, hW.ne', ← mul_assoc] using h
  have hmonoQ : ∀ x, |x| < l →
      0 < deriv (fun y => e * coverCoord B (τ t) (d.coord t) (A' k₀ (m + y)) 2) x := fun x hx => by
    have h2 :=
      ((contDiffAt_coverCoord hch (hwQ x (hlt hx)).1).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt x
          (((hA' k₀).differentiable (by simp) (m + x)).hasDerivAt.comp_const_add m x)
    refine lt_of_lt_of_eq (hwQ x (hlt hx)).2.2.1 (HasDerivAt.deriv ?_).symm
    exact (hasDerivAt_pi.1 h2 2).const_mul e
  have key := exists_ofClass_tangencyWindow (framingUnit (Circle × ℂ)) (genusVar (Circle × ℂ))
    (unknotValue (Circle × ℂ)) hch d.sgn_eq d.cast_idx hρ hχ h01 h1 h0 (half_pos hδ') hδ'
    (d.param_ne t htT htne) hgδ hg3 hA' hv' hA'p hv'p (fun k θ => hVξ (τ t) (A' k θ))
    hr hrl (by linarith) (fun x hx => (hwQ x hx).1)
    (fun x hx => harc (m + x) (hwQ x (hlt hx)).1) hmonoQ
    hleft hright (fun x hx => (hwQ x (hlt hx)).2.2.2.1) hgw
  have hcls' : hgw.linkClass = hgerm₀.linkClass :=
    (hgw.linkClass_eq_mk_thinBand hW hfam).trans
      (hcls.symm.trans (hgerm₀.linkClass_eq_mk_thinBand hW hfam₀).symm)
  rw [hcls'] at key
  exact key

end FramingChangeData

end SkeinsOnBranes

end
