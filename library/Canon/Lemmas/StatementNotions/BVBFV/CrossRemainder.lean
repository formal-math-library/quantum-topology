/-
Between the sides of a seam the joined propagator of gauge fixings with image charges is continuous
in collar charts up to a small remainder.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossCollar
import Canon.Lemmas.StatementNotions.BVBFV.SeamPropagators

/-!
# The joined propagator between the sides of a seam

Let the propagators of two pieces have image charges at the seam.  From a point of the second piece
to a point of the first, the joined propagator less twice the charge is, in collar charts, a form
continuous up to the axes and a remainder small at the corner.

## Main results

* `StatementNotions.BVBFV.HasSeamPropagators.exists_crossSmallRemainder`
-/

open MeasureTheory Metric Set Filter Function AngularForm
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold BoundaryGluing GaugeFixing ResidualBases)
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.CrossPropagator hiding horizontal_seamInclusion
open QuantisationTheory.BVBFV.SeamRegularisation (SquashedCoordinates IsSeamCollar collarReading
  collarChart IsCrossSmallRemainder)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ} {ν : Coord N}
  {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta R : P.PairForm (n + 1)} {V : Set P.M} {B : G.S × ℝ → P.M} {δ : ℝ} {O : Set (P.M × P.M)}

/-- **The cross part of the rest**: continuous up to the axes and a remainder small at the
corner. -/
theorem HasSeamPropagators.exists_crossSmallRemainder (hg : HasSeamPropagators G A r g₁ g₂)
    (hS : IsSeamGeometry G A es t ν r W p) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (hVW : V ⊆ W)
    (hC : IsSeamCollar (k := n + 1) G.seam V B p t δ) (hO : IsOpen O)
    (hOs : ∀ s, (G.seam s, G.seam s) ∈ O)
    (hR : ∀ y ∈ O, t y.1 < 0 → 0 < t y.2 → R y = eta y - (2 : ℝ) • meanPullback A A.e A.e y)
    (s : G.S) {x : Coord (n + 1)} (hx : x ∈ (extChartAt (𝓡 (n + 1)) s).target) :
    ∃ (r₀ : ℝ) (g₃ : SquashedCoordinates (n + 1) →
        (SquashedCoordinates (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      0 < r₀ ∧ ContinuousOn g₃ (closedBall ((x, x), 0) r₀ ∩ {z | z.2.1 ≤ 0 ∧ 0 ≤ z.2.2}) ∧
      IsCrossSmallRemainder (closedBall ((x, x), 0) r₀) (collarReading B s s R) g₃ := by
  obtain ⟨y₀, τ, hUa, hψ, hinj, hψt, hτB⟩ := exists_straightCollar hC s hx
  set I := 𝓡∂ (n + 2)
  set e₀ := extChartAt (𝓡 (n + 1)) s
  set φ := extChartAt I y₀
  set U := τ.target
  set w := seamInclusion x
  obtain ⟨γ₁, hγ₁, hg₁⟩ := hg.germ_fst
  obtain ⟨γ₂, hγ₂, hg₂⟩ := hg.germ_snd
  set Gr : Coord (n + 2) → Coord N := fun u => es (G.seam (e₀.symm (horizontal u)))
  have hψW : MapsTo (φ.symm ∘ τ.symm) U W := fun u hu => hVW (hτB u hu).2.2.2.1
  have hℓ : ∀ u ∈ U, t (φ.symm (τ.symm u)) = heightForm (n + 1) u := fun u hu =>
    (hτB u hu).2.2.2.2
  have hψB : ∀ u ∈ U, φ.symm (τ.symm u) = B (e₀.symm (horizontal u), u 0) := fun u hu =>
    (hτB u hu).2.2.1
  have hEq : EqOn Gr (es ∘ φ.symm ∘ τ.symm) U := fun u hu => by
    show _ = es (φ.symm (τ.symm u))
    have hW' : φ.symm (τ.symm u) ∈ W := hψW hu
    rw [hS.horizontal_eq _ hW', hψB u hu,
      (hC.param_mem _ ⟨mem_univ _, abs_lt.1 (hτB u hu).2.1⟩).2.1]
  have hGh : ∀ u, Gr u = Gr (seamInclusion (horizontal u)) := fun u => by
    simp only [Gr, horizontal_seamInclusion]
  obtain ⟨ε, r₁, χ, k, k', Φ, Ψ, ρ, hr₁, hr₁ε, hr₁U, hone, -, hM, hρ, hread⟩ :=
    exists_crossReading G hS.frame hS.immersion_eq hS.shift hS.orientation
      hS.contMDiffOn_reflection hS.reflection hS.range_subset hS.height_eq_zero hC hS.height_fst
      hS.height_snd hγ₁ hγ₂ hg₁ hg₂ hJ hx hUa rfl rfl hψ hinj hψt hψW hℓ hψB hEq hGh
  have hF : IsSeamChart Gr ν (heightForm (n + 1)) U :=
    (isSeamChart_straightened hS.frame hS.immersion_eq y₀ τ.open_target hψ hinj hψt hψW hℓ
      ).congr_graph hEq
  -- the two points near the seam point
  have hw : φ.symm (τ.symm w) = G.seam (e₀.symm x) := by
    rw [hψB w hUa, horizontal_seamInclusion, seamInclusion_zero, hC.param_zero]
  have hpt : ContinuousOn (φ.symm ∘ τ.symm) U :=
    (continuousOn_extChartAt_symm y₀).comp hψ.continuousOn fun u hu => interior_subset (hψt hu)
  have hnear : ∀ᶠ q : Coord (n + 2) × Coord (n + 2) in 𝓝 (w, w),
      (q.1 ∈ U ∧ q.2 ∈ U) ∧ (φ.symm (τ.symm q.1), φ.symm (τ.symm q.2)) ∈ O := by
    have hUU := (τ.open_target.prod τ.open_target).mem_nhds
      (show (w, w) ∈ U ×ˢ U from ⟨hUa, hUa⟩)
    have hc₁ : ContinuousAt (φ.symm ∘ τ.symm) w := hpt.continuousAt (τ.open_target.mem_nhds hUa)
    have hc := hc₁.prodMap' hc₁
    refine Filter.Eventually.and hUU (hc.preimage_mem_nhds (hO.mem_nhds ?_))
    show (φ.symm (τ.symm w), φ.symm (τ.symm w)) ∈ O
    rw [hw]
    exact hOs _
  obtain ⟨ρO, hρO, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r₀ := min (r₁ / 4) (ρO / 4)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hsp : ∀ z ∈ closedBall (((x, x), 0) : SquashedCoordinates (n + 1)) r₀,
      (straightPair n z).1 ∈ closedBall w (2 * r₀) ∧
        (straightPair n z).2 ∈ closedBall w (2 * r₀) := by
    intro z hz
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, dist_eq_norm,
      dist_eq_norm] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have hz3 : ‖z.2‖ ≤ r₀ := by simpa [dist_eq_norm] using h3
    have key : ∀ (a : Coord (n + 1)) (h : ℝ), ‖a - x‖ ≤ r₀ → |h| ≤ r₀ →
        seamInclusion a + h • normalVector ∈ closedBall w (2 * r₀) := fun a h ha hh => by
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm, ← map_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_seamInclusion, norm_smul, show ‖(normalVector : Coord (n + 2))‖ = 1 by
        simp [normalVector], mul_one, Real.norm_eq_abs]
      linarith
    rw [straightPair_apply]
    exact ⟨key _ _ h1 ((norm_fst_le z.2).trans hz3),
      key _ _ h2 ((norm_snd_le z.2).trans hz3)⟩
  have hr₁' : 2 * r₀ ≤ r₁ := by linarith [min_le_left (r₁ / 4) (ρO / 4)]
  set g₃ : SquashedCoordinates (n + 1) → (SquashedCoordinates (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    fun z => (ρ (straightPair n z)).compContinuousLinearMap (straightPair n)
  refine ⟨r₀, g₃, hr₀, ?_, ?_⟩
  · refine (ContinuousAlternatingMap.compContinuousLinearMapCLM (straightPair n)).continuous
      |>.comp_continuousOn (hρ.comp (straightPair n).continuous.continuousOn fun z hz => ?_)
    obtain ⟨h1, h2⟩ := hsp z hz.1
    have e1 : (straightPair n z).1 0 = z.2.1 := by simp [straightPair_apply, normalVector]
    have e2 : (straightPair n z).2 0 = z.2.2 := by simp [straightPair_apply, normalVector]
    exact ⟨⟨closedBall_subset_closedBall hr₁' h1, show _ ≤ (0 : ℝ) from e1 ▸ hz.2.1⟩,
      closedBall_subset_closedBall hr₁' h2, show (0 : ℝ) ≤ _ from e2 ▸ hz.2.2⟩
  refine isCrossSmallRemainder_of_balance A.contDiff_g A.support_g hS.radial hF hGh hM hone
    continuousOn_const continuousOn_const
    (by linarith [min_le_left (r₁ / 4) (ρO / 4)])
    ((closedBall_subset_closedBall (by linarith [min_le_left (r₁ / 4) (ρO / 4)])).trans hr₁U)
    (fun b _ hb => crossBalance A.contDiff_g A.support_g hS.radial A.integral_g hF hGh _ hb)
    fun z hz hz1 hz2 u => ?_
  obtain ⟨h1, h2⟩ := hsp z hz
  obtain ⟨⟨hU1, hU2⟩, hmem⟩ := hball (straightPair n z) (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt h1 (by linarith [min_le_right (r₁ / 4) (ρO / 4)]))
      (lt_of_le_of_lt h2 (by linarith [min_le_right (r₁ / 4) (ρO / 4)])))
  set a := (straightPair n z).1
  set b := (straightPair n z).2
  have ha0 : a 0 = z.2.1 := by simp [a, straightPair_apply, normalVector]
  have hb0 : b 0 = z.2.2 := by simp [b, straightPair_apply, normalVector]
  have hψt' : MapsTo τ.symm U φ.target := hψt.mono_right interior_subset
  rw [collarReading_eq_chartReading R τ.open_target
    (fun v hv => (hψ.contDiffAt (τ.open_target.mem_nhds hv)).differentiableAt (by simp)) hψt' hψB
    hU1 hU2]
  have hRv := hR _ hmem (by rw [hℓ a hU1]; simpa [ha0] using hz1)
    (by rw [hℓ b hU2]; simpa [hb0] using hz2)
  have e1 : chartReading y₀ τ.symm R (straightPair n z) =
      chartReading y₀ τ.symm (eta - (2 : ℝ) • meanPullback A A.e A.e) (straightPair n z) :=
    congrArg (fun F : (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ =>
      F.compContinuousLinearMap ((collarTangent y₀ τ.symm a).prodMap (collarTangent y₀ τ.symm b)))
      hRv
  have hwm : mirror w = w := mirror_eq_self (seamInclusion_zero x)
  have hma : mirror a ∈ closedBall w r₁ := by
    rw [mem_closedBall, dist_eq_norm, ← hwm, ← map_sub, norm_mirror, ← dist_eq_norm]
    exact closedBall_subset_closedBall hr₁' h1
  have key := hread (mirror a) hma b (closedBall_subset_closedBall hr₁' h2)
    (by rw [mirror_zero, ha0]; linarith) (hb0 ▸ hz2) fun i => mirrorFst (straightPair n (u i))
  simp only [mirror_mirror, mirrorFst, ContinuousLinearMap.coe_prodMap', Prod.map,
    ContinuousLinearMap.id_apply] at key
  rw [e1]
  refine key.trans ?_
  simp only [cornerEdge, readOrder, mirrorFst, cond_true, cond_false,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.coe_prodMap', Prod.map, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', mirror_mirror, zero_apply, g₃, Prod.swap, a, b]
  ring

end StatementNotions.BVBFV

end
