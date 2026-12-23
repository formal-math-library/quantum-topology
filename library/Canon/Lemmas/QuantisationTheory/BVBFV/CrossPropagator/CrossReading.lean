/-
The rest between the sides at a corner: two kernels, two edges and a continuous form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossEdges
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossModel
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.EtaReading
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.HemisphereEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.SideSign
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideLeg

/-!
# The rest between the sides at a corner

Let the propagators of two pieces be near the seam image charges up to smooth forms.  In straight
coordinates at a seam point the joined propagator less twice the charge, at a point mirrored to the
second side and a point of the first, is the composite over the seam of two kernels of a corner
model, plus the edge between the points in the two orders, plus a form which is continuous up to
the seam.  The factors of the germs and of the edges balance.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.crossBalance`: the factors balance.
* `QuantisationTheory.BVBFV.CrossPropagator.exists_crossReading`: the reading.
-/

open MeasureTheory Metric Set Filter Function AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open _root_.BVBFV (PolarisedManifold BoundaryGluing GaugeFixing ResidualBases)
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamFrame IsSeamCollar)
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- A seam chart is one for an equal horizontal part. -/
theorem _root_.QuantisationTheory.BVBFV.ClusterLimit.IsSeamChart.congr_graph
    {G G₀ : Coord (n + 1) → Coord N} {ν : Coord N} {ℓ : Coord (n + 1) →L[ℝ] ℝ}
    {U : Set (Coord (n + 1))} (hF : IsSeamChart G₀ ν ℓ U) (h : EqOn G G₀ U) :
    IsSeamChart G ν ℓ U := by
  have hd : ∀ x ∈ U, seamDeriv G ν ℓ x = seamDeriv G₀ ν ℓ x := fun x hx => by
    rw [seamDeriv, seamDeriv, (h.eventuallyEq_of_mem (hF.isOpen.mem_nhds hx)).fderiv_eq]
  exact ⟨hF.isOpen, hF.contDiffOn.congr h, hF.norm_normal,
    fun x hx => by rw [h hx]; exact hF.inner_eq_zero x hx,
    fun x hx => by rw [hd x hx]; exact hF.immersive x hx,
    fun x hx => by rw [hd x hx]; exact hF.mem_range x hx⟩

/-- **The factors of the germs and of the edges balance.** -/
theorem crossBalance {g : Coord N → ℝ} {εg : ℝ} (hg : ContDiff ℝ ∞ g)
    (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ εg) (hrad : ∀ x y : Coord N, ‖x‖ = ‖y‖ → g x = g y)
    (hint : ∫ x, g x = 1) {G : Coord (n + 2) → Coord N} {ν : Coord N}
    {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν (heightForm (n + 1)) U)
    (hGh : ∀ x, G x = G (seamInclusion (horizontal x))) (S : ℝ)
    {b : EuclideanSpace ℝ (Fin (n + 1))} (hb : seamInclusion b ∈ U) :
    16 * ((-1) ^ n * 2⁻¹) * (S * 2⁻¹) * (∫ a : Coord (n + 1),
        universalEdge g (imageDeriv G ν (seamInclusion b))
          (imageDeriv G ν (seamInclusion b) (normalVector + seamInclusion a))
          fun i => (0, imageDeriv G ν (seamInclusion b) (seamInclusion (seamFrame i)))) * (-1) ^ n +
      (-S + (-1) ^ n * -((-1) ^ n * S)) = 0 := by
  set L := imageDeriv G ν (seamInclusion b)
  have h0 : L normalVector = ν := by
    have h := fderiv_normalVector hF hGh (x := seamInclusion b) (by simpa using hb)
    simp [L, seamDeriv, h, heightForm]
  rw [integral_universalEdge_hemisphere hg hε hrad (hF.immersive _ hb) (fun v hv => by
    show ⟪L v, L normalVector⟫ = 0
    rw [h0, real_inner_comm, hF.inner_seamDeriv hb]
    exact hv), hint]
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination S * hsq

variable {P₁ P₂ P : PolarisedManifold (n + 1)} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm (n + 1)} {γ₁ : P₁.PairForm (n + 1)} {γ₂ : P₂.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ} {ν : Coord N}
  {r : P.M → P.M} {W : Set P.M} {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ : ℝ}
  (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hs : ∀ x, A.s x = 0) (hAo : A.orientation = P.orientation)
  (hr : ContMDiffOn (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ r W)
  (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)
  (hsW : range G.seam ⊆ W)
  (ht0 : ∀ x ∈ W, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x))
  (hC : IsSeamCollar (k := n + 1) G.seam V B p t δ)
  (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 2)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
    (EuclideanSpace.single 0 1))
  (hneg : ∀ s, mvfderiv (𝓡∂ (n + 2)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
    (EuclideanSpace.single 0 1) < 0)
  (hγ₁ : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) γ₁)
  (hγ₂ : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) γ₂)
  (hg₁ : ∀ s, ∀ᶠ q in 𝓝 (P₁.incl (G.seam₁ s), P₁.incl (G.seam₁ s)), gf₁.propagator q =
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl))
      (meanPullback A A.e A.e - Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ₁ q)
  (hg₂ : ∀ s, ∀ᶠ q in 𝓝 (P₂.incl (G.seam₂ s), P₂.incl (G.seam₂ s)), gf₂.propagator q =
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr))
      (meanPullback A A.e A.e - Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ₂ q)
  (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
  {s₀ : G.S} {a₀ : EuclideanSpace ℝ (Fin (n + 1))} {y₀ : P.M}
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))}
  (ha₀ : a₀ ∈ (extChartAt (𝓡 (n + 1)) s₀).target) (hUa : seamInclusion a₀ ∈ U)
  {τ : OpenPartialHomeomorph (Coord (n + 2)) (Coord (n + 2))} (hψτ : ψ = τ.symm)
  (hτU : τ.target = U) (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) y₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U W)
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ x)) = heightForm (n + 1) x)
  (hψB : ∀ u ∈ U, (extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ u) =
    B ((extChartAt (𝓡 (n + 1)) s₀).symm (horizontal u), u 0))
  {Gr : Coord (n + 2) → Coord N}
  (hEq : EqOn Gr (es ∘ (extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U)
  (hGh : ∀ x, Gr x = Gr (seamInclusion (horizontal x)))

include hfr heW hUa hψτ hτU hψ hinj hψt hψW hℓ hEq hGh hr hrW ht0 in
/-- **A ball at the seam point** with the reflection, separated images and a constant sign. -/
theorem exists_cornerBall :
    ∃ ρ, 0 < ρ ∧ ball (seamInclusion a₀) ρ ⊆ U ∧
      (∀ u ∈ ball (seamInclusion a₀) ρ, mirror u ∈ ball (seamInclusion a₀) ρ ∧
        MDifferentiableAt (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) r
          ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ u)) ∧
        IsLinearReading r y₀ ψ y₀ ψ mirror (ball (seamInclusion a₀) ρ) u) ∧
      (∀ a ∈ ball (seamInclusion a₀) ρ, ∀ b ∈ ball (seamInclusion a₀) ρ, a ≠ b →
        rangeProj (imageDeriv Gr ν b) (seamImage Gr ν a - seamImage Gr ν b) ≠ 0) ∧
      ∀ u ∈ ball (seamInclusion a₀) ρ,
        straightSign A y₀ ψ u = straightSign A y₀ ψ (seamInclusion a₀) := by
  set I := 𝓡∂ (n + 2)
  set w := seamInclusion a₀
  have hU : IsOpen U := hτU ▸ τ.open_target
  have hF : IsSeamChart Gr ν (heightForm (n + 1)) U :=
    (isSeamChart_straightened hfr heW y₀ hU hψ hinj hψt hψW hℓ).congr_graph hEq
  -- the ball of the coordinates with reflection, separation and constant sign
  have hfix : r ((extChartAt I y₀).symm (ψ w)) = (extChartAt I y₀).symm (ψ w) :=
    (ht0 _ (hψW hUa)).2 ((hℓ w hUa).trans (seamInclusion_zero a₀))
  obtain ⟨ρr, hρr, hρrU, hrefl⟩ := exists_isLinearReading_reflection hfr heW hU hψ hinj hψt hψW hℓ
    hEq hGh hψτ hτU hr hrW hUa (seamInclusion_zero a₀) hfix
  obtain ⟨ρs, hρs, -, hsep⟩ := hF.exists_ball_rangeProj_ne_zero hUa
  obtain ⟨ρg, hρg, hsign⟩ := Metric.eventually_nhds_iff_ball.1
    (exists_straightSign_eq (A := A) hU hψ hinj hψt hUa)
  set ρB := min ρr (min ρs ρg)
  have hρB : 0 < ρB := lt_min hρr (lt_min hρs hρg)
  set Bl := ball w ρB
  have hBr : Bl ⊆ ball w ρr := ball_subset_ball (min_le_left _ _)
  have hBs : Bl ⊆ closedBall w ρs :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans ball_subset_closedBall
  have hBg : Bl ⊆ ball w ρg := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hBU : Bl ⊆ U := hBr.trans hρrU
  have hwm : mirror w = w := mirror_eq_self (seamInclusion_zero a₀)
  have hmB : ∀ u ∈ Bl, mirror u ∈ Bl := fun u hu => by
    rw [mem_ball, dist_eq_norm, ← hwm, ← map_sub, norm_mirror, ← dist_eq_norm]
    exact hu
  have hmir : ∀ u ∈ Bl, mirror u ∈ Bl ∧
      MDifferentiableAt I I r ((extChartAt I y₀).symm (ψ u)) ∧
      IsLinearReading r y₀ ψ y₀ ψ mirror Bl u := fun u hu =>
    have h := (hrefl u (hBr hu)).2
    ⟨hmB u hu, h.1, hu, isOpen_ball.uniqueDiffWithinAt hu, h.2.differentiableAt,
      h.2.differentiableAt_image, fun z hz => h.2.eq_on z (hBr hz)⟩
  have hsepB : ∀ a ∈ Bl, ∀ b ∈ Bl, a ≠ b →
      rangeProj (imageDeriv Gr ν b) (seamImage Gr ν a - seamImage Gr ν b) ≠ 0 :=
    fun a ha b hb => hsep a (hBs ha) b (hBs hb)
  exact ⟨ρB, hρB, hBU, hmir, hsepB, fun u hu => hsign u (hBg hu)⟩

/-- The integral off the cut-off at a mirrored first point, on vectors of the coordinates. -/
def crossRest (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (x₂ : P₂.M) (x₁ : P₁.M)
    (Φ₂ Φ₁ : Coord (n + 2) → Coord (n + 2)) (w : G.S → ℝ) (q : Coord (n + 2) × Coord (n + 2)) :
    (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  (crossRemainder G c₁ c₂ x₂ x₁ w (Φ₂ (mirror q.1), Φ₁ q.2)).compContinuousLinearMap
    (((fderiv ℝ Φ₂ (mirror q.1)).comp mirror).prodMap (fderiv ℝ Φ₁ q.2))

variable (c₁ c₂) in
/-- At the mirrored point it is the integral off the cut-off. -/
theorem crossRest_mirror (x₂ : P₂.M) (x₁ : P₁.M) (Φ₂ Φ₁ : Coord (n + 2) → Coord (n + 2))
    (w : G.S → ℝ) (x y : Coord (n + 2)) (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) :
    crossRest G c₁ c₂ x₂ x₁ Φ₂ Φ₁ w (mirror x, y) (fun i => (mirror (v i).1, (v i).2)) =
      crossRemainder G c₁ c₂ x₂ x₁ w (Φ₂ x, Φ₁ y)
        (fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2)) := by
  simp only [crossRest, ContinuousAlternatingMap.compContinuousLinearMap_apply, mirror_mirror,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.comp_apply, Prod.map, comp_def]

/-- **It is continuous on the quadrant**, the seam included, where the cut-off is one. -/
theorem continuousOn_crossRest {x₂ : P₂.M} {x₁ : P₁.M} {Φ₂ Φ₁ : Coord (n + 2) → Coord (n + 2)}
    {ρ₂ ρ₁ : ℝ} {y : P.M} {φ : Coord (n + 2) → Coord (n + 2)}
    {L₂ L₁ : Coord (n + 2) →L[ℝ] Coord (n + 2)}
    (h₂ : IsSideCoordinates (G.fold ∘ Sum.inr) (seamPointSnd G) s₀ y φ L₂ x₂ Φ₂ a₀ ρ₂)
    (h₁ : IsSideCoordinates (G.fold ∘ Sum.inl) (seamPointFst G) s₀ y φ L₁ x₁ Φ₁ a₀ ρ₁)
    {χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r₀ r₁ : ℝ} (hr₀2 : r₀ < ρ₂)
    (hr₀1 : r₀ < ρ₁) (hr : r₀ < r₁)
    (htarget : closedBall a₀ r₁ ⊆ (extChartAt (𝓡 (n + 1)) s₀).target)
    (hwt : Continuous (seamCutOff s₀ χ)) (hone : ∀ z ∈ closedBall a₀ r₁, χ z = 1) :
    ContinuousOn (crossRest G c₁ c₂ x₂ x₁ Φ₂ Φ₁ (seamCutOff s₀ χ))
      ((closedBall (seamInclusion a₀) r₀ ∩ {y | y 0 ≤ 0}) ×ˢ
        (closedBall (seamInclusion a₀) r₀ ∩ {y | 0 ≤ y 0})) := by
  set I := 𝓡∂ (n + 2)
  set w := seamInclusion a₀
  set e₀ := extChartAt (𝓡 (n + 1)) s₀
  set wt := seamCutOff s₀ χ
  have hwm : mirror w = w := mirror_eq_self (seamInclusion_zero a₀)
  have hmclosed : ∀ u ∈ closedBall w r₀, mirror u ∈ closedBall w r₀ := fun u hu => by
    rw [mem_closedBall, dist_eq_norm, ← hwm, ← map_sub, norm_mirror, ← dist_eq_norm]
    exact hu
  set K₂ := Φ₂ '' (closedBall w r₀ ∩ {z | 0 ≤ z 0})
  set K₁ := Φ₁ '' (closedBall w r₀ ∩ {z | 0 ≤ z 0})
  have hsub₂ : closedBall w r₀ ⊆ ball w ρ₂ := closedBall_subset_ball hr₀2
  have hsub₁ : closedBall w r₀ ⊆ ball w ρ₁ := closedBall_subset_ball hr₀1
  have hopen : ∀ a ∈ closedBall a₀ r₀, ∀ᶠ s in 𝓝 (e₀.symm a), wt s = 1 := fun a ha => by
    have hat : a ∈ e₀.target := htarget (closedBall_subset_closedBall hr.le ha)
    have hsrc := (isOpen_extChartAt_source (I := 𝓡 (n + 1)) s₀).mem_nhds (e₀.map_target hat)
    have hc : ContinuousAt e₀ (e₀.symm a) :=
      continuousAt_extChartAt' (e₀.map_target hat)
    filter_upwards [hsrc, hc.preimage_mem_nhds (isOpen_ball.mem_nhds (show e₀ (e₀.symm a) ∈
      ball a₀ r₁ by
        rw [e₀.right_inv hat]
        exact closedBall_subset_ball hr ha))]
      with s hs hs'
    rw [show wt s = χ (e₀ s) from if_pos hs]
    exact hone _ (ball_subset_closedBall hs')
  have hhor : ∀ u ∈ closedBall w r₀, u 0 = 0 → horizontal u ∈ closedBall a₀ r₀ :=
    fun u hu hu0 => by
      have hz := eq_height_add_horizontal u
      rw [hu0, zero_smul, zero_add] at hz
      rw [mem_closedBall, dist_eq_norm, ← norm_seamInclusion, map_sub, ← hz, ← dist_eq_norm]
      exact hu
  have hrem := continuousOn_crossRemainder G c₁ c₂ (x₂ := x₂) (x₁ := x₁) hwt
    (K₂ := K₂) (K₁ := K₁)
    (by rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ((h₂.isLinearReading u ⟨hsub₂ hu, hu0⟩).eq_on u ⟨hsub₂ hu, hu0⟩).1)
    (by rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
        exact ((h₁.isLinearReading u ⟨hsub₁ hu, hu0⟩).eq_on u ⟨hsub₁ hu, hu0⟩).1)
    (by
      rintro s hs _ ⟨u, ⟨hu, hu0⟩, rfl⟩ he
      rcases (show 0 ≤ u 0 from hu0).lt_or_eq with hlt | heq
      · exact symm_ne_incl (h₂.interior u (hsub₂ hu) hlt) (G.seam₂ s) he
      rw [h₂.seam u (hsub₂ hu) heq.symm] at he
      obtain rfl : e₀.symm (horizontal u) = s :=
        G.seam₂_spec.2.1.injective (_root_.BVBFV.injective_incl P₂ he)
      obtain ⟨s', hs', hs''⟩ := mem_closure_iff_nhds.1 hs _
        (hopen _ (hhor u hu heq.symm))
      exact hs'' hs')
    (by
      rintro s hs _ ⟨u, ⟨hu, hu0⟩, rfl⟩ he
      rcases (show 0 ≤ u 0 from hu0).lt_or_eq with hlt | heq
      · exact symm_ne_incl (h₁.interior u (hsub₁ hu) hlt) (G.seam₁ s) he
      rw [h₁.seam u (hsub₁ hu) heq.symm] at he
      obtain rfl : e₀.symm (horizontal u) = s :=
        G.seam₁_spec.2.1.injective (_root_.BVBFV.injective_incl P₁ he)
      obtain ⟨s', hs', hs''⟩ := mem_closure_iff_nhds.1 hs _
        (hopen _ (hhor u hu heq.symm))
      exact hs'' hs')
  set D := (closedBall w r₀ ∩ {y : Coord (n + 2) | y 0 ≤ 0}) ×ˢ
    (closedBall w r₀ ∩ {y : Coord (n + 2) | 0 ≤ y 0})
  have hm : MapsTo (fun q : Coord (n + 2) × Coord (n + 2) => mirror q.1) D
      (closedBall w r₀ ∩ {z | 0 ≤ z 0}) := fun q hq =>
    ⟨hmclosed _ hq.1.1, by simpa using hq.1.2⟩
  have hc₂ := h₂.contDiffOn.continuousOn
  have hd₂ := (h₂.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have hd₁ := (h₁.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have hmc : ContinuousOn (fun q : Coord (n + 2) × Coord (n + 2) => mirror q.1) D :=
    (mirror.continuous.comp continuous_fst).continuousOn
  have hA : ContinuousOn (fun q : Coord (n + 2) × Coord (n + 2) =>
      crossRemainder G c₁ c₂ x₂ x₁ wt (Φ₂ (mirror q.1), Φ₁ q.2)) D :=
    hrem.comp ((hc₂.comp hmc fun q hq => hsub₂ (hm hq).1).prodMk
      (h₁.contDiffOn.continuousOn.comp continuousOn_snd fun q hq => hsub₁ hq.2.1))
      fun q hq => ⟨mem_image_of_mem _ (hm hq), mem_image_of_mem _ hq.2⟩
  have hP : Continuous fun T : (Coord (n + 2) →L[ℝ] Coord (n + 2)) ×
      (Coord (n + 2) →L[ℝ] Coord (n + 2)) => T.1.prodMap T.2 :=
    (ContinuousLinearMap.prodMapL ℝ (Coord (n + 2)) (Coord (n + 2)) (Coord (n + 2))
      (Coord (n + 2))).continuous
  have hd : ContinuousOn (fun q : Coord (n + 2) × Coord (n + 2) =>
      ((fderiv ℝ Φ₂ (mirror q.1)).comp mirror, fderiv ℝ Φ₁ q.2)) D :=
    ((hd₂.comp hmc fun q hq => hsub₂ (hm hq).1).clm_comp continuousOn_const).prodMk
      (hd₁.comp continuousOn_snd fun q hq => hsub₁ hq.2.1)
  have hL := hP.comp_continuousOn hd
  exact Manifold.contDiff_alternating_compContinuousLinearMap.continuous.comp_continuousOn
    (hA.prodMk hL)

include hfr heW hs hAo hr hrW hsW ht0 hC hpos hneg hγ₁ hγ₂ hg₁ hg₂ hJ ha₀ hUa hψτ hτU hψ hinj
  hψt hψW hℓ hψB hEq hGh in
/-- **The rest between the sides at a corner.** -/
theorem exists_crossReading :
    ∃ (ε r₀ : ℝ) (χ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (k k' : SeamPair (n + 1) → SeamPair (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      (Φ Ψ : PolarVector (n + 1) → PolarVector (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      (ρ : Coord (n + 2) × Coord (n + 2) →
        (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      0 < r₀ ∧ r₀ ≤ ε / 16 ∧ closedBall (seamInclusion a₀) r₀ ⊆ U ∧
      (∀ z ∈ closedBall a₀ (ε / 8), χ z = 1) ∧ (∀ b ∈ closedBall a₀ ε, seamInclusion b ∈ U) ∧
      IsCornerModel χ k k' Φ Ψ (seamGermFlat A.g Gr ν ((-1) ^ n * 2⁻¹))
        (seamGermFlat A.g Gr ν (straightSign A y₀ ψ (seamInclusion a₀) * 2⁻¹))
        (seamGermMotion Gr ν U) (seamGermShear Gr ν U) ε a₀ ∧
      ContinuousOn ρ ((closedBall (seamInclusion a₀) r₀ ∩ {y | y 0 ≤ 0}) ×ˢ
        (closedBall (seamInclusion a₀) r₀ ∩ {y | 0 ≤ y 0})) ∧
      ∀ x ∈ closedBall (seamInclusion a₀) r₀, ∀ y ∈ closedBall (seamInclusion a₀) r₀,
        0 < x 0 → 0 < y 0 → ∀ v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2),
          chartReading y₀ ψ (eta - (2 : ℝ) • meanPullback A A.e A.e) (mirror x, y)
              (fun i => (mirror (v i).1, (v i).2)) =
            (∫ θ, χ θ * physicalProduct k k' x y θ v) +
              (cornerEdge A.g U Gr ν false
                  (fun _ => -straightSign A y₀ ψ (seamInclusion a₀)) (x, y) v +
                cornerEdge A.g U Gr ν true
                  (fun _ => -((-1) ^ n * straightSign A y₀ ψ (seamInclusion a₀))) (x, y) v) +
              ρ (mirror x, y) (fun i => (mirror (v i).1, (v i).2)) := by
  set I := 𝓡∂ (n + 2)
  set w := seamInclusion a₀
  set e₀ := extChartAt (𝓡 (n + 1)) s₀
  set z₀ := e₀.symm a₀
  set S₀ := straightSign A y₀ ψ w
  have hU : IsOpen U := hτU ▸ τ.open_target
  have hψt' : MapsTo ψ U (extChartAt I y₀).target := hψt.mono_right interior_subset
  have hψd : ∀ u ∈ U, DifferentiableAt ℝ ψ u := fun u hu =>
    (hψ.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have hF : IsSeamChart Gr ν (heightForm (n + 1)) U :=
    (isSeamChart_straightened hfr heW y₀ hU hψ hinj hψt hψW hℓ).congr_graph hEq
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  obtain ⟨ho, -⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 G.preserves_fold
  have hf₁ : ContMDiff I I ∞ (G.fold ∘ Sum.inl) := hπ.comp ContMDiff.inl
  have hf₂ : ContMDiff I I ∞ (G.fold ∘ Sum.inr) := hπ.comp ContMDiff.inr
  have hseam₁ : ∀ s, (G.fold ∘ Sum.inl) (seamPointFst G s) = G.seam s := fun s => congrFun hjp s
  have hseam₂ : ∀ s, (G.fold ∘ Sum.inr) (seamPointSnd G s) = G.seam s := fun s => congrFun hjm s
  obtain ⟨ρB, hρB, hBU, hmir, hsepB, hSB⟩ := exists_cornerBall G hfr heW hr hrW ht0 hUa hψτ hτU hψ
    hinj hψt hψW hℓ hEq hGh
  set Bl := ball w ρB
  have hmB : ∀ u ∈ Bl, mirror u ∈ Bl := fun u hu => (hmir u hu).1
  have hS₀ : S₀ * S₀ = 1 := straightSign_mul_self hinj hψt' hUa
  -- the coordinates of the sides
  obtain ⟨x₂, Φ₂, ρ₂, h₂⟩ := exists_sideCoordinates hC hf₂ hseam₂ (j := seamPointSnd G) ha₀
    (_root_.BVBFV.isBoundaryPoint_incl P₂ _)
    (eventually_mem_range_incl_comp (Q := P₂) G.seam₂_spec.2.2.2.1.2 z₀)
    (bijective_foldTangentSnd G _).1 (c := -1) (Or.inr rfl)
    (by rw [neg_one_mul]; exact neg_pos.2 (hneg z₀))
    hU hUa hψd
    hψt' hψB (L := mirror) (fun z => by simp) fun z => by ext i; simp
  obtain ⟨x₁, Φ₁, ρ₁, h₁⟩ := exists_sideCoordinates hC hf₁ hseam₁ (j := seamPointFst G) ha₀
    (_root_.BVBFV.isBoundaryPoint_incl P₁ _)
    (eventually_mem_range_incl_comp (Q := P₁) G.seam₁_spec.2.2.2.1.2 z₀)
    (bijective_foldTangentFst G _).1 (c := 1) (Or.inl rfl) (by rw [one_mul]; exact hpos z₀)
    hU hUa hψd
    hψt' hψB (L := ContinuousLinearMap.id ℝ _) (fun z => by simp) fun z => rfl
  have hB : Bl ∈ 𝓝 w := ball_mem_nhds w hρB
  obtain ⟨ε₂, hε₂, hε₂ρ, hΓ₂, hv₂, hK₂⟩ := exists_sideRest hfr heW hs hU hψ hinj hψt hψW hℓ hEq
    h₂ hf₂ hBU hmir (η := c₂.gaugeData.eta) (γ := γ₂) (σ := 1) hsepB hSB
    (fun a => mirror_eq_self (seamInclusion_zero a)) (contMDiff_seamPointSnd G) hB
    (fun a b hab => by simpa [mirror_mirror] using congrArg mirror hab) hγ₂
    (fun s s' h => pullback_seam_eq_zero G gf₂ h)
    ((hg₂ z₀).mono fun q hq => by rw [one_smul]; exact hq)
  have hgerm₁ := transposeForm_germ hfr hf₁ hr (z := seamPointFst G z₀)
    (hseam₁ z₀ ▸ hsW ⟨z₀, rfl⟩) (hg₁ z₀)
  obtain ⟨ε₁, hε₁, hε₁ρ, hΓ₁, hv₁, hK₁⟩ := exists_sideRest hfr heW hs hU hψ hinj hψt hψW hℓ hEq
    h₁ hf₁ hBU hmir (η := transposeForm c₁.gaugeData.eta) (γ := transposeForm γ₁)
    (σ := (-1) ^ (n + 1 + 1)) hsepB hSB (fun a => rfl) (contMDiff_seamPointFst G) hB
    injective_id (FieldTheoryResults.BVBFV.isSmoothForm_transposeForm hγ₁)
    (fun s s' h => pullback_transpose_seam_eq_zero G gf₁ h) hgerm₁
  -- the model
  set εm := min (min ε₂ ε₁) ρB
  obtain ⟨ε, χ, k, k', Φ, Ψ, hεp, hεle, hχ, hone, hεU, hM, hprod⟩ :=
    exists_crossModel A.contDiff_g A.support_g hF hGh (-((-1) ^ n * 2⁻¹) * S₀) (S₀ * 2⁻¹) (-S₀)
      (z₀ := a₀) hUa (Γ₂ := chartReading x₂ Φ₂ γ₂)
      (Γ₁ := chartReading x₁ Φ₁ (transposeForm γ₁)) (lt_min (lt_min hε₂ hε₁) hρB)
      (hΓ₂.mono (prod_mono (inter_subset_inter_left _ (closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_left _ _)))) (inter_subset_inter_left _
          (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))))))
      (hΓ₁.mono (prod_mono (inter_subset_inter_left _ (closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_right _ _)))) (inter_subset_inter_left _
          (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _))))))
      (fun a ha b hb => hv₂ a (closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_left _ _)) ha) b
        (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hb))
      fun a ha b hb => hv₁ a (closedBall_subset_closedBall
        ((min_le_left _ _).trans (min_le_right _ _)) ha) b
        (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hb)
  rw [show -S₀ * (-((-1) ^ n * 2⁻¹) * S₀) = (-1) ^ n * 2⁻¹ by
    linear_combination ((-1) ^ n * 2⁻¹) * hS₀] at hM
  -- the radius
  have hε12 : 2 * ε ≤ ε₂ ∧ 2 * ε ≤ ε₁ ∧ 2 * ε ≤ ρB :=
    ⟨hεle.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hεle.trans ((min_le_left _ _).trans (min_le_right _ _)), hεle.trans (min_le_right _ _)⟩
  set r₀ := min (ε / 16) (ρB / 2)
  have hr₀ : 0 < r₀ := lt_min (by linarith) (half_pos hρB)
  have hr₀2 : r₀ < ρ₂ := by
    linarith [min_le_left (ε / 16) (ρB / 2), hε12.1]
  have hr₀1 : r₀ < ρ₁ := by
    linarith [min_le_left (ε / 16) (ρB / 2), hε12.2.1]
  have hr₀B : closedBall w r₀ ⊆ Bl :=
    closedBall_subset_ball (by linarith [min_le_right (ε / 16) (ρB / 2)])
  set wt := seamCutOff s₀ χ
  have h4 : closedBall a₀ (ε / 4) ⊆ e₀.target := fun a ha => h₂.param_mem a
    (closedBall_subset_ball (by linarith [hε12.1]) ha)
  have hwt : Continuous wt :=
    continuous_seamCutOff hχ (isCompact_closedBall _ _) h4 hM.support
  refine ⟨ε, r₀, χ, k, k', Φ, Ψ, crossRest G c₁ c₂ x₂ x₁ Φ₂ Φ₁ wt, hr₀, min_le_left _ _,
    hr₀B.trans hBU, hone, hεU, hM,
    continuousOn_crossRest G h₂ h₁ hr₀2 hr₀1 (show r₀ < ε / 8 by
      linarith [min_le_left (ε / 16) (ρB / 2)]) (fun a ha => h4 (closedBall_subset_closedBall
        (by linarith) ha)) hwt hone,
    fun x hx y hy hx0 hy0 v => ?_⟩
  -- the reading
  have hxB := hr₀B hx
  have hyB := hr₀B hy
  have hmx := hmB x hxB
  have hne : mirror x ≠ y := fun h => by
    have := congrArg (fun z : Coord (n + 2) => z 0) h
    simp only [mirror_zero] at this
    linarith
  have hM2 := neg_two_smul_meanPullback_eq hfr heW hs hU hψ hinj hψt hψW hℓ hEq (hBU hmx) (hBU hyB)
    (hsepB _ hmx _ hyB hne) (hsepB _ hyB _ hmx hne.symm) (hSB _ hmx) (hSB _ hyB) v
  have heta := chartReading_eta_cross G h₂ h₁ hJ (closedBall_subset_ball hr₀2 hx) hx0
    (closedBall_subset_ball hr₀1 hy) hy0 v
  simp only [ContinuousLinearMap.id_apply] at heta
  have hcross := crossReading_apply_eq G c₁ c₂ h₂ h₁ hχ (r := ε / 4)
    (by linarith [hε12.1]) (by linarith [hε12.2.1]) hM.support
    (closedBall_subset_ball hr₀2 hx) hx0 (closedBall_subset_ball hr₀1 hy) hy0 v
  have hlhs : chartReading y₀ ψ (eta - (2 : ℝ) • meanPullback A A.e A.e) (mirror x, y)
      (fun i => (mirror (v i).1, (v i).2)) =
      chartReading y₀ ψ eta (mirror x, y) (fun i => (mirror (v i).1, (v i).2)) +
        -2 * chartReading y₀ ψ (meanPullback A A.e A.e) (mirror x, y)
          (fun i => (mirror (v i).1, (v i).2)) := by
    rw [neg_mul, ← sub_eq_add_neg]
    rfl
  have hρv := crossRest_mirror G c₁ c₂ x₂ x₁ Φ₂ Φ₁ wt x y v
  rw [hlhs, heta, hcross, hM2, hρv, add_right_comm]
  refine congrArg (fun z : ℝ => z + _ + _) (integral_congr_ae (Eventually.of_forall fun θ => ?_))
  by_cases hθ : θ ∈ closedBall a₀ (ε / 4)
  swap
  · simp [hM.support θ hθ]
  have hends : ∀ z ∈ closedBall w r₀,
      (seamEnds (θ, seamDifference z θ)) = (seamInclusion θ, z) := fun z _ => by
    simp [seamEnds, seamDifference]
  have hθw : seamInclusion θ ∈ closedBall w (min ε₂ ε₁) := by
    rw [mem_closedBall, dist_eq_norm, ← map_sub, norm_seamInclusion, ← dist_eq_norm]
    refine le_min ?_ ?_ <;> linarith [mem_closedBall.1 hθ, hε12.1, hε12.2.1]
  have hsmall : ∀ z ∈ closedBall w r₀, z ∈ closedBall w (min ε₂ ε₁) := fun z hz =>
    closedBall_subset_closedBall (le_min
      (by linarith [min_le_left (ε / 16) (ρB / 2), hε12.1])
      (by linarith [min_le_left (ε / 16) (ρB / 2), hε12.2.1])) hz
  have hsigns : seamParameterSign G.seamOrientation s₀ id θ = -S₀ := by
    have hθB : seamInclusion θ ∈ U := hεU θ (closedBall_subset_closedBall (by linarith) hθ)
    refine (seamParameterSign_eq_neg_straightSign A hC hAo hf₁ ho G.seam₁_spec.1
      G.seam₁_spec.2.2.1 (fun s => hseam₁ s) (h4 hθ) (hpos _) ?_ hU hθB hψd (hinj _ hθB) hψt'
      hψB).trans (congrArg Neg.neg (hSB _ ?_))
    · filter_upwards [eventually_mem_range_incl_comp (Q := P₁) G.seam₁_spec.2.2.2.1.2
        (e₀.symm θ)] with q hq hqb
      obtain ⟨s, rfl⟩ := hq hqb
      show t ((G.fold ∘ Sum.inl) (seamPointFst G s)) = 0
      rw [hseam₁]
      exact (ht0 _ (hsW ⟨s, rfl⟩)).1.2 ⟨s, rfl⟩
    · rw [mem_ball, dist_eq_norm, ← map_sub, norm_seamInclusion, ← dist_eq_norm]
      linarith [mem_closedBall.1 hθ, hε12.2.2]
  beta_reduce
  rw [hsigns]
  have hgK : ∀ q, germKernel A.g U (straightSign A y₀ ψ (seamInclusion a₀)) Gr ν q =
      S₀ • germKernel A.g U 1 Gr ν q := fun q => by rw [← germKernel_mul, mul_one]
  refine congrArg (χ θ * ·) (hprod _ _ x y θ ?_ ?_ v)
  · rw [hK₂ _ (by rw [hends x hx]; exact closedBall_subset_closedBall (min_le_left _ _) hθw)
      (by rw [hends x hx]; exact closedBall_subset_closedBall (min_le_left _ _) (hsmall x hx))
      (by simp [seamDifference, hx0.le]) fun h => by
        have := congrArg (fun z : Coord (n + 2) => z 0) h
        simp [seamDifference] at this
        linarith,
      show ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).prodMap mirror) =
        (reflectPair : SeamPair (n + 1) →L[ℝ] SeamPair (n + 1)) from rfl,
      germKernel_reflectPair, hgK, smul_neg, smul_smul, ← neg_smul]
    exact congrArg (fun z : ℝ => z • _ - _) (by ring)
  · rw [hK₁ _ (by rw [hends y hy]; exact closedBall_subset_closedBall (min_le_right _ _) hθw)
      (by rw [hends y hy]; exact closedBall_subset_closedBall (min_le_right _ _) (hsmall y hy))
      (by simp [seamDifference, hy0.le]) fun h => by
        have := congrArg (fun z : Coord (n + 2) => z 0) h
        simp [seamDifference] at this
        linarith,
      hgK]
    have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [show (-1 : ℝ) ^ (n + 1 + 1) * ((-1) ^ n * 2⁻¹) = 2⁻¹ by
      rw [pow_succ, pow_succ]; linear_combination (2⁻¹ : ℝ) * hsq]
    refine ContinuousAlternatingMap.ext fun u => ?_
    simp
    ring

end QuantisationTheory.BVBFV.CrossPropagator

end
