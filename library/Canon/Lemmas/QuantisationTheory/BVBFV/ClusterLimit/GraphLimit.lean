/-
The cluster limit of the weight of a graph.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamilies

/-!
# The cluster limit of a graph

Let propagators and representatives depending on a width be eventually those of the gauge data
near every point or pair off the seam, and let the factors of a graph have seam families in
coordinates at a seam near every configuration, with few loops.  Then the integrand of the graph
is absolutely integrable and the weights at small widths tend to its weight.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.GaugeWidth.IsLimit`: eventual equality off the seam.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_configurationIntegral_graphIntegrand`
* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_coeff_graphWeight`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k N : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {seam W : Set P.M} {t : P.M → ℝ}

/-- The forms of the gauge data, whatever the width. -/
def GaugeWidth.const (G : GaugeData (n + 1) P.M P.N) : GaugeWidth G :=
  ⟨fun _ => G.eta, fun _ => G.chi, fun _ => G.chiDual⟩

/-- **The forms tend to those of the gauge data off the seam**: near every point and pair there
they are eventually equal to them. -/
structure GaugeWidth.IsLimit (D : GaugeWidth G) (seam : Set P.M) : Prop where
  /-- The propagators. -/
  eta : ∀ p : P.M × P.M, p.1 ∉ seam → p.2 ∉ seam →
    ∃ O ∈ 𝓝 p, ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O, D.eta h q = G.eta q
  /-- The representatives for the `A`-fields. -/
  chi : ∀ r x, x ∉ seam → ∃ O ∈ 𝓝 x, ∀ᶠ h in 𝓝[>] 0, ∀ y ∈ O, D.chi h r y = G.chi r y
  /-- The representatives for the `B`-fields. -/
  chiDual : ∀ r x, x ∉ seam →
    ∃ O ∈ 𝓝 x, ∀ᶠ h in 𝓝[>] 0, ∀ y ∈ O, D.chiDual h r y = G.chiDual r y

/-- The form of a variable is eventually that of the gauge data off the seam. -/
theorem GaugeWidth.IsLimit.leafForm {D : GaugeWidth G} (hD : D.IsLimit seam)
    (p : (G.variables ι).Point) {x : P.M} (hx : x ∉ seam) :
    ∃ O ∈ 𝓝 x, ∀ᶠ h in 𝓝[>] 0, ∀ y ∈ O,
      ClusterLimit.leafForm D h p y = ClusterLimit.leafForm (GaugeWidth.const G) 0 p y := by
  rcases p with ⟨(⟨_ | _, j, r⟩ | c), z⟩
  · obtain ⟨O, hO, h⟩ := hD.chiDual r x hx
    exact ⟨O, hO, h.mono fun h hh y hy => by
      simp only [ClusterLimit.leafForm, GaugeWidth.const, hh y hy]
      rfl⟩
  · obtain ⟨O, hO, h⟩ := hD.chi r x hx
    exact ⟨O, hO, h.mono fun h hh y hy => by
      simp only [ClusterLimit.leafForm, GaugeWidth.const, hh y hy]
      rfl⟩
  · exact ⟨univ, univ_mem, Eventually.of_forall fun h y _ => rfl⟩

/-- **Off the seam the integrand is eventually that of the gauge data.** -/
theorem exists_eventually_seamIntegrand_eq (hW : IsSeamHeight P seam W t)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → P.M)
    (y : Fin (boundaryCount G l) → P.N) (hx : ∀ v, x v ∉ seam) :
    ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ O,
      seamIntegrand G (graphSeamFactors D Γ) h p.1 p.2 =
        seamIntegrand G (graphSeamFactors (GaugeWidth.const G) Γ) 0 p.1 p.2 := by
  classical
  let Φ : Fin k ⊕ Fin (boundaryCount G l) →
      (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) → P.M :=
    fun i q => configurationPoint G.incl q.1 q.2 i
  have hΦ : ∀ i, Continuous (Φ i) := by
    rintro (v | b)
    · exact (continuous_apply v).comp continuous_fst
    · exact (hincl.symm ▸ P.smooth_incl.continuous : Continuous G.incl).comp
        ((continuous_apply b).comp continuous_snd)
  have hnot : ∀ i, Φ i (x, y) ∉ seam := by
    rintro (v | b) hm
    · exact hx v hm
    · have h1 : G.incl (y b) ∈ range P.incl := ⟨y b, by rw [hincl]⟩
      rw [P.isBoundary.2.2.1] at h1
      exact (((𝓡∂ (n + 2)).isBoundaryPoint_iff_not_isInteriorPoint _).1 h1)
        (hW.isInteriorPoint _ (hW.subset hm))
  have hslot : ∀ s : GraphSlot V G τ l, ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ q ∈ O,
      (⟨((slotSeamFactor D Γ s).atWidth h).degree,
        ((slotSeamFactor D Γ s).atWidth h).value G q.1 q.2⟩ :
          HomForm (ConfigurationVector (n + 1) k (boundaryCount G l))) =
      ⟨((slotSeamFactor (GaugeWidth.const G) Γ s).atWidth 0).degree,
        ((slotSeamFactor (GaugeWidth.const G) Γ s).atWidth 0).value G q.1 q.2⟩ := by
    rintro ((v | b) | g)
    · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩
    · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩
    rcases e : Γ g with g' | a
    · obtain ⟨O, hO, heq⟩ := hD.eta (Φ g.vertex (x, y), Φ g'.vertex (x, y)) (hnot _) (hnot _)
      refine ⟨_, ((hΦ g.vertex).prodMk (hΦ g'.vertex)).continuousAt.preimage_mem_nhds hO,
        heq.mono fun h hh q hq => ?_⟩
      have hs : ∀ D' : GaugeWidth G, slotSeamFactor D' Γ (Sum.inr g) =
          SeamFactor.pair g.vertex g'.vertex (n + 1) D'.eta := fun D' => by
        simp only [slotSeamFactor, e]
      rw [hs, hs]
      refine congrArg (Sigma.mk (n + 1)) ?_
      have hq' : D.eta h (Φ g.vertex q, Φ g'.vertex q) = G.eta (Φ g.vertex q, Φ g'.vertex q) :=
        hh _ hq
      simp only [PointFactor.value, SeamFactor.atWidth, GaugeWidth.const, Φ] at hq' ⊢
      rw [hq']
    · obtain ⟨O, hO, heq⟩ := hD.leafForm (l.get a) (hnot g.vertex)
      refine ⟨_, (hΦ g.vertex).continuousAt.preimage_mem_nhds hO, heq.mono fun h hh q hq => ?_⟩
      have hs : ∀ D' : GaugeWidth G, slotSeamFactor D' Γ (Sum.inr g) =
          SeamFactor.point g.vertex _ (fun h => ClusterLimit.leafForm D' h (l.get a)) :=
        fun D' => by simp only [slotSeamFactor, e]
      rw [hs, hs]
      refine congrArg (Sigma.mk _) ?_
      have hq' := hh (Φ g.vertex q) hq
      simp only [PointFactor.value, SeamFactor.atWidth, Φ] at hq' ⊢
      rw [hq']
  choose O hO heq using hslot
  refine ⟨⋂ s ∈ (graphSlots V G τ l Γ).toFinset, O s,
    (biInter_finset_mem _).2 fun s _ => hO s, ?_⟩
  filter_upwards [(eventually_all_finset (graphSlots V G τ l Γ).toFinset).2 fun s _ => heq s]
    with h hh q hq
  funext w
  simp only [seamIntegrand, graphSeamFactors, List.map_map]
  exact congrArg (fun L => wedgeValue L w) (List.map_congr_left fun s hs =>
    hh s (List.mem_toFinset.2 hs) q (mem_iInter₂.1 hq s (List.mem_toFinset.2 hs)))

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {ν : Coord N}

/-- **The cluster limit of a graph.** -/
theorem tendsto_configurationIntegral_graphIntegrand (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hint : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V (D.data h) τ l Γ))
    (hloops : ∀ (v₀ : Fin k) (β : Finset (Fin k)), β.Nonempty →
      HasLowLoops (List.finRange (graphSeamFactors D Γ).length)
        (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) n β)
    (hfam : ∀ c e u₀, (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
      (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
      ∃ s : Set (ConfigurationVector (n + 1) k (boundaryCount G l)), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
      ∀ v₀, ∀ j ∈ graphSeamFactors D Γ, K.HasSeamFamily es ν j (seamEnds v₀ j)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ l Γ) ∧
      Tendsto (fun h => configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V (D.data h) τ l Γ)) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V G τ l Γ))) := by
  set ς : ℂ := ((graphSign Γ : ℤ) : ℂ)
  have hς : ς ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero _)
  have heq : ∀ h, graphIntegrand V (D.data h) τ l Γ =
      fun x y w => ς * (seamIntegrand G (graphSeamFactors D Γ) h x y w : ℂ) := fun h =>
    funext fun x => funext fun y => funext fun w => graphIntegrand_eq_seamIntegrand D hΓ h x y w
  have heq₀ : graphIntegrand V G τ l Γ = fun x y w =>
      ς * (seamIntegrand G (graphSeamFactors (GaugeWidth.const G) Γ) 0 x y w : ℂ) :=
    funext fun x => funext fun y => funext fun w =>
      graphIntegrand_eq_seamIntegrand (GaugeWidth.const G) hΓ 0 x y w
  have hoff := exists_eventually_seamIntegrand_eq hW hincl hD Γ
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨v₀⟩⟩
  · choose O hO hev using fun p : (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) =>
      hoff p.1 p.2 fun v => isEmptyElim v
    obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover O fun p _ => hO p
    have hglobal : ∀ᶠ h in 𝓝[>] 0, graphIntegrand V (D.data h) τ l Γ =
        graphIntegrand V G τ l Γ := by
      filter_upwards [(eventually_all_finset T).2 fun p _ => hev p] with h hh
      rw [heq, heq₀]
      funext x y w
      obtain ⟨p, hp, hxy⟩ := mem_iUnion₂.1 (hT (mem_univ (x, y)))
      rw [hh p hp (x, y) hxy]
    obtain ⟨h, hh, hh'⟩ := (hint.and hglobal).exists
    exact ⟨hh' ▸ hh, Tendsto.congr'
      (hglobal.mono fun h hh => (congrArg _ hh).symm) tendsto_const_nhds⟩
  · have hint' : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
        fun x y w => (seamIntegrand G (graphSeamFactors D Γ) h x y w : ℂ) := by
      filter_upwards [hint] with h hh
      rw [heq] at hh
      have h1 : IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
          ς⁻¹ * (ς * (seamIntegrand G (graphSeamFactors D Γ) h x y w : ℂ)) := hh.mul_left ς⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hς] using h1
    have hform : ∀ (m : ℕ)
        (L : List (HomForm (ConfigurationVector (n + 1) k (boundaryCount G l)))),
        ∃ Ω : ConfigurationVector (n + 1) k (boundaryCount G l) [⋀^Fin m]→L[ℝ] ℝ,
          ∀ w : Fin m → ConfigurationVector (n + 1) k (boundaryCount G l),
            wedgeValue L w = Ω w := by
      intro m L
      unfold wedgeValue
      split_ifs with h
      · subst h
        exact ⟨_, fun w => rfl⟩
      · exact ⟨0, fun w => rfl⟩
    choose Ω hΩ using hform
    rw [heq₀]
    simp only [heq]
    exact tendsto_configurationIntegral_of_seamFamilies hW hfr heW G hincl _
      (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) ς (hloops v₀) hint' hoff
      (by
        intros
        exact ⟨(Complex.ofRealCLM.compContinuousAlternatingMap (Ω _ _)).toAlternatingMap,
          fun w => congrArg Complex.ofReal (hΩ _ _ w)⟩)
      fun c e u₀ hb he => by
        obtain ⟨s, hs, hu₀, hsA, K, hK⟩ := hfam c e u₀ hb he
        exact ⟨s, hs, hu₀, hsA, K, fun i => hK v₀ _ (List.getElem_mem _)⟩

/-- **The cluster limit of the weight of a graph**, coefficientwise in `ħ`. -/
theorem tendsto_coeff_graphWeight (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hint : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V (D.data h) τ l Γ))
    (hloops : ∀ (v₀ : Fin k) (β : Finset (Fin k)), β.Nonempty →
      HasLowLoops (List.finRange (graphSeamFactors D Γ).length)
        (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) n β)
    (hfam : ∀ c e u₀, (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
      (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
      ∃ s : Set (ConfigurationVector (n + 1) k (boundaryCount G l)), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
      ∀ v₀, ∀ j ∈ graphSeamFactors D Γ, K.HasSeamFamily es ν j (seamEnds v₀ j))
    (e : ℤ) :
    Tendsto (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff e)
      (𝓝[>] 0)
      (𝓝 ((graphWeight V G P.orientation P.boundaryOrientation τ l Γ).coeff e)) := by
  have hI := (tendsto_configurationIntegral_graphIntegrand hW hfr heW hincl hD hΓ hint hloops
    hfam).2
  have hcoeff : ∀ (z : ℂ) (d : ℤ), (hbarMonomial z d).coeff e = if d = e then z else 0 :=
    fun z d => by
    rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  simp only [graphWeight, hcoeff]
  show Tendsto (fun h =>
    if ((edgeCount V G τ l Γ : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ)) = e then
      Complex.I ^ k * (∏ b, blockConstant (n + 1) (blockAt G l b).1 (blockAt G l b).2.length) *
          ((-1) ^ (n + 1 + 1) * Complex.I) ^ edgeCount V G τ l Γ *
        configurationIntegral P.orientation P.boundaryOrientation
          (graphIntegrand V (D.data h) τ l Γ)
    else 0) _ _
  by_cases he : ((edgeCount V G τ l Γ : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ)) = e
  · simp only [he, if_pos]
    exact hI.const_mul _
  · simp only [he, if_neg, not_false_eq_true]
    exact tendsto_const_nhds

end QuantisationTheory.BVBFV.ClusterLimit

end
