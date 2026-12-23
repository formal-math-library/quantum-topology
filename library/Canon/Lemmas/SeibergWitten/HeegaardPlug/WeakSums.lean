/-
Weak convergence of the zeros of a sequence of solutions.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.WeakZeros
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.InverseBox
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CrossForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscIntegral

/-!
# Weak convergence of the zeros

The zeros of a sequence of solutions tend to a holomorphic curve in coordinates whose first
coordinate contains the time. Then the parts of their two-forms across the fields tend weakly to the
sums over the points of the curve with a given first coordinate.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.TendstoSums P Φ N Ω G`: the convergence for the function
  `G`.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.tendstoSums`
-/

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}
  {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞} {Ω : Set (ℂ × S)}

/-- A sum whose terms are carried by an injective map. -/
private theorem finsum_eq_of_injOn {α β : Type*} {s : Set α} {e : α → β} (he : InjOn e s) {f : α → ℝ}
    {g : β → ℝ} (h : ∀ x ∈ s, f x = g (e x)) (hf : support f ⊆ s) (hg : support g ⊆ e '' s) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ univ s (by simpa using hf),
    finsum_mem_congr rfl h, ← finsum_mem_image he, ← finsum_mem_univ g]
  exact finsum_mem_inter_support_eq _ _ univ (by simpa using hg)

variable [MeasurableSpace M] [BorelSpace M]

/-- The integrals of `G` against the parts of the two-forms across the fields tend to the sums over
the points of the curve `N` in the coordinates `Φ` on the set `Ω`. -/
structure TendstoSums (P : PathSequence o) (Φ : ℂ × S → ℝ × M) (N : ℂ → S → ℕ∞) (Ω : Set (ℂ × S))
    (G : ℝ × M → ℝ) : Prop where
  finite_support (ζ : ℂ) :
    (support fun p => ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ)).Finite
  integrable : Integrable fun ζ => ∑ᶠ p, ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ)
  eventually_integrable : ∀ᶠ n in atTop, Integrable
    (fun x => G x * (P.field n).crossForm (P.form n) x)
    ((volume : Measure ℝ).prod (frameVolume (P.field n).frame))
  tendsto_integral : Tendsto (fun n => ∫ x, G x * (P.field n).crossForm (P.form n) x
    ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame)) atTop
      (𝓝 (∫ ζ, ∑ᶠ p, ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ)))

theorem TendstoSums.zero : P.TendstoSums Φ N Ω 0 := by
  constructor <;> simp

theorem TendstoSums.add {G G' : ℝ × M → ℝ} (h : P.TendstoSums Φ N Ω G)
    (h' : P.TendstoSums Φ N Ω G') : P.TendstoSums Φ N Ω (G + G') := by
  have h1 (ζ : ℂ) (p : S) : ((N ζ p).toNat * Ω.indicator ((G + G') ∘ Φ) (ζ, p) : ℝ) =
      (N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) + (N ζ p).toNat * Ω.indicator (G' ∘ Φ) (ζ, p) := by
    rw [Pi.add_comp, indicator_add', Pi.add_apply, mul_add]
  have h2 : (fun ζ => ∑ᶠ p, ((N ζ p).toNat * Ω.indicator ((G + G') ∘ Φ) (ζ, p) : ℝ)) = fun ζ =>
      ∑ᶠ p, ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ) +
        ∑ᶠ p, ((N ζ p).toNat * Ω.indicator (G' ∘ Φ) (ζ, p) : ℝ) := funext fun ζ => by
    rw [← finsum_add_distrib (h.finite_support ζ) (h'.finite_support ζ)]
    exact finsum_congr (h1 ζ)
  refine ⟨fun ζ => ?_, ?_, ?_, ?_⟩
  · simp only [h1]
    exact ((h.finite_support ζ).union (h'.finite_support ζ)).subset (support_add _ _)
  · rw [h2]
    exact h.integrable.add h'.integrable
  · filter_upwards [h.eventually_integrable, h'.eventually_integrable] with n h3 h4
    simp only [Pi.add_apply, add_mul]
    exact h3.add h4
  · rw [h2, integral_add h.integrable h'.integrable]
    refine (h.tendsto_integral.add h'.tendsto_integral).congr' ?_
    filter_upwards [h.eventually_integrable, h'.eventually_integrable] with n h3 h4
    simp only [Pi.add_apply, add_mul]
    exact (integral_add h3 h4).symm

variable [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {D : ℝ} {q : ℂ × S}

/-- The convergence for functions with small supports. -/
theorem exists_mem_nhds_forall_tendstoSums (hΩ : IsOpen Ω) (hinj : InjOn Φ Ω)
    (ht : ∀ x ∈ Ω, (Φ x).1 = x.1.im) (hN : ∀ x ∈ Ω, N x.1 x.2 ≠ ⊤) (hq : q ∈ Ω)
    (hB : P.IsBoxAt Φ q) (hst : P.IsSteadyAt D (Φ q).2) (hb : P.IsBoundedAt (Φ q).2)
    (hL : P.TendstoAt Φ N q) : ∃ U ∈ 𝓝 (Φ q), ∀ G : ℝ × M → ℝ, Continuous G → HasCompactSupport G →
      tsupport G ⊆ U → P.TendstoSums Φ N Ω G := by
  have hsc : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set κ := chartAt ℂ q.2
  have hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas q.2
  have hqκ : q.2 ∈ κ.source := mem_chart_source ℂ q.2
  obtain ⟨V₁, hV₁, hq1, -, hbox⟩ := hB.exists_isBox hκ hqκ
  obtain ⟨V₂, f, hV₂, hq2, hV₂κ, hf, hfN⟩ := hL.exists_tendstoZeros hκ hqκ
  obtain ⟨ρ, hρ, C, hC⟩ := exists_isThickCurve_ball hB hst hb hκ hqκ
  set W := ball (q.1, κ q.2) ρ
  set Φκ : ℂ × ℂ → ℝ × M := fun x => Φ (x.1, κ.symm x.2)
  have hV₃ : IsOpen {x : ℂ × ℂ | x.2 ∈ κ.target ∧ (x.1, κ.symm x.2) ∈ Ω} :=
    (continuousOn_fst.prodMk (κ.continuousOn_symm.comp continuousOn_snd
      fun x hx => hx)).isOpen_inter_preimage (κ.open_target.preimage continuous_snd) hΩ
  set V := V₁ ∩ (V₂ ∩ (W ∩ {x : ℂ × ℂ | x.2 ∈ κ.target ∧ (x.1, κ.symm x.2) ∈ Ω}))
  have hV : IsOpen V := hV₁.inter (hV₂.inter (isOpen_ball.inter hV₃))
  have hqV : (q.1, κ q.2) ∈ V :=
    ⟨hq1, hq2, mem_ball_self hρ, κ.map_source hqκ, by rwa [κ.left_inv hqκ]⟩
  have hVΩ (x) (hx : x ∈ V) : (x.1, κ.symm x.2) ∈ Ω := hx.2.2.2.2
  obtain ⟨n₀, hn₀⟩ := hbox.exists
  have hb₀ := hn₀.mono (V := V) inter_subset_left
  set e := (hb₀.chart hV).symm
  refine ⟨Φκ '' V, e.open_target.mem_nhds ⟨_, hqV, ?_⟩, fun G hG hc hs => ?_⟩
  · change Φ (q.1, κ.symm (κ q.2)) = Φ q
    rw [κ.left_inv hqκ]
  set g := V.indicator (G ∘ Φκ)
  obtain ⟨hgc, hgV⟩ : HasCompactSupport g ∧ tsupport g ⊆ V :=
    (e.tsupport_indicator_subset hc hs).imp_right fun h =>
      h.trans (image_subset_iff.2 fun y hy => e.map_target (hs hy))
  have hΦκ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φκ V := hb₀.contMDiffOn
  have hgΦ (x) (hx : x ∈ V) : g x = G (Φκ x) := indicator_of_mem hx _
  have hgcont : Continuous g := ContinuousOn.continuous_of_tsupport_subset
    ((hG.comp_continuousOn hΦκ.continuousOn).congr hgΦ) hV hgV
  have hg0 (x) (hx : x ∉ V) : g x = 0 := indicator_of_notMem hx _
  have hfreq (p : ℂ × ℂ) (hp : p ∈ tsupport g) : ∃ᶠ w in 𝓝 p.2, f (p.1, w) ≠ 0 := by
    refine fun h => hN _ (hVΩ p (hgV hp)) ((hfN p (hgV hp).2.1).trans (analyticOrderAt_eq_top.2 ?_))
    exact h.mono fun w hw => not_not.1 hw
  have hVW : V ⊆ W := fun x hx => hx.2.2.1
  obtain ⟨hRc, hlim⟩ := (hf.mono (V := V) fun x hx => hx.2.1).tendsto_integral_of_isThickCurve hV
    hVW isOpen_ball isBounded_ball (hC.mono fun n hn => ⟨hn.1, hn.2.1⟩) hgcont hgc hgV hfreq
  have hVs (ζ : ℂ) (w : ℂ) (hw : (ζ, w) ∈ V) :
      ((analyticOrderAt (fun w => f (ζ, w)) w).toNat * g (ζ, w) : ℝ) =
        (N ζ (κ.symm w)).toNat * Ω.indicator (G ∘ Φ) (ζ, κ.symm w) := by
    rw [indicator_of_mem (hVΩ _ hw), hgΦ _ hw, hfN _ hw.2.1, comp_apply]
  have hsupp (ζ : ℂ) : (support fun p => ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ)) ⊆
      κ.symm '' {w | (ζ, w) ∈ V} := fun p hp => by
    have h1 := right_ne_zero_of_mul hp
    have h2 := mem_of_indicator_ne_zero h1
    rw [indicator_of_mem h2] at h1
    obtain ⟨y, hy, h3⟩ := hs (subset_tsupport G h1)
    have h4 := hinj (hVΩ y hy) h2 h3
    have h5 : y.1 = ζ := congrArg Prod.fst h4
    exact ⟨y.2, h5 ▸ hy, congrArg Prod.snd h4⟩
  have hR : (fun ζ => ∑ᶠ p, ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ)) =
      fun x => ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w) :=
    funext fun ζ => (finsum_eq_of_injOn (s := {w | (ζ, w) ∈ V})
      (g := fun p => ((N ζ p).toNat * Ω.indicator (G ∘ Φ) (ζ, p) : ℝ))
      (κ.symm.injOn.mono fun w hw => (hV₂κ hw.2.1).2) (hVs ζ) (fun w hw => by_contra fun h =>
        right_ne_zero_of_mul hw (hg0 _ h)) (hsupp ζ)).symm
  have key : ∀ᶠ n in atTop, Integrable (fun x => G x * (P.field n).crossForm (P.form n) x)
      ((volume : Measure ℝ).prod (frameVolume (P.field n).frame)) ∧
      ∫ x, G x * (P.field n).crossForm (P.form n) x
        ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame) =
      ∫ p, g p * boxForm Φκ (P.form n) p ![(0, 1), (0, I)] := by
    filter_upwards [hbox, hC] with n hbn hCn
    set E := P.field n
    set τ := P.form n
    have hdet (p) (hp : p ∈ V) : |(boxMatrix E.isFrame Φκ p).det| * E.crossForm τ (Φκ p) =
        boxForm Φκ τ p ![(0, 1), (0, I)] := by
      refine E.abs_det_boxMatrix_mul_crossForm τ (hbn.boxDeriv_apply p hp.1) fun u => ?_
      have h1 : (fun x => (Φκ x).1) =ᶠ[𝓝 p] fun x : ℂ × ℂ => x.1.im :=
        eventually_of_mem (hV.mem_nhds hp) fun x hx => ht _ (hVΩ x hx)
      have h2 : HasFDerivAt (fun x : ℂ × ℂ => x.1.im)
          (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
        (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
      change fderiv ℝ (fun x => (Φκ x).1) p u = _
      rw [h1.fderiv_eq, h2.fderiv]
      rfl
    have hne (p) (hp : p ∈ V) : |(boxMatrix E.isFrame Φκ p).det| ≠ 0 :=
      abs_ne_zero.2 (isUnit_det_boxMatrix E.isFrame (hbn.injective_boxDeriv p hp.1)).ne_zero
    have hform : ContinuousOn (fun p => boxForm Φκ τ p ![(0, 1), (0, I)]) V :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
        (hCn.1.contDiffOn.continuousOn.mono hVW)
    have hcont : ContinuousOn (fun x => G x * E.crossForm τ x) (Φκ '' V) := by
      refine hG.continuousOn.mul (((hform.div
        ((continuousOn_det_boxMatrix E.isFrame hV hΦκ).abs) hne).comp e.continuousOn_symm
          fun x hx => e.map_target hx).congr fun x hx => ?_)
      obtain ⟨p, hp, rfl⟩ := hx
      have h1 : e.symm (Φκ p) = p := e.left_inv hp
      rw [Function.comp_apply, h1, Pi.div_apply, ← hdet p hp, mul_div_cancel_left₀ _ (hne p hp)]
    have hmeas : AEStronglyMeasurable (fun x => G x * E.crossForm τ x)
        (((volume : Measure ℝ).prod (frameVolume E.frame)).restrict (Φκ '' V)) :=
      hcont.aestronglyMeasurable e.open_target.measurableSet
    have hgi : Integrable fun p => g p * boxForm Φκ τ p ![(0, 1), (0, I)] :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g)
        ((hgcont.continuousOn.mul (hform.mono hgV)).integrableOn_compact hgc) fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    have hcongr (p) (hp : p ∈ V) : |(boxMatrix E.isFrame Φκ p).det| • (G (Φκ p) *
        E.crossForm τ (Φκ p)) = g p * boxForm Φκ τ p ![(0, 1), (0, I)] := by
      rw [← hdet p hp, hgΦ p hp, smul_eq_mul]
      exact mul_left_comm _ _ _
    have h0 (x) (hx : x ∉ Φκ '' V) : G x * E.crossForm τ x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_mul]
    constructor
    · refine IntegrableOn.integrable_of_forall_notMem_eq_zero ((integrableOn_image_iff E.isFrame hV
        hΦκ hV.measurableSet subset_rfl hb₀.injOn hb₀.injective_boxDeriv hmeas).2 ?_) h0
      exact (integrableOn_congr_fun hcongr hV.measurableSet).2 hgi.integrableOn
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, setIntegral_image_eq E.isFrame hV
        hΦκ hV.measurableSet subset_rfl hb₀.injOn hb₀.injective_boxDeriv hmeas,
        setIntegral_congr_fun hV.measurableSet hcongr]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      rw [hg0 p hp, zero_mul]
  refine ⟨fun ζ => ?_, ?_, key.mono fun n hn => hn.1, ?_⟩
  · refine ((finite_zeros (F := fun w => f (ζ, w)) (C := {w | (ζ, w) ∈ tsupport g}) ?_
      (fun w hw => ?_) fun w hw => hfreq (ζ, w) hw).image κ.symm).subset fun p hp => ?_
    · exact (hgc.isCompact.image continuous_snd).of_isClosed_subset
        ((isClosed_tsupport g).preimage (by fun_prop)) fun w hw => ⟨_, hw, rfl⟩
    · exact (hf.analyticOnNhd _ (hgV hw).2.1).comp₂ analyticAt_const analyticAt_id
    · obtain ⟨w, hwV, rfl⟩ := hsupp ζ hp
      have hw := (hVs ζ w hwV).trans_ne hp
      have h1 : (ζ, w) ∈ tsupport g := subset_tsupport g (right_ne_zero_of_mul hw)
      refine ⟨w, ⟨h1, by_contra fun h2 => hw ?_⟩, rfl⟩
      have h3 : AnalyticAt ℂ (fun w => f (ζ, w)) w :=
        (hf.analyticOnNhd _ (hgV h1).2.1).comp₂ analyticAt_const analyticAt_id
      simp [h3.analyticOrderAt_eq_zero.2 h2]
  · rw [hR]
    refine hRc.integrable_of_hasCompactSupport (.intro (hgc.isCompact.image continuous_fst)
      fun x hx => ?_)
    have h1 (w : ℂ) : g (x, w) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
    simp [h1]
  · rw [hR]
    exact hlim.congr' (key.mono fun n hn => hn.2.symm)

/-- **The parts of the two-forms across the fields** tend weakly to sums over the points of the
curve. -/
theorem tendstoSums (hΩ : IsOpen Ω) (hinj : InjOn Φ Ω) (ht : ∀ x ∈ Ω, (Φ x).1 = x.1.im)
    (hN : ∀ x ∈ Ω, N x.1 x.2 ≠ ⊤) (hB : ∀ x ∈ Ω, P.IsBoxAt Φ x)
    (hst : ∀ x ∈ Ω, P.IsSteadyAt D (Φ x).2) (hb : ∀ x ∈ Ω, P.IsBoundedAt (Φ x).2)
    (hL : ∀ x ∈ Ω, P.TendstoAt Φ N x) {G : ℝ × M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ G) (hc : HasCompactSupport G)
    (hs : tsupport G ⊆ Φ '' Ω) : P.TendstoSums Φ N Ω G := by
  refine induction_on_tsupport hG hc .zero (fun _ _ => .add) fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := hs hx
  obtain ⟨U, hU, h1⟩ := exists_mem_nhds_forall_tendstoSums hΩ hinj ht hN hq (hB q hq) (hst q hq)
    (hb q hq) (hL q hq)
  exact ⟨U, hU, fun g hg hgU => h1 g hg.continuous (hc.of_isClosed_subset (isClosed_tsupport g)
    (hgU.trans inter_subset_right)) (hgU.trans inter_subset_left)⟩

end SeibergWitten.HeegaardPlug.PathSequence
