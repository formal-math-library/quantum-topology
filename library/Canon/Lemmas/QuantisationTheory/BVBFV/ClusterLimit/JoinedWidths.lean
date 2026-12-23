/-
Gauge data with a width from the regularised propagators and the squashed leaves.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RegularisedFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestHalfReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ShiftFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashedReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularisationData
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RestAssembly

/-!
# Gauge data with a width from a regularisation

Off the seam the regularised propagators are, for all small widths, the form that they regularise
at the pairs of distinct points and the rest less the image on the diagonal, and the squashed
leaves are the leaves.  So they are gauge data with a width, with these limits off the seam.  Where
the rest has flat parts at the collapsed pairs they have seam families.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsRegularisation.exists_gaugeWidth`: the gauge data
  with a width.
-/

open Filter Set Function Manifold BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation QuantisationTheory.BVBFV.CrossPropagator
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {seam : S → P.M} {V U : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {δ δ' : ℝ} {χ ψ : P.M × P.M → ℝ}
  {η R E : P.PairForm (n + 1)}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
/-- **The height of a collar is a height of its seam.** -/
theorem IsSeamCollar.isSeamHeight (hC : IsSeamCollar (k := n + 1) seam V B p t δ) :
    IsSeamHeight P (range seam) V t where
  isOpen := hC.isOpen
  isClosed := hC.isClosed_range
  subset := hC.range_subset
  isInteriorPoint := hC.isInteriorPoint
  contMDiff := hC.contMDiff_height
  eq_zero_iff x hx := by
    refine ⟨fun h0 => ⟨p x, by rw [← hC.param_zero, ← h0, (hC.param_inverse x hx).2]⟩, ?_⟩
    rintro ⟨s, rfl⟩
    rw [← hC.param_zero]
    exact (hC.param_mem (s, 0) ⟨trivial, neg_neg_of_pos hC.pos, hC.pos⟩).2.2
  transverse := by
    rintro _ ⟨s, rfl⟩
    have hI : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hC.pos) hC.pos
    refine ⟨fun a => B (s, a), hC.param_zero s, ?_,
      eventually_of_mem hI fun a ha => (hC.param_mem (s, a) ⟨trivial, ha⟩).2.2⟩
    exact ((hC.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-δ) δ from
        ⟨trivial, neg_neg_of_pos hC.pos, hC.pos⟩))).mdifferentiableAt (by simp)).comp (0 : ℝ)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

omit [IsManifold (𝓡 (n + 1)) ∞ S] in
/-- Off the seam the squashings do not move a point at any time, locally uniformly. -/
theorem IsSeamCollar.eventually_squashPath_eq (hC : IsSeamCollar (k := n + 1) seam V B p t δ)
    {x : P.M} (hx : x ∉ range seam) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, z.1 ∈ Ioo 0 (δ / 8) ∧
      seamSquash V B p t z.1 z.2 = z.2 ∧
      ∀ s, ∀ᶠ y in 𝓝 (z.2, s), squashPath V B p t z.1 y = y.1 := by
  obtain ⟨hK, hKV, -, hfix⟩ := hC.middle_properties
  by_cases hV : x ∈ V
  · have ht : 0 < |t x| := abs_pos.2 fun h0 => hx
      ⟨p x, by rw [← hC.param_zero, ← h0, (hC.param_inverse x hV).2]⟩
    have hO : IsOpen {y : P.M | |t x| / 2 < |t y|} :=
      isOpen_lt continuous_const hC.contMDiff_height.continuous.abs
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (lt_min (half_pos ht) (by linarith [hC.pos] :
        0 < δ / 8))) (hO.mem_nhds (show x ∈ {y : P.M | |t x| / 2 < |t y|} from
          half_lt_self ht))] with z hz
    obtain ⟨⟨h0, h1⟩, h2⟩ := hz
    have hlt : z.1 < |t x| / 2 := h1.trans_le (min_le_left _ _)
    refine ⟨⟨h0, h1.trans_le (min_le_right _ _)⟩,
      seamSquash_of_le_abs hC.param_inverse h0 (hlt.le.trans (le_of_lt h2)), fun s => ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (hO.mem_nhds (show (z.2, s).1 ∈ {y : P.M | |t x| / 2 < |t y|} from h2))] with y hy
    exact squashPath_of_le_abs hC.param_inverse h0 (hlt.le.trans (le_of_lt hy)) y.2
  · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by linarith [hC.pos] : 0 < δ / 8))
      (hK.isOpen_compl.mem_nhds fun h => hV (hKV h))] with z hz
    refine ⟨hz.1, hfix _ hz.1 _ hz.2, fun s => ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (hK.isOpen_compl.mem_nhds (show (z.2, s).1 ∉ B '' (univ ×ˢ Icc (-(δ / 2)) (δ / 2)) from
        hz.2))] with y hy
    exact hC.squashPath_of_notMem hz.1 hy y.2

/-- **Off the seam the regularised propagator is the summand singular on the diagonal less the
image plus the rest**, for all small widths and near each pair. -/
theorem IsRegularisation.eventually_regularPropagator_eq
    (h : IsRegularisation A es t ν seam V B p δ δ' χ ψ η U R Ψ C T) {x₀ : P.M × P.M}
    (h₁ : x₀.1 ∉ range seam) (h₂ : x₀.2 ∉ range seam) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀,
      regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) z.1 z.2 =
        (chargePart A χ ψ η - imageLimit A es t ν χ + R) z.2 := by
  have hC := h.collar
  obtain ⟨-, -, -, hG0, -, -⟩ :=
    h.frame.imageDifferential_properties h.contMDiff_cutOff h.cutOff_support
  have htc : Continuous t := hC.contMDiff_height.continuous
  -- the squashings fix both points
  have hto₁ : ∀ f : P.M × P.M → P.M, Continuous f →
      Tendsto (fun z : ℝ × (P.M × P.M) => (z.1, f z.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (f x₀)) := fun f hf =>
    tendsto_fst.prodMk ((hf.tendsto x₀).comp tendsto_snd)
  have hfix₁ := (hto₁ _ continuous_fst).eventually (hC.eventually_squashPath_eq h₁)
  have hfix₂ := (hto₁ _ continuous_snd).eventually (hC.eventually_squashPath_eq h₂)
  -- the regularised rest is the rest
  have hto : Tendsto (fun z : ℝ × (P.M × P.M) => (z.2, z.1)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀)
      (𝓝[univ ×ˢ Ioi 0] (x₀, (0 : ℝ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_snd.prodMk_nhds (tendsto_fst.mono_right nhdsWithin_le_nhds), ?_⟩
    exact (Eventually.prod_inl (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 from self_mem_nhdsWithin)
      (𝓝 x₀)).mono fun z hz => ⟨trivial, hz⟩
  have hrest : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀, regularisedAt V B p t R Ψ z.1 z.2 = R z.2 := by
    filter_upwards [hto.eventually (eventually_regularisedRest_eq hC (R := R) (Ψ := Ψ) (Or.inl h₁)),
      hto.eventually (eventually_pullback_squashWidth_eq_fst hC (R := R) h₁ h₂)] with z e₁ e₂
    rw [regularisedAt, pullback_apply_congr (f := fun y : P.M × P.M => (y, z.1)) (e₁.trans e₂),
      pullback_pullback_at (g := fun y : P.M × P.M => (y, z.1)) (h := Prod.fst)
        mdifferentiableAt_fst (mdifferentiableAt_id.prodMk mdifferentiableAt_const) R]
    exact pullback_id_at _ _
  -- near the pair the image is either absent or at nonzero heights
  have himg : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₀,
      imagePart A es t ν χ z.1 z.2 = imageLimit A es t ν χ z.2 ∧
        (z.2 ∉ tsupport χ ∨ z.1 < |t z.2.1| ∧ z.1 < |t z.2.2|) := by
    by_cases hs : x₀ ∈ tsupport χ
    · have hs' := h.cutOff_support hs
      have hne : ∀ {y : P.M}, y ∈ V → y ∉ range seam → 0 < |t y| := fun hy hy' =>
        abs_pos.2 fun h0 => hy' ((hC.isSeamHeight.eq_zero_iff _ hy).1 h0)
      set c := min |t x₀.1| |t x₀.2| / 2
      have hc : 0 < c := half_pos (lt_min (hne hs'.1 h₁) (hne hs'.2 h₂))
      have hlt : IsOpen {y : P.M × P.M | c < |t y.1| ∧ c < |t y.2|} :=
        (isOpen_lt continuous_const (htc.comp continuous_fst).abs).inter
          (isOpen_lt continuous_const (htc.comp continuous_snd).abs)
      have hx₀ : x₀ ∈ {y : P.M × P.M | c < |t y.1| ∧ c < |t y.2|} :=
        ⟨lt_of_lt_of_le (half_lt_self (lt_min (hne hs'.1 h₁) (hne hs'.2 h₂))) (min_le_left _ _),
          lt_of_lt_of_le (half_lt_self (lt_min (hne hs'.1 h₁) (hne hs'.2 h₂))) (min_le_right _ _)⟩
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hc) (hlt.mem_nhds hx₀)] with z hz
      obtain ⟨⟨h0, hzc⟩, hz₂⟩ := hz
      refine ⟨?_, Or.inr ⟨hzc.trans hz₂.1, hzc.trans hz₂.2⟩⟩
      have hmap : ∀ (μ : EuclideanSpace ℝ (Fin N)) {y : P.M}, c < |t y| →
          profileMap es t μ z.1 =ᶠ[𝓝 y] fun w => es w + |t w| • μ := fun μ y hy => by
        filter_upwards [(htc.abs.continuousAt (x := y)).eventually (lt_mem_nhds (hzc.trans hy))]
          with w hw
        exact profileMap_of_le_abs h0 hw.le
      rw [imagePart, imageLimit, meanPullback_congr A (b' := fun w => es w - |t w| • ν)
        (hmap ν hz₂.1) ((hmap (-ν) hz₂.2).trans
          (Eventually.of_forall fun w => by simp [sub_eq_add_neg]))]
    · filter_upwards [prod_mem_prod (univ_mem (f := 𝓝[>] (0 : ℝ)))
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hs)] with z hz
      refine ⟨?_, Or.inl hz.2⟩
      rw [imagePart, imageLimit, image_eq_zero_of_notMem_tsupport hz.2, zero_smul, zero_smul]
  filter_upwards [hfix₁, hfix₂, hrest, himg] with z f₁ f₂ hr hi
  obtain ⟨hε, -, g₁⟩ := f₁
  obtain ⟨-, -, g₂⟩ := f₂
  have hpath : ∀ s, squashPairPath V B p t z.1 =ᶠ[𝓝 (z.2, s)] Prod.fst := fun s => by
    filter_upwards [(((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto
        (z.2, s)).eventually (g₁ s),
      (((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto
        (z.2, s)).eventually (g₂ s)] with y e₁ e₂
    exact Prod.ext e₁ e₂
  have hT : squashShift V B p t T z.1 z.2 = 0 := by
    refine timeIntegral_eq_zero_of_insertion fun s _ =>
      ContinuousAlternatingMap.ext fun v => ?_
    rw [timeInsertion_apply]
    refine (Manifold.pullback_apply _ _ _ _).trans ?_
    refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin (n + 2)) ?_
    rw [(hpath s).mfderiv_eq, mfderiv_fst]
    rfl
  have hG : imageShift V B p t (imageDifferential A es ν χ) z.1 z.2 = 0 := by
    rcases hi.2 with hs | hh
    · refine Manifold.timeIntegral_eq_zero fun s _ => ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply, hG0 (imagePairPath V B p t z.1 (z.2, s))
        (show squashPairPath V B p t z.1 (z.2, s) ∉ tsupport χ by
          rw [(hpath s).eq_of_nhds]; exact hs)]
      rfl
    · exact imageShift_eq_zero hC.param_inverse htc hε.1 hh.1 hh.2 _
  simp only [regularPropagator, Pi.add_apply, Pi.sub_apply, hr, hT, hG, hi.1]
  abel

/-- **Gauge data with a width from a regularisation**: the regularised propagators and the
squashed leaves.  Off the seam their limit is the propagator at the pairs of distinct points and
the rest less the image on the diagonal, and they have seam families if the rest has flat parts at
the collapsed pairs. -/
theorem IsRegularisation.exists_gaugeWidth
    (h : IsRegularisation A es t ν seam V B p δ δ' χ ψ η U R Ψ C T)
    (heW : ∀ x ∈ V, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
    (hgr : ∀ u v : EuclideanSpace ℝ (Fin N), ‖u‖ = ‖v‖ → A.g u = A.g v)
    (hes : ∀ x ∈ V, es x = es (seam (p x)))
    (hψ : ∀ s, ∀ᶠ y in 𝓝 (seam s, seam s), ψ y = 0)
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range seam →
      R x = E x - chargePart A χ ψ η x + absolutePullback t (imageHeightForm A es ν χ) x)
    (hE : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ, E x = η x) {R' : P.PairForm (n + 2)}
    (hhalf : HasHalfReadings seam p t R R')
    (hΨ : IsSmallAtDistinctFeet (Ψ -
      Manifold.pullback (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R))
    (hcol : ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N)
      (s : Set (ConfigurationVector (n + 1) k m)) (K : SeamCentring P (range seam) V t c e s),
      IsCompact s → IsCollarCentring K p → ∀ z ∈ K.coords '' s, ∀ a b,
      (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
      ∀ ends : Fin k × Fin k, ∃ O ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (O ∩ K.coords '' s)
        (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
        (K.pairReading (regularisedRest V B p t R Ψ) (Sum.inl a) (Sum.inl b)))
    {G : GaugeData (n + 1) P.M P.N}
    (hoff : ∀ x ∈ (range seam)ᶜ ×ˢ (range seam)ᶜ, x.1 ≠ x.2 → G.eta x = η x)
    (hdiag : ∀ x, x ∉ range seam → G.eta (x, x) = R (x, x) - imageLimit A es t ν χ (x, x))
    (hchi : ∀ r, IsHalfRegularLeaf V p t (G.chi r) ∧
      Manifold.IsSmoothFormOn (𝓡∂ (n + 2)) (range seam)ᶜ (G.chi r))
    (hchiDual : ∀ r, IsHalfRegularLeaf V p t (G.chiDual r) ∧
      Manifold.IsSmoothFormOn (𝓡∂ (n + 2)) (range seam)ᶜ (G.chiDual r)) :
    ∃ D : GaugeWidth G,
      (∀ ε, D.eta ε =
        regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) ∧
      (∀ ε r, D.chi ε r =
        Manifold.pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) (G.chi r)) ∧
      (∀ ε r, D.chiDual ε r =
        Manifold.pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) (G.chiDual r)) ∧
      D.IsLimit (range seam) ∧ D.HasWidthFamilies (range seam) V t es ν ∧
      IsRegularisedFamily A es t ν seam p V D.eta := by
  have hC := h.collar
  have hW := hC.isSeamHeight
  have hfr := h.frame
  obtain ⟨hΩ, hGs, -, hG0, -, -⟩ :=
    hfr.imageDifferential_properties h.contMDiff_cutOff h.cutOff_support
  have hleaf : ∀ {q : ℕ} (L : (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ) {x : P.M},
      x ∉ range seam → ∃ O ∈ 𝓝 x, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ O,
        Manifold.pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) L y = L y := by
    intro q L x hx
    obtain ⟨O, d, hO, hxO, -, hd, hid⟩ := exists_seamSquash_eq_self hC hx
    refine ⟨O, hO.mem_nhds hxO, eventually_of_mem (Ioo_mem_nhdsGT hd) fun ε hε y hy => ?_⟩
    rw [Manifold.pullback_eq_of_eventuallyEq L
      (eventually_of_mem (hO.mem_nhds hy) fun z hz => hid z hz ε hε), pullback_id_at]
  refine ⟨⟨fun ε => regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε,
    fun ε r => Manifold.pullback _ _ (seamSquash V B p t ε) (G.chi r),
    fun ε r => Manifold.pullback _ _ (seamSquash V B p t ε) (G.chiDual r)⟩,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨fun x h₁ h₂ => ?_, fun r x hx => hleaf (G.chi r) hx,
      fun r x hx => hleaf (G.chiDual r) hx⟩, ?_⟩
  · -- off the seam the limit is the form that is regularised
    have hopen : IsOpen ((range seam)ᶜ ×ˢ (range seam)ᶜ) :=
      hW.isClosed.isOpen_compl.prod hW.isClosed.isOpen_compl
    have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x,
        regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) z.1 z.2 =
          G.eta z.2 := by
      filter_upwards [h.eventually_regularPropagator_eq h₁ h₂,
        tendsto_snd.eventually (hopen.eventually_mem (show x ∈ _ from ⟨h₁, h₂⟩))] with z hz hz'
      rw [hz]
      simp only [Pi.add_apply, Pi.sub_apply]
      by_cases he : z.2.1 = z.2.2
      · obtain ⟨ε, a, b⟩ := z
        obtain rfl : a = b := he
        rw [hdiag _ hz'.1, chargePart, if_pos rfl]
        abel
      · have habs : absolutePullback t (imageHeightForm A es ν χ) z.2 =
            imageLimit A es t ν χ z.2 := by
          by_cases hs : z.2 ∈ tsupport χ
          · have hV := h.cutOff_support hs
            exact absolutePullback_imageHeightForm hfr
              (fun h0 => hz'.1 ((hW.eq_zero_iff _ hV.1).1 h0))
              (fun h0 => hz'.2 ((hW.eq_zero_iff _ hV.2).1 h0))
          · rw [absolutePullback_eq_zero, imageLimit, image_eq_zero_of_notMem_tsupport hs,
              zero_smul]
            rw [imageHeightForm, image_eq_zero_of_notMem_tsupport hs, zero_smul]
        rw [hoff _ hz' he, hR _ (Or.inl he), hE _ hz', habs]
        abel
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hev
    exact ⟨{y | pb y}, hb, ha.mono fun ε hε y hy => hab hε hy⟩
  · -- the families
    have hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ seam := by
      rw [show seam = fun s => B (s, 0) from funext fun s => (hC.param_zero s).symm]
      exact hC.contMDiffOn_param.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
        fun s => ⟨trivial, neg_neg_of_pos hC.pos, hC.pos⟩
    have hsm : IsSmoothOnTwoPoints P
        fun y => χ y • meanPullback A A.e A.e y + ψ y • η y :=
      isSmoothOnTwoPointsIn_univ_iff.1 <| (isSmoothOnTwoPointsIn_univ_iff.2
        h.isSmoothOnTwoPoints_charge).congr isOpen_univ fun y _ hy => by
          rw [chargePart, if_neg hy]
    have hreg : IsRegularisedFamily A es t ν seam p V fun ε =>
        regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε := by
      refine ⟨χ, ψ, η, fun ε => regularisedAt V B p t R Ψ ε + (squashShift V B p t T ε -
        imageShift V B p t (imageDifferential A es ν χ) ε), h.contMDiff_cutOff, h.cutOff_support,
        by rintro _ ⟨v, rfl⟩; exact (h.cutOff_one v).and (hψ v), ?_, hsm,
        Eventually.of_forall fun ε => by simp only [regularPropagator]; abel,
        fun k m c e s K hs hK q q' hne ends => SeamCentring.hasSeamFamily_pair_add ?_ ?_⟩
      · rintro ⟨y, y'⟩ hy ⟨v, rfl⟩ ⟨v', rfl⟩ hne'
        exact h.separated v v' (fun e => hne' (congrArg seam e)) hy
      · exact K.hasSeamFamily_regularisedRest hC hW hs rfl h.isSeamRegular.isSmoothFormOn
          (hhalf.isHalfRegularPair hC) hΨ hne (Eventually.of_forall fun _ => rfl) _
          fun z hz a b ha hb hab => by subst ha hb; exact hcol k m c e s K hs hK z hz a b hab _
      · exact K.hasSeamFamily_shift hW hs hC h.isOpen_boundaryNhd h.boundary_mem
          h.isSmoothForm_chargeDifferential h.chargeDifferential_eq_zero hΩ hGs
          (fun ε hε z => imagePairPath_mem_imageDomain hfr h.cutOff_support hC (fun _ hx _ => hx)
            h.cutOff_one h.separated ⟨hε.1, by linarith [hε.2, hC.pos]⟩ z)
          (fun z hz => hG0 z fun hs' => hz.elim
            (fun hu => h.notMem_collar _ hu (h.cutOff_support hs').1)
            fun hu => h.notMem_collar _ hu (h.cutOff_support hs').2) q q' _
    exact ⟨GaugeWidth.hasWidthFamilies_of_collar hW hfr heW hσ hC.contMDiffOn_retraction hes
      (fun k m c e s K hs hK v₀ q q' hne => hreg.hasSeamFamily hW hfr heW hs₀ hgr K hs hK v₀ hne)
      fun k m c e s K hs _ v₀ r q =>
        ⟨hasSeamFamily_squashedLeaf hC hW hs rfl (hchi r).1 (hchi r).2 q _,
          hasSeamFamily_squashedLeaf hC hW hs rfl (hchiDual r).1 (hchiDual r).2 q _⟩, hreg⟩

end QuantisationTheory.BVBFV.SeamRegularisation

end
