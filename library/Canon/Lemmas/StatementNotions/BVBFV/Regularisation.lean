/-
The regularisation of the joined propagator of gauge fixings with image charges at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedRegularisation
import Canon.Lemmas.StatementNotions.BVBFV.CrossRemainder

/-!
# The regularisation at a seam

The joined forms of gauge fixings whose propagators have image charges at the seam have a
regularisation: cut-offs, the rest, and a base form of the rest which differs from it by a form
small at distinct feet.  These are the inputs of gauge data with a width.

## Main results

* `StatementNotions.BVBFV.HasSeamPropagators.exists_joinedRest`: the cut-offs, the differential of the
  charge and the rest.
* `StatementNotions.BVBFV.HasSeamPropagators.exists_joinedRegularisation`: the regularisation.
-/

open Set Filter Function
open QuantisationTheory.BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.CrossPropagator (IsCollarCentring)
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ}
  {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta E : P.PairForm (n + 1)} {V₀ : Set P.M} {B : G.S × ℝ → P.M} {δ₀ : ℝ}

/-- **The rest of adapted gauge fixings**, for a joined propagator with readings `E` at the seam:
the cut-offs, the differential of the charge and the rest; with any base form of the rest they are
a regularisation, and the squashed differential of the rest is smooth, closed and bounded at the
corner. -/
theorem HasSeamPropagators.exists_joinedRest (hg : HasSeamPropagators G A r g₁ g₂)
    (hS : IsSeamGeometry G A es t ν r W p) (hVW : V₀ ⊆ W)
    (hC₀ : IsSeamCollar (k := n + 1) G.seam V₀ B p t δ₀) (hflux : HasUnitFlux G B g₁ g₂)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (hval : IsSeamValued G c₁ c₂ p chi chiDual)
    (hA : ∀ R, IsLeafRegular G.seam V₀ p t δ₀ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V₀ p t δ₀ (chiDual R) fun y =>
      ∑ K, if h : n + 2 - joinedDegree c₁ c₂ K = n + 2 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0)
    (hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x)
    (hER : HasHalfReadings G.seam p t E
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual))
    (hEparts : VanishesOnParts P univ E)
    (hsphere : ∀ y, (𝓡∂ (n + 2)).IsInteriorPoint y → y ∉ range G.seam →
      Tendsto (fun r => _root_.BVBFV.chartSign P y *
        Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
          (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r) eta))
        (𝓝[>] 0) (𝓝 1)) :
    ∃ (V : Set P.M) (δ : ℝ) (χ ψ : P.M × P.M → ℝ) (U : Set P.M) (R : P.PairForm (n + 1))
      (T : P.PairForm (n + 2)),
      (V ⊆ V₀ ∧ δ ∈ Ioc 0 δ₀ ∧ IsSeamCollar (k := n + 1) G.seam V B p t δ) ∧
      (∀ δ' ∈ Ioc 0 δ, ∀ Ψ, IsRestBase B δ' R
          (restDifferential t (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
            T (imageDifferential A es ν χ)) Ψ →
        IsRegularisation A es t ν G.seam V B p δ δ' χ ψ eta U R Ψ
          (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T) ∧
      (∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam → R x = E x - chargePart A χ ψ eta x +
        absolutePullback t (imageHeightForm A es ν χ) x) ∧
      (∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0) ∧
      (HasHalfReadings G.seam p t R
          (restDifferential t (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
            T (imageDifferential A es ν χ)) ∧
        IsSeamRegular G.seam t R
          (restDifferential t (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
            T (imageDifferential A es ν χ))) ∧
      (Manifold.IsSmoothFormOn (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          {z : (G.S × G.S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
          (Manifold.pullback _ _ (collarPoint B)
            (restDifferential t
              (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T
              (imageDifferential A es ν χ))) ∧
        ∀ z : (G.S × G.S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
          Manifold.extDeriv (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
            (Manifold.pullback _ _ (collarPoint B)
              (restDifferential t
                (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T
                (imageDifferential A es ν χ))) z = 0) ∧
      (Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T ∧
        (IsOpen (imageDomain A es ν χ) ∧
          Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
            (imageDomain A es ν χ) (imageDifferential A es ν χ)) ∧
        ∀ s s', ((G.seam s, G.seam s'), ((0 : ℝ), (0 : ℝ))) ∈ imageDomain A es ν χ) ∧
      ∃ d₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 d₀, HasSquashedBound B d
        (restDifferential t (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
          T (imageDifferential A es ν χ)) := by
  -- a shorter collar, with closure inside
  have hδ : 0 < δ₀ / 2 := half_pos hC₀.pos
  have hC := hC₀.restrict hδ (half_le_self hC₀.pos.le)
  set V : Set P.M := V₀ ∩ {y | |t y| < δ₀ / 2}
  have hVW' : V ⊆ W := fun x hx => hVW hx.1
  have hfr : IsSeamFrame A es t ν V :=
    ⟨hC.isOpen, hC.isInteriorPoint, hS.frame.contMDiff_horizontal, hS.frame.contMDiff_height,
      hS.frame.norm_normal, fun x hx => hS.frame.inner_horizontal x (hVW' hx),
      fun x hx => hS.frame.mem_range x (hVW' hx)⟩
  obtain ⟨hK, hKV, -, -⟩ := hC₀.middle_properties
  have hVK : V ⊆ B '' (univ ×ˢ Icc (-(δ₀ / 2)) (δ₀ / 2)) := fun x hx =>
    ⟨(p x, t x), ⟨mem_univ _, abs_le.1 (le_of_lt hx.2)⟩, (hC₀.param_inverse x hx.1).2⟩
  have hes : ∀ s, es (G.seam s) = A.e (G.seam s) := fun s => by
    rw [hS.immersion_eq _ (hS.range_subset (mem_range_self s)),
      (hC.retraction_height_seam s).2, zero_smul, add_zero]
  -- the cut-offs
  obtain ⟨O, hO, hOs, hOgerm⟩ := hg.exists_chargeRegion hS hJ
  have hZ := hC.isClosed_range
  obtain ⟨χ, ψ, U, hχ, hψ, hχO, hsep, hχ1, hψZ, hsum, hU, hUb, hχψ⟩ :=
    exists_restCutOffs A hZ hC.isOpen hC.range_subset hK hVK
      (fun x hx => hC₀.isInteriorPoint x (hKV hx)) hO (by rintro _ ⟨s, rfl⟩; exact hOs s)
  have hχV : tsupport χ ⊆ V ×ˢ V := fun q hq => (hχO hq).2
  have hgerm := fun x (hx : x ∉ range G.seam) (hxs : (x, x) ∈ tsupport χ) =>
    hOgerm x hx (hχO hxs).1
  -- the differential of the charge
  have hCs := hJ.isSmoothFormOn_leafKernel
  have hdη : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) eta x =
        leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual x :=
    fun x hx hne => hJ.extDeriv_eta hx.1 hx.2 hne
  have hη := hJ.isSmoothOnTwoPointsIn_eta
  obtain ⟨T, hT, hTc, hTd, hTV⟩ := exists_chargeDifferential hZ hχ hsep hψ hψZ hsum hη hgerm hCs hdη
    hU hC.isOpen hχψ
  obtain ⟨R, hR, hRread, hRreg⟩ := hC.exists_rest hfr hes hχ hχV hsep hψ hψZ hsum hU hUb hχψ hη
    hgerm hE hER hCs hdη hT hTd hTV
  have hψsub : {q : P.M × P.M | ψ q ≠ 0} ⊆ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ := fun q hq =>
    ⟨fun h => hq (hψZ q (Or.inl h)).self_of_nhds, fun h => hq (hψZ q (Or.inr h)).self_of_nhds⟩
  have hcparts : VanishesOnParts P univ (chargePart A χ ψ eta) :=
    vanishesOnParts_chargePart hfr.isInteriorPoint hχV
      ⟨fun z hz y hne hy => hJ.vanishesOnParts_eta.1 z hz y hne (hψsub hy),
        fun z hz x hne hx => hJ.vanishesOnParts_eta.2 z hz x hne (hψsub hx)⟩
  have hUV : ∀ y ∈ U, y ∉ V := fun y hy hyV => by
    obtain ⟨h1, -, h2, -⟩ := hχψ y hy y hyV
    have := (hsum y).self_of_nhds
    rw [h1, h2] at this
    norm_num at this
  have hmem := hC.mem_imageDomain_absHeights hfr hes hχV hsep hχ1
  obtain ⟨hGo, hGs, -⟩ := hfr.imageDifferential_properties hχ hχV
  have hseam0 : ∀ s, t (G.seam s) = 0 := fun s => (hC.retraction_height_seam s).2
  refine ⟨V, δ₀ / 2, χ, ψ, U, R, T, ⟨inter_subset_left, ⟨hδ, half_le_self hC₀.pos.le⟩, hC⟩,
    fun δ' hδ' Ψ hΨ => ⟨hC, hfr, hδ', hχ, hχV, fun s => hχ1 _ (mem_range_self s), fun s s' hne hs =>
        ?_, hU, hUb, hUV, hT, hTc, hTV,
      isSmoothOnTwoPoints_chargePart hZ hχ hsep hψ hψZ hη, hTd,
      fun y hy => tendsto_integral_spherePair_chargePart hZ hψ hψZ hsum hgerm hS.orientation hy
        (hsphere y hy), hcparts, hRreg, hC.vanishesOnParts_rest hχV hR hEparts hcparts, hΨ⟩,
    hR, fun s => (hχ1 _ (mem_range_self s)).and (hψZ _ (Or.inl (mem_range_self s))),
    ⟨hRread, hRreg⟩, ?_,
    ⟨hT, ⟨hGo, hGs⟩, fun s s' => by simpa [hseam0] using hmem (G.seam s, G.seam s')⟩, ?_⟩
  · have hne' : G.seam s ≠ G.seam s' := fun h =>
      hne (by rw [← (hC.retraction_height_seam s).1, h, (hC.retraction_height_seam s').1])
    simpa [hes] using hsep _ hs hne'
  · exact hC.restDifferential_collarPoint _ (fun R => (hA R).mono inter_subset_left
        (half_le_self hC₀.pos.le)) (fun R => (hB R).mono inter_subset_left
        (half_le_self hC₀.pos.le)) hRreg hT hGs fun z _ => hmem _
  · obtain ⟨hhalf, hhalf'⟩ := ClusterLimit.isHalfRegularLeaf_joined hC₀ hS.height_fst hS.height_snd
      hflux hJ hval
    exact hC.exists_hasSquashedBound_restDifferential (joinedDegree_le c₁ c₂)
      (fun R => (hhalf R).mono inter_subset_left) (fun R => (hhalf' R).mono inter_subset_left)
      isOpen_univ (fun _ _ => mem_univ _) (hT.isSmoothFormOn univ) hGo
      (fun s s' => by simpa [hseam0] using hmem (G.seam s, G.seam s')) hGs

/-- **The regularisation of adapted gauge fixings**: joined forms regular along the seam in a
collar inside the frame, cut-offs, the rest with a base form small at distinct feet and flat parts
at collapsed pairs, and representatives of less than half the orders. -/
theorem HasSeamPropagators.exists_joinedRegularisation [Nonempty G.S]
    (hg : HasSeamPropagators G A r g₁ g₂) (hS : IsSeamGeometry G A es t ν r W p)
    (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) :
    ∃ (V : Set P.M) (B : G.S × ℝ → P.M) (δ δ' : ℝ) (chi : _) (chiDual : _) (eta : _)
      (χ ψ : P.M × P.M → ℝ) (U : Set P.M) (R E : P.PairForm (n + 1))
      (Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
        TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z
          [⋀^Fin (n + 1)]→L[ℝ] ℝ) (T : P.PairForm (n + 2)),
      V ⊆ W ∧ IsJoinedForms G c₁ c₂ chi chiDual eta ∧ IsSeamValued G c₁ c₂ p chi chiDual ∧
      ((∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
          ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
            chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0) ∧
        ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
          ∑ K, if h : n + 2 - joinedDegree c₁ c₂ K = n + 2 - joinedDegree c₁ c₂ R + 1 then
            chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0) ∧
      ((∀ R, IsHalfRegularLeaf V p t (chi R)) ∧ ∀ R, IsHalfRegularLeaf V p t (chiDual R)) ∧
      IsRegularisation A es t ν G.seam V B p δ δ' χ ψ eta U R Ψ
        (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T ∧
      (∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam →
        R x = E x - chargePart A χ ψ eta x + absolutePullback t (imageHeightForm A es ν χ) x) ∧
      (∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x) ∧
      (∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0) ∧
      HasHalfReadings G.seam p t R
        (restDifferential t (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual)
          T (imageDifferential A es ν χ)) ∧
      IsSmallAtDistinctFeet (Ψ -
        Manifold.pullback (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R) ∧
      ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N)
        (s : Set (ConfigurationVector (n + 1) k m))
        (K : SeamCentring P (range G.seam) V t c e s),
        IsCompact s → IsCollarCentring K p → ∀ z ∈ K.coords '' s, ∀ a b,
        (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
        ∀ ends : Fin k × Fin k, ∃ O ∈ 𝓝 z,
          HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (O ∩ K.coords '' s)
          (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
          (K.pairReading (regularisedRest V B p t R Ψ) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨V₀, B, δ₀, chi, chiDual, eta, hVW₀, hC₀, hflux, hJ, hval, hA, hB⟩ :=
    hg.exists_joinedLeaves hS c₁ c₂
  set E := seamExtendedEta G c₁ c₂ p eta
  have hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x := fun x hx =>
    seamExtendedEta_off G c₁ c₂ p eta hx.1 hx.2
  have hEparts : VanishesOnParts P univ E := hJ.vanishesOnParts_seamExtendedEta p
  have hER : HasHalfReadings G.seam p t E
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) :=
    hasHalfReadings_joinedEta c₁ c₂ hC₀ hS.height_fst hS.height_snd hflux hJ hval
  obtain ⟨V, δ, χ, ψ, U, R, T, ⟨hV, hδ, hC⟩, hreg, hR, hχψ, ⟨hhalf, hRreg⟩, ⟨hΘ, hdΘ⟩,
      ⟨hT, ⟨hGo, hGs⟩, hmem⟩, d₀, hd₀, hbound⟩ :=
    hg.exists_joinedRest hS hVW₀ hC₀ hflux hJ hval hA hB hE hER hEparts
      fun y hy hys => hJ.tendsto_integral_spherePair_eta A hS.orientation hy hys
  have hVW : V ⊆ W := hV.trans hVW₀
  obtain ⟨hchi, hchiDual⟩ :=
    isHalfRegularLeaf_joined hC hS.height_fst hS.height_snd hflux hJ hval
  -- the trace of the rest
  obtain ⟨O, D₁, D₂, hO, hOs, -, hD₁, hD₂, hpp, hmm, hpm, hmp⟩ :=
    hg.exists_restGerm hS hJ hχψ hR hE hRreg.isSmoothFormOn
  have htrace : ∀ (s : G.S), ∀ x ∈ (extChartAt (𝓡 (n + 1)) s).target, ∃ O ∈ 𝓝 (x, x),
      HasPairTrace O sideHeights (fun _ => 0) (chartReading s s
        (Manifold.pullback (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R)) := fun s x hx => by
    obtain ⟨r₀, g₃, hr₀, hg₃, hcross⟩ :=
      hg.exists_crossSmallRemainder hS hJ hVW hC hO hOs hmp s hx
    exact hC.exists_hasPairTrace_chartReading hhalf hO hD₁ hD₂ hpp hmm hpm s hx (hOs _) hr₀ hg₃
      hcross
  obtain ⟨d₁, hd₁, hgrow⟩ := hC.exists_hasCornerGrowth le_rfl hRreg hhalf.both fun s => by
    obtain ⟨O', hO', htr⟩ := htrace s _ (mem_extChartAt_target s)
    exact ⟨O', fun _ => 0, hO', continuousAt_const, htr⟩
  -- the base form
  set d := min d₀ d₁
  have hd : d ∈ Ioc 0 δ := ⟨lt_min hd₀.1 hd₁.1, (min_le_left _ _).trans hd₀.2.le⟩
  obtain ⟨δ', hδ', Ψ, hΨ, hsmall, hcol⟩ := exists_collapsedBase hC hd hRreg
    hΘ hdΘ
    (fun s x hx => hC.exists_hasSquashedReading_restDifferential (joinedDegree_le c₁ c₂) hchi
      hchiDual hT hGo hmem hGs s s ⟨hx, hx⟩)
    htrace hC.isSeamHeight (hgrow _ ⟨hd.1, min_le_right _ _⟩)
    (hbound _ ⟨hd.1, min_le_left _ _⟩) hhalf es ν
  exact ⟨V, B, δ, δ', chi, chiDual, eta, χ, ψ, U, R, E, Ψ, T, hVW, hJ, hval,
    ⟨fun R => (hA R).mono hV hδ.2, fun R => (hB R).mono hV hδ.2⟩, ⟨hchi, hchiDual⟩,
    hreg δ' ⟨hδ'.1, hδ'.2.trans hd.2⟩ Ψ hΨ, hR, hE, hχψ, hhalf, hsmall, hcol⟩

end StatementNotions.BVBFV

end
