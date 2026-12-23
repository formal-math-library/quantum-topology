/-
The regularisation of the joined propagator of adapted gauge fixings.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CollapsedBases
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.JoinedWidths
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossCollar
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSphere
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedExtensionParts
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedPairReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedRest
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RestGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CollarTrace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DifferentialReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TraceGrowth

/-!
# The regularisation of adapted gauge fixings

For gauge fixings adapted to a seam the joined forms have a regularisation: cut-offs, the rest and
a base form of the rest which differs from it by a form small at distinct feet and for which the
regularised rest has flat parts at the collapsed pairs.  The representatives are of less than half
the orders at the seam.  These are the inputs of gauge data with a width.

## Main results

* `QuantisationTheory.BVBFV.IsSeamGeometry.exists_joinedRegularisation`: the regularisation.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.CrossPropagator (IsCollarCentring)
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ}
  {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂}

/-- **The regularisation of adapted gauge fixings**: joined forms regular along the seam in a
collar inside the frame, cut-offs, the rest with a base form small at distinct feet and flat parts
at collapsed pairs, and representatives of less than half the orders. -/
theorem IsSeamGeometry.exists_joinedRegularisation [Nonempty G.S]
    (hS : IsSeamGeometry G A es t ν r W p) (hg : HasSeamGerms G A r p g₁ g₂)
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
    hS.exists_joinedLeaves hg c₁ c₂
  set E := seamExtendedEta G c₁ c₂ p eta
  have hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x := fun x hx =>
    seamExtendedEta_off G c₁ c₂ p eta hx.1 hx.2
  have hEparts : VanishesOnParts P univ E := hJ.vanishesOnParts_seamExtendedEta p
  have hER : HasHalfReadings G.seam p t E
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) :=
    hasHalfReadings_joinedEta c₁ c₂ hC₀ hS.height_fst hS.height_snd hflux hJ hval
  obtain ⟨V, δ, χ, ψ, U, R, T, ⟨hV, hδ, hC⟩, hreg, hR, hχψ, ⟨hhalf, hRreg⟩, ⟨hΘ, hdΘ⟩,
      ⟨hT, ⟨hGo, hGs⟩, hmem⟩, d₀, hd₀, hbound⟩ :=
    hS.exists_joinedRest hg hVW₀ hC₀ hflux hJ hval hA hB hE hER hEparts
      fun y hy hys => hJ.tendsto_integral_spherePair_eta A hS.orientation hy hys
  have hVW : V ⊆ W := hV.trans hVW₀
  obtain ⟨hchi, hchiDual⟩ :=
    isHalfRegularLeaf_joined hC hS.height_fst hS.height_snd hflux hJ hval
  -- the trace of the rest
  obtain ⟨O, D₁, D₂, hO, hOs, -, hD₁, hD₂, hpp, hmm, hpm, hmp⟩ :=
    hS.exists_restGerm hg hJ hχψ hR hE hRreg.isSmoothFormOn
  have htrace : ∀ (s : G.S), ∀ x ∈ (extChartAt (𝓡 (n + 1)) s).target, ∃ O ∈ 𝓝 (x, x),
      HasPairTrace O sideHeights (fun _ => 0) (chartReading s s
        (Manifold.pullback (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R)) := fun s x hx => by
    obtain ⟨r₀, g₃, hr₀, hg₃, hcross⟩ :=
      hS.exists_crossSmallRemainder hg hJ hVW hC hO hOs hmp s hx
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

end QuantisationTheory.BVBFV

end
