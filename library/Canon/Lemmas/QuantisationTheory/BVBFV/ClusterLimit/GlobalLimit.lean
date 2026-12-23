/-
The limit of configuration integrals from flat parts at the strata at the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LocalLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkCharts

/-!
# The cluster limit of a configuration integral

A product of factors depending on a width, which near configurations off the seam is eventually
a fixed product and which near every configuration has coordinates at the seam in which it has
flat parts at every stratum at the seam, has
configuration integrals tending to that of the fixed product, which converges absolutely.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.seamIntegrand`: the product at one width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_configurationIntegral_of_seamParts`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m : ℕ} {P : PolarisedManifold (n + 1)}

/-- The product of the factors at width `h` as a form of top degree. -/
def seamIntegrand (G : GaugeData (n + 1) P.M P.N) (L : List (SeamFactor P k m)) (h : ℝ)
    (x : Fin k → P.M) (y : Fin m → P.N)
    (w : Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) : ℝ :=
  wedgeValue (L.map fun j => (⟨(j.atWidth h).degree, (j.atWidth h).value G x y⟩ :
    HomForm (ConfigurationVector (n + 1) k m))) w

/-- Almost all coordinates in a product of charts give distinct points. -/
theorem ae_mem_configurationTarget (c : Fin k → P.M) (e : Fin m → P.N) :
    ∀ᵐ u ∂(volume : Measure (ConfigurationVector (n + 1) k m)),
      u ∈ configurationBox c e → u ∈ configurationTarget c e := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (Fin k → EuclideanSpace ℝ (Fin (n + 1 + 1)))))
      (ν := (volume : Measure (Fin m → EuclideanSpace ℝ (Fin (n + 1)))))).ae
      (ae_injective_interior (Q := P) c), ae_injective_boundaryPoint c e] with u h1 h2 hu
  exact ⟨hu.1, hu.2, (h1 fun v _ => hu.1 v).1, h2 n.succ_ne_zero hu⟩

variable {seam W : Set P.M} {t : P.M → ℝ}

/-- **The limit of configuration integrals from seam parts.** -/
theorem tendsto_configurationIntegral_of_seamParts (hW : IsSeamHeight P seam W t)
    (G : GaugeData (n + 1) P.M P.N) (hincl : G.incl = P.incl) (L : List (SeamFactor P k m))
    (ends : Fin L.length → Fin k × Fin k) (ς : ℂ)
    {F₀ : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℝ}
    (hint : ∀ᶠ h in 𝓝[>] 0, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      fun x y w => (seamIntegrand G L h x y w : ℂ))
    (hoff : ∀ x y, (∀ v, x v ∉ seam) →
      ∃ O ∈ 𝓝 (x, y), ∀ᶠ h in 𝓝[>] 0, ∀ p ∈ O, seamIntegrand G L h p.1 p.2 = F₀ p.1 p.2)
    (hform : ∀ (x : Fin k → P.M) (y : Fin m → P.N), Injective x → Injective y →
      (∀ v, (𝓡∂ (n + 1 + 1)).IsInteriorPoint (x v)) → (∃ v, x v ∈ seam) →
      ∃ Ω : ConfigurationVector (n + 1) k m [⋀^Fin (k * (n + 1 + 1) + m * (n + 1))]→ₗ[ℝ] ℂ,
        ∀ w, (F₀ x y w : ℂ) = Ω w)
    (hparts : ∀ c e u₀, (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
      (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
      ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
      s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
      ∃ η : ∀ i : Fin L.length, ℝ → ConfigurationVector (n + 1) k m →
        (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin L[i].degree]→L[ℝ] ℝ,
      (∀ᶠ h in 𝓝[>] 0, ∀ i : Fin L.length, ∀ w ∈ K.coords '' s,
        ∀ x : Fin L[i].degree → ConfigurationVector (n + 1) k m,
        η i h w (fun l => (x l, 0)) = K.factorForm h w L[i] x) ∧
      ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty →
        HasSeamParts (fun v => K.base (Sum.inl v)) z (K.coords '' s) (List.finRange L.length)
          (fun i => L[i].degree) ends η) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => ς * (F₀ x y w : ℂ)) ∧
      Tendsto (fun h => configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (seamIntegrand G L h x y w : ℂ)) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          fun x y w => ς * (F₀ x y w : ℂ))) := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n + 1) (k := k) (m := m)
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight (n + 1) k m P.M P.N
  -- the weighted coefficient in the box of one product of charts
  let Φ : (Fin k → P.M) → (Fin m → P.N) → ((Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℝ) →
      ConfigurationVector (n + 1) k m → ℝ := fun c e F => (configurationBox c e).indicator
    fun u => partitionWeight (n := n + 1) (c, e) (bulkPoints P c u) (boundaryPoints P e u) *
      configurationSign P.orientation P.boundaryOrientation c (bulkPoints P c u) e
        (boundaryPoints P e u) * F (bulkPoints P c u) (boundaryPoints P e u)
          (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u))
  have hcast : ∀ c e F (z : ℂ), ∀ u ∈ configurationTarget c e,
      configurationIntegrand P.orientation P.boundaryOrientation (fun x y w => z * (F x y w : ℂ))
        c e u = z * (Φ c e F u : ℂ) := fun c e F z u hu => by
    simp only [Φ, indicator_of_mem (show u ∈ configurationBox c e from ⟨hu.1, hu.2.1⟩),
      configurationIntegrand, partitionWeight]
    push_cast
    exact mul_left_comm _ _ _
  have hscale : ∀ (F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℝ) (z : ℂ),
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => (F x y w : ℂ)) →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => z * (F x y w : ℂ)) := fun F z hF => by
    refine ⟨fun x y hx hy hi => ?_, fun c e => ?_⟩
    · obtain ⟨Ω, hΩ⟩ := hF.1 x y hx hy hi
      refine ⟨z • Ω, fun w => ?_⟩
      have h1 : (F x y w : ℂ) = Ω w := hΩ w
      simp only [h1, AlternatingMap.smul_apply, smul_eq_mul]
    · have h1 : IntegrableOn (fun u => z * configurationIntegrand P.orientation
          P.boundaryOrientation (fun x y w => (F x y w : ℂ)) c e u) (configurationTarget c e) :=
        Integrable.const_mul (hF.2 c e) z
      refine h1.congr_fun (fun u hu => ?_) measurableSet_target
      have h2 := hcast c e F 1 u hu
      simp only [one_mul] at h2
      exact (congrArg (fun a : ℂ => z * a) h2).trans (hcast c e F z u hu).symm
  have hae : ∀ c e F, (configurationTarget c e).indicator (Φ c e F) =ᵐ[volume] Φ c e F :=
    fun c e F => by
    filter_upwards [ae_mem_configurationTarget c e] with u hu
    by_cases h : u ∈ configurationTarget c e
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact (indicator_of_notMem (fun h' => h (hu h')) _).symm
  have hIntegral : ∀ c e F (z : ℂ), (∫ u in configurationTarget c e, configurationIntegrand
      P.orientation P.boundaryOrientation (fun x y w => z * (F x y w : ℂ)) c e u) =
        z * ((∫ u, Φ c e F u : ℝ) : ℂ) := fun c e F z => by
    rw [setIntegral_congr_fun measurableSet_target (hcast c e F z), integral_const_mul,
      integral_complex_ofReal, ← integral_indicator measurableSet_target,
      integral_congr_ae (hae c e F)]
  have hlocal : ∀ c e, ((∀ᶠ h in 𝓝[>] 0, Integrable (Φ c e (seamIntegrand G L h))) ∧
      Integrable (Φ c e F₀) ∧ Tendsto (fun h => ∫ u, Φ c e (seamIntegrand G L h) u) (𝓝[>] 0)
        (𝓝 (∫ u, Φ c e F₀ u))) := fun c e => by
    have hintΦ : ∀ᶠ h in 𝓝[>] 0, Integrable (Φ c e (seamIntegrand G L h)) := by
      filter_upwards [hint] with h hh
      have h1 : IntegrableOn (Φ c e (seamIntegrand G L h)) (configurationTarget c e) := by
        refine (Complex.reCLM.integrable_comp (hh.2 c e)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_target] with u hu
        have h2 := hcast c e (seamIntegrand G L h) 1 u hu
        simp only [one_mul] at h2
        simp [h2]
      exact ((integrable_indicator_iff measurableSet_target).2 h1).congr (hae c e _)
    obtain ⟨Q, hQ, hQbox, hQmem⟩ := exists_compact_coordinates (c := c) (e := e)
      (K := (⋂ v, (fun p : (Fin k → P.M) × (Fin m → P.N) => p.1 v) ⁻¹'
          tsupport ((Manifold.chartPartition (𝓡∂ (n + 1 + 1)) P.M).1 (c v))) ∩
        ⋂ b, (fun p : (Fin k → P.M) × (Fin m → P.N) => p.2 b) ⁻¹'
          tsupport ((Manifold.chartPartition (𝓡 (n + 1)) P.N).1 (e b)))
      ((isClosed_iInter fun v => (isClosed_tsupport _).preimage
          ((continuous_apply v).comp continuous_fst)).inter
        (isClosed_iInter fun b => (isClosed_tsupport _).preimage
          ((continuous_apply b).comp continuous_snd)))
      fun p hp => ⟨fun v => by
          rw [extChartAt_source]
          exact (Manifold.chartPartition (𝓡∂ (n + 1 + 1)) P.M).2 (c v) (mem_iInter.1 hp.1 v),
        fun b => by
          rw [extChartAt_source]
          exact (Manifold.chartPartition (𝓡 (n + 1)) P.N).2 (e b) (mem_iInter.1 hp.2 b)⟩
    have hsupp : ∀ F, support (Φ c e F) ⊆ Q := fun F u hu => by
      by_contra hnQ
      have hbox : u ∈ configurationBox c e := by
        by_contra h
        exact hu (indicator_of_notMem h _)
      refine hu ((indicator_of_mem hbox _).trans ?_)
      have hw : partitionWeight (n := n + 1) (c, e) (bulkPoints P c u)
          (boundaryPoints P e u) = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        exact hnQ (hQmem u hbox ⟨mem_iInter.2 fun v => subset_tsupport _
          (Finset.prod_ne_zero_iff.1 h1 v (Finset.mem_univ _)), mem_iInter.2 fun b =>
          subset_tsupport _ (Finset.prod_ne_zero_iff.1 h2 b (Finset.mem_univ _))⟩)
      rw [hw]
      ring
    refine tendsto_integral_of_local hQ (fun h => hsupp _) (hsupp _) fun u₀ hu₀ => ?_
    obtain ⟨s, hs, hu₀s, hsA, K, η, hη, hseam⟩ :=
      hparts c e u₀ (hQbox u₀ hu₀).1.1 (hQbox u₀ hu₀).1.2
    have hA : ∀ F, support (Φ c e F) ⊆
        {u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))} := fun F u hu v =>
      extChartAt_target_subset_range (c v) ((hQbox u (hsupp F hu)).1.1 v)
    have hbox : ∀ u ∈ s, u ∈ configurationBox c e := fun u hu =>
      ⟨K.bulk_mem u hu, K.boundary_mem u hu⟩
    refine exists_limit_nhds_of_seamParts hW K hs hsA hu₀s G hincl L ends (fun h => hA _) (hA _)
      (continuousOn_weightSign K.toCentring) (Eventually.of_forall fun h u hu => ?_)
      (hintΦ.mono fun h hh => hh.integrableOn) (fun u hu hus => ?_) η hη hseam
    · exact indicator_of_mem (hbox u hu) _
    · obtain ⟨O, hO, heq⟩ := hoff _ (boundaryPoints P e u) hus
      have hc : ContinuousWithinAt (fun u => (bulkPoints P c u, boundaryPoints P e u)) s u :=
        (continuousOn_pi.2 fun v => continuousOn_bulkPoints K.toCentring v).prodMk
          (continuousOn_pi.2 fun b => continuousOn_boundaryPoints K.toCentring b) u hu
      obtain ⟨O', hO', hsub⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc.preimage_mem_nhdsWithin hO)
      refine ⟨O', hO', heq.mono fun h hh u' hu' => ?_⟩
      simp only [Φ, indicator_of_mem (hbox u' hu'.2)]
      rw [hh _ (hsub hu')]
  have hF₀ : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (fun x y w => ς * (F₀ x y w : ℂ)) := by
    refine ⟨fun x y hx hy hi => ?_, fun c e => ?_⟩
    · obtain ⟨Ω, hΩ⟩ : ∃ Ω : ConfigurationVector (n + 1) k m
          [⋀^Fin (k * (n + 1 + 1) + m * (n + 1))]→ₗ[ℝ] ℂ, ∀ w, (F₀ x y w : ℂ) = Ω w := by
        by_cases hs : ∃ v, x v ∈ seam
        · exact hform x y hx hy hi hs
        · obtain ⟨O, hO, heq⟩ := hoff x y fun v hv => hs ⟨v, hv⟩
          obtain ⟨h, hh, hh'⟩ := (heq.and hint).exists
          obtain ⟨Ω, hΩ⟩ := hh'.1 x y hx hy hi
          have h0 : seamIntegrand G L h x y = F₀ x y := hh (x, y) (mem_of_mem_nhds hO)
          refine ⟨Ω, fun w => ?_⟩
          rw [← h0]
          exact hΩ w
      refine ⟨ς • Ω, fun w => ?_⟩
      simp only [hΩ w, AlternatingMap.smul_apply, smul_eq_mul]
    · have h1 : IntegrableOn (fun u => ς * (Φ c e F₀ u : ℂ)) (configurationTarget c e) :=
        ((hlocal c e).2.1.ofReal.const_mul ς).integrableOn
      exact h1.congr_fun (fun u hu => (hcast c e F₀ ς u hu).symm) measurableSet_target
  refine ⟨hF₀, ?_⟩
  have hsum : ∀ F : (Fin k → P.M) → (Fin m → P.N) →
      (Fin (k * (n + 1 + 1) + m * (n + 1)) → ConfigurationVector (n + 1) k m) → ℝ,
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => ς * (F x y w : ℂ)) →
      configurationIntegral P.orientation P.boundaryOrientation
        (fun x y w => ς * (F x y w : ℂ)) =
          ∑ ce ∈ S, ς * ((∫ u, Φ ce.1 ce.2 F u : ℝ) : ℂ) := fun F hF => by
    rw [configurationIntegral, if_pos hF, finsum_eq_sum_of_support_subset _ (s := S)]
    · exact Finset.sum_congr rfl fun ce _ => hIntegral ce.1 ce.2 F ς
    · intro ce hce
      by_contra h
      refine hce ?_
      simp only [hIntegral]
      have h0 : Φ ce.1 ce.2 F = 0 := funext fun u => by simp [Φ, hS ce h]
      simp [h0]
  have hlim : Tendsto (fun h => ∑ ce ∈ S,
      ς * ((∫ u, Φ ce.1 ce.2 (seamIntegrand G L h) u : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (∑ ce ∈ S, ς * ((∫ u, Φ ce.1 ce.2 F₀ u : ℝ) : ℂ))) :=
    tendsto_finsetSum _ fun ce _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (hlocal ce.1 ce.2).2.2).const_mul ς
  rw [hsum F₀ hF₀]
  exact hlim.congr' (hint.mono fun h hh =>
    (hsum (seamIntegrand G L h) (hscale (seamIntegrand G L h) ς hh)).symm)

end QuantisationTheory.BVBFV.ClusterLimit

end
