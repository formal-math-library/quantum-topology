/-
The limit near a configuration at a seam from the flat parts of the factors.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CentredFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChartTransfer
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamStrata
import Mathlib.Topology.TietzeExtension

/-!
# The limit near a configuration

Near a configuration the weighted coefficient of a product of factors depending on a width is,
in coordinates at a seam, a function cut off by the image of the coordinates times the forms of
the factors.  When these extend to families with flat parts at every stratum met there, and each
block has few loops, the coefficient is integrable near the configuration and its integrals tend
to those of the coefficient off the seam.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_limit_nhds_of_seamParts`
-/

open MeasureTheory Module Filter Set Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m : ℕ}

variable {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}

/-- **The limit near a configuration from seam parts.** -/
theorem exists_limit_nhds_of_seamParts (hW : IsSeamHeight P seam W t)
    (K : SeamCentring P seam W t c e s) {u₀ : ConfigurationVector (n + 1) k m}
    (hs : IsCompact s) (hsA : s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀) (hu₀ : u₀ ∈ s)
    (G : GaugeData (n + 1) P.M P.N) (hincl : G.incl = P.incl) (L : List (SeamFactor P k m))
    (ends : Fin L.length → Fin k × Fin k) {f : ℝ → ConfigurationVector (n + 1) k m → ℝ}
    {f₀ φ : ConfigurationVector (n + 1) k m → ℝ}
    (hfA : ∀ h, support (f h) ⊆ {u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))})
    (hf₀A : support f₀ ⊆ {u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}) (hφ : ContinuousOn φ s)
    (hf : ∀ᶠ h in 𝓝[>] 0, ∀ u ∈ s, f h u = φ u * wedgeValue (L.map fun j =>
      (⟨(j.atWidth h).degree, (j.atWidth h).value G (bulkPoints P c u) (boundaryPoints P e u)⟩ :
        HomForm (ConfigurationVector (n + 1) k m)))
      (configurationFrame c (bulkPoints P c u) e (boundaryPoints P e u)))
    (hint : ∀ᶠ h in 𝓝[>] 0, IntegrableOn (f h) s)
    (hoff : ∀ u ∈ s, (∀ v, bulkPoints P c u v ∉ seam) →
      ∃ O ∈ 𝓝 u, ∀ᶠ h in 𝓝[>] 0, EqOn (f h) f₀ (O ∩ s))
    (η : ∀ i : Fin L.length, ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin L[i].degree]→L[ℝ] ℝ)
    (hη : ∀ᶠ h in 𝓝[>] 0, ∀ i : Fin L.length, ∀ w ∈ K.coords '' s,
      ∀ x : Fin L[i].degree → ConfigurationVector (n + 1) k m,
      η i h w (fun l => (x l, 0)) = K.factorForm h w L[i] x)
    (hparts : ∀ z ∈ K.coords '' s, (seamSet (coordsHeight n) z).Nonempty →
      HasSeamParts (fun v => K.base (Sum.inl v)) z (K.coords '' s) (List.finRange L.length)
        (fun i => L[i].degree) ends η) :
    ∃ O, IsOpen O ∧ u₀ ∈ O ∧ (∀ᶠ h in 𝓝[>] 0, IntegrableOn (f h) O) ∧ IntegrableOn f₀ O ∧
      IsLimitOn volume f f₀ O := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n + 1) (k := k) (m := m)
  set μ : Measure (ConfigurationVector (n + 1) k m) := volume
  set T := K.coords '' s
  have hTc : IsCompact T := hs.image_of_continuousOn K.continuousOn_coords
  have hTm : MeasurableSet T := hTc.isClosed.measurableSet
  set b := configurationBasis (n + 1) k m
  set cls := fun v => K.base (Sum.inl v)
  have he : coordsHeight n (EuclideanSpace.single 0 1) = 1 := coordsHeight_single n
  -- the scalar
  have hsgn : ContinuousOn
      (fun w => φ (K.coordsInv w) * ((K.coordsDeriv (K.coordsInv w)).det /
        |(K.coordsDeriv (K.coordsInv w)).det|)) T := by
    have hd : ContinuousOn (fun u => (K.coordsDeriv u).det) s :=
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ)
        (E := ConfigurationVector (n + 1) k m)).comp_continuousOn K.continuousOn_coordsDeriv
    have hmap : MapsTo K.coordsInv T s := by
      rintro _ ⟨u, hu, rfl⟩
      rwa [K.coordsInv_coords hu]
    exact (hφ.mul (hd.div hd.abs fun u hu => abs_ne_zero.2 (K.det_coordsDeriv_ne_zero hu))).comp
      (K.continuousOn_coordsInv hs) hmap
  obtain ⟨φ₁, hφ₁⟩ := ContinuousMap.exists_restrict_eq hTc.isClosed
    (⟨_, hsgn.domRestrict⟩ : C(T, ℝ))
  have hφ₁u : ∀ u ∈ s, |(K.coordsDeriv u).det| * φ₁ (K.coords u) =
      φ u * (K.coordsDeriv u).det := fun u hu => by
    have h : φ₁ (K.coords u) = φ u * ((K.coordsDeriv u).det / |(K.coordsDeriv u).det|) := by
      have h := congrArg (fun g : C(T, ℝ) => g ⟨_, mem_image_of_mem _ hu⟩) hφ₁
      simpa [K.coordsInv_coords hu] using h
    rw [h, mul_left_comm, mul_div_cancel₀ _ (abs_ne_zero.2 (K.det_coordsDeriv_ne_zero hu))]
  -- the factors
  let q : Option (Fin L.length) → ℕ := fun i => i.elim 0 fun j => L[j].degree
  let η' := cutFamilies T φ₁ η
  set L' : List (Option (Fin L.length)) := none :: (List.finRange L.length).map some
  have hzero : ∀ h w, w ∉ T → factorValue L' q η' b h w = 0 := fun h w hw =>
    factorValue_cutFamilies_eq_zero b _ hw
  have hmain : ∀ᶠ h in 𝓝[>] 0, ∀ u ∈ s,
      |(K.coordsDeriv u).det| * factorValue L' q η' b h (K.coords u) = f h u := by
    filter_upwards [hf, hη] with h hh hηh u hu
    have hw : K.coords u ∈ T := mem_image_of_mem _ hu
    rw [hh u hu, SeamCentring.wedgeValue_coords G hincl hu h L, ← mul_assoc (φ u), ← hφ₁u u hu]
    simp only [L', η', q]
    rw [factorValue_cutFamilies, indicator_of_mem hw, mul_assoc]
    congr 2
    simp only [factorValue]
    have hL : L = (List.finRange L.length).map fun i : Fin L.length => L[i] :=
      (List.map_getElem_finRange L).symm
    conv_rhs => rw [hL, List.map_map]
    refine wedgeValue_map_congr (List.finRange L.length) (fun i => L[i].degree)
      (fun i => T.indicator (fun _ => (1 : ℝ)) (K.coords u) • η i h (K.coords u))
      (fun i => K.factorForm h (K.coords u) L[i])
      (fun x : ConfigurationVector (n + 1) k m =>
        ((x, 0) : ConfigurationVector (n + 1) k m × ℝ)) id (fun i _ x => ?_) b
    simp only [indicator_of_mem hw, one_smul]
    exact hηh i _ hw x
  have hsupp : ∀ h, support (factorValue L' q η' b h) ⊆ T := fun h =>
    support_subset_iff'.2 (hzero h)
  -- integrability of the coefficient at one width
  have hintT : ∀ᶠ h in 𝓝[>] 0, Integrable (factorValue L' q η' b h) μ := by
    filter_upwards [hmain, hint] with h hh hi
    refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs.measurableSet
      (fun u hu => K.hasFDerivWithinAt_coords hu) K.injOn_coords _).2 ?_
      ).integrable_of_forall_notMem_eq_zero (hzero h)
    exact hi.congr_fun (fun u hu => (hh u hu).symm) hs.measurableSet
  set g₀ : (ConfigurationVector (n + 1) k m) → ℝ := T.indicator fun w =>
    f₀ (K.coordsInv w) / |(K.coordsDeriv (K.coordsInv w)).det|
  have hg₀ : ∀ u ∈ s, |(K.coordsDeriv u).det| * g₀ (K.coords u) = f₀ u := fun u hu => by
    simp only [g₀, T, indicator_of_mem (mem_image_of_mem K.coords hu), K.coordsInv_coords hu]
    exact mul_div_cancel₀ _ (abs_ne_zero.2 (K.det_coordsDeriv_ne_zero hu))
  obtain ⟨U, hU, hu₀U, hUseam, hUinv⟩ := K.exists_region hs hsA hu₀
  refine exists_limit_nhds μ (n := n + 1) (b := b) he cls (L := L') (q := q) (η := η') (g₀ := g₀)
    hfA hf₀A hs hsA hu₀ (fun u hu => K.hasFDerivWithinAt_coords hu) K.injOn_coords hmain hg₀
    (Eventually.of_forall hsupp) support_indicator_subset hU hu₀U
    (hintT.mono fun h hh => hh.aestronglyMeasurable) (fun z _ hz => ?_) fun z hz hzs => ?_
  · -- off the seam
    by_cases hzT : z ∈ T
    swap
    · refine ⟨Tᶜ, hTc.isClosed.isOpen_compl.mem_nhds hzT, ?_, Eventually.of_forall fun h w hw => ?_⟩
      · exact integrableOn_zero.congr_fun (fun w hw => (indicator_of_notMem hw _).symm)
          hTm.compl
      · rw [hzero h w hw, show g₀ w = 0 from indicator_of_notMem hw _]
    obtain ⟨u, hu, rfl⟩ := hzT
    have hu' : ∀ v, bulkPoints P c u v ∉ seam := fun v hv => by
      have h1 := (K.coords_zero_iff hW hu v).2 hv
      exact Finset.notMem_empty v (hz ▸ mem_seamSet.2 h1)
    obtain ⟨O, hO, heq⟩ := hoff u hu hu'
    obtain ⟨O', hO'O, hO'o, huO'⟩ := _root_.mem_nhds_iff.1 hO
    set B := K.coords '' (s \ O')
    have hB : IsClosed B := ((IsCompact.diff hs hO'o).image_of_continuousOn
      (K.continuousOn_coords.mono sdiff_subset)).isClosed
    have huB : K.coords u ∉ B := fun ⟨u', hu', hcu⟩ =>
      hu'.2 (K.injOn_coords hu'.1 hu hcu ▸ huO')
    have hkey : ∀ h, (∀ u ∈ s, |(K.coordsDeriv u).det| * factorValue L' q η' b h (K.coords u) =
        f h u) → EqOn (f h) f₀ (O ∩ s) → EqOn (factorValue L' q η' b h) g₀ Bᶜ :=
      fun h hh he' w hw => by
      by_cases hwT : w ∈ T
      · obtain ⟨u', hu', rfl⟩ := hwT
        have h1 : u' ∈ O' := by_contra fun hn => hw ⟨u', ⟨hu', hn⟩, rfl⟩
        refine mul_left_cancel₀ (abs_ne_zero.2 (K.det_coordsDeriv_ne_zero hu')) ?_
        rw [hh u' hu', hg₀ u' hu', he' ⟨hO'O h1, hu'⟩]
      · rw [hzero h w hwT, show g₀ w = 0 from indicator_of_notMem hwT _]
    refine ⟨Bᶜ, hB.isOpen_compl.mem_nhds huB, ?_, ?_⟩
    · obtain ⟨h, h1, h2, h3⟩ := (hmain.and (heq.and hintT)).exists
      exact h3.integrableOn.congr_fun (hkey h h1 h2) hB.isOpen_compl.measurableSet
    · filter_upwards [hmain, heq] with h h1 h2 using hkey h h1 h2
  -- at the seam
  refine hasFlatLimit_cutFamilies hzs b hTc φ₁.continuous hU hz (fun x hx y hy hxy => ?_)
    (List.nodup_finRange L.length) ends fun hzT => hparts z hzT hzs
  obtain ⟨hy2, hy1⟩ := eq_of_stratumRel_eq hy
  have heq1 : ∀ v, K.base (Sum.inl v) ∉ seam → (x + y).1 v = x.1 v := fun v hv => by
    have hv' : v ∉ seamSet (coordsHeight n) z := fun h =>
      hv (hUseam z hz v (mem_seamSet.1 h))
    simp [hy1 v hv']
  exact ⟨hUinv _ hxy _ hx (by simp [hy2]) heq1,
    hUinv _ hx _ hxy (by simp [hy2]) fun v hv => (heq1 v hv).symm⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
