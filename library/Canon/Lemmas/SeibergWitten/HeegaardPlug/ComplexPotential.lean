/-
The potential of a holomorphic disc is complex linear.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts

/-!
# The potential of a disc is complex linear

In a complex linear frame along a holomorphic disc the linearised equation is the standard one up to
a potential. The complex structure of the symmetric product is integrable, so the linearised
equation and this potential commute with the multiplication by `i`.

## Main results

* `SeibergWitten.HeegaardPlug.gaugePotential_smul_I`: the potential on the strip.
* `SeibergWitten.HeegaardPlug.IsDiscFrame.bounded_smul_I`: **the potential on the wide strip**.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin g → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin g → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin g → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : StripSections g p} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- **The potential is complex linear** inside of the strip. -/
theorem gaugePotential_smul_I (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath X) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : ContDiffOn ℝ ∞ G strip)
    (hGu : ∀ q ∈ strip, Function.Bijective (G q))
    (hGI : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) =
      I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v)) {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (v : Fin g → ℂ) :
    gaugePotential (Transverse.chartRep Φ (complexStructurePath X) (CR.rep ξ)) G q (I • v) =
      I • gaugePotential (Transverse.chartRep Φ (complexStructurePath X) (CR.rep ξ)) G q v := by
  have hnh : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq) fun b hb =>
    ⟨Ioo_subset_Icc_self hb.1, mem_univ _⟩
  have hqs := mem_of_mem_nhds hnh
  have hV (a : ℝ × ℝ) (ha : a ∈ strip) : (a, CR.rep ξ a) ∈ V := h.subset_source ⟨ha, hξ.mem_ball a⟩
  have hJ := isAlmostComplexPath_complexStructurePath (d := g) (X := X)
  obtain ⟨-, hsm, -, heq⟩ := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn
    h.isInvertible h.contMDiffOn_inverse h.right_inv hhol fun q hq => (hξ.eq_inverse h hq).1
  have hev : CR.rep ξ =ᶠ[𝓝 q] fun a => Ψ (a, stripForm u a) :=
    eventually_of_mem hnh fun a ha => (hξ.eq_inverse h ha).2.symm
  have hξd : DifferentiableAt ℝ (CR.rep ξ) q :=
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).congr_of_eventuallyEq hev).differentiableAt
      (by simp)
  -- a chart of the manifold
  set e := chartAt (Fin g → ℂ) (Φ (q, CR.rep ξ q))
  have hO : V ∩ Φ ⁻¹' e.source ∈ 𝓝 (q, CR.rep ξ q) :=
    (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source e.open_source).mem_nhds
      ⟨hV q hqs, mem_chart_source _ _⟩
  have hHd : ContDiffAt ℝ ∞ (e ∘ Φ) (q, CR.rep ξ q) :=
    (((contMDiffOn_chart (I := 𝓘(ℝ, Fin g → ℂ)) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds (mem_of_mem_nhds hO).2)).comp (q, CR.rep ξ q)
        (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds (mem_of_mem_nhds hO).1))).contDiffAt
  let L : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := (I • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
  let E (a : ℝ × ℝ) (w : Fin g → ℂ) : Fin g → ℂ := fderiv ℝ (e ∘ Φ) (a, CR.rep ξ a) (0, w)
  have hE (a : ℝ × ℝ) (ha : (a, CR.rep ξ a) ∈ V ∩ Φ ⁻¹' e.source) (w : Fin g → ℂ) : E a w =
      mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) e (Φ (a, CR.rep ξ a))
        (GLUB.fibreDeriv Φ (a, CR.rep ξ a) w) :=
    GLUB.fderiv_extChartAt_comp ((h.contMDiffOn.contMDiffAt
      (h.isOpen_source.mem_nhds ha.1)).mdifferentiableAt (by simp)) ha.2 (0, w)
  have hΦI (a : ℝ × ℝ) (ha : (a, CR.rep ξ a) ∈ V ∩ Φ ⁻¹' e.source) (has : a ∈ strip)
      (w : Fin g → ℂ) : E a (G a (I • w)) = L (E a (G a w)) := by
    rw [hE a ha, hE a ha, hGI a has]
    exact ModuliTransport.mfderiv_real_smul_I
      (mdifferentiableAt_atlas (chart_mem_atlas _ _) ha.2) _
  have hAB := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
  have hV' : V ∩ {a : (ℝ × ℝ) × (Fin g → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, CR.rep ξ q) :=
    inter_mem (mem_of_superset hO inter_subset_left)
      ((continuous_fst.comp continuous_fst).continuousAt (Icc_mem_nhds hq.1.1 hq.1.2))
  have hid : ∀ᶠ v in 𝓝 (CR.rep ξ q), _ ∧ _ := ((show ContinuousAt (fun v : Fin g → ℂ => (q, v))
      (CR.rep ξ q) by fun_prop).eventually hO).mono fun v hv =>
    fibreDeriv_chartA_smulI (Φ := Φ) (q := (q, v)) (e := e)
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv.1)).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas (chart_mem_atlas _ _) hv.2) (h.isInvertible _ hv.1)
  -- the linearised equation at the vectors of the frame
  have key (v : Fin g → ℂ) : fderiv ℝ (fun a => E a (G a v)) q (1, 0) +
      L (fderiv ℝ (fun a => E a (G a v)) q (0, 1)) = E q (G q (gaugePotential
        (Transverse.chartRep Φ (complexStructurePath X) (CR.rep ξ)) G q v)) := by
    have h1 := linearExpr_frame hG hGu hGI (fun p hp => h.isInvertible _ (hV p hp))
      (contDiff_const (c := v)) hnh
    simp only [fderiv_const_apply, zero_apply, smul_zero, zero_add] at h1
    rw [← h1]
    exact dbar_fderiv_comp (hHd.of_le ENat.LEInfty.out) (hid.mono fun v hv => hv.1)
      (hid.mono fun v hv => hv.2)
      (((hAB.1.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop))
      (((hAB.2.contDiffAt hV').differentiableAt (by simp)).comp _ (by fun_prop)) hξd
      (((hG.contDiffAt hnh).differentiableAt (by simp)).clm_apply (differentiableAt_const v)) (by
        rw [hev.fderiv_eq, hev.eq_of_nhds]
        exact heq q hq.1)
  have hEI : (fun a => E a (G a (I • v))) =ᶠ[𝓝 q] fun a => L (E a (G a v)) := by
    filter_upwards [(continuousAt_id.prodMk hξd.continuousAt).eventually hO, hnh] with a ha has
    exact hΦI a ha has v
  have hEd : DifferentiableAt ℝ (fun a => E a (G a v)) q :=
    (((hHd.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).comp q
      (differentiableAt_id.prodMk hξd)).clm_apply ((differentiableAt_const (0 : ℝ × ℝ)).prodMk
        (((hG.contDiffAt hnh).differentiableAt (by simp)).clm_apply (differentiableAt_const v)))
  have h1 := key (I • v)
  rw [((L.hasFDerivAt.comp q hEd.hasFDerivAt).congr_of_eventuallyEq hEI).fderiv] at h1
  have h2 := congrArg L (key v)
  rw [map_add] at h2
  have h3 := h1.symm.trans h2
  rw [← hΦI q (mem_of_mem_nhds hO) hqs, hE q (mem_of_mem_nhds hO), hE q (mem_of_mem_nhds hO)] at h3
  exact (hGu q hqs).1 ((h.isInvertible _ (hV q hqs)).bijective.1
    ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin g → ℂ)) (x := Φ (q, CR.rep ξ q))
      (y := Φ (q, CR.rep ξ q)) (mem_extChartAt_source _)).bijective.1 h3))

/-- **The potential on the wide strip is complex linear**, as a bounded function. -/
theorem IsDiscFrame.bounded_smul_I {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin g → Circle → S} {s : S}
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} {D : RegularDisc p a b s x y u n} (hG : IsDiscFrame D.chart D.curve G) {m k : ℝ}
    (hm : m ≤ 0) (hk : 1 - m ≤ k)
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hQ : ∀ q ∈ strip, Q q =
      widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G m k
        (q.1 + q.2 * I)) {q : ℝ × ℝ} (hq : q ∈ strip) (v : EuclideanSpace ℂ (Fin g)) :
    Q q (I • v) = I • Q q v := by
  have h1 : strip ⊆ closure openStrip := by
    rw [strip, openStrip, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
  refine closure_minimal (t := {q | Q q (I • v) = I • Q q v}) (fun q hq => ?_)
    (isClosed_eq (by fun_prop) (by fun_prop)) (h1 hq)
  have hk0 : 0 < k := by linarith
  have h2 : (((q.1 + q.2 * I : ℂ).re - m) / k, (q.1 + q.2 * I : ℂ).im / k) ∈ openStrip := by
    refine ⟨⟨div_pos ?_ hk0, (div_lt_one hk0).2 ?_⟩, mem_univ _⟩ <;> simp <;>
      linarith [hq.1.1, hq.1.2]
  have h3 := gaugePotential_smul_I D.isDiscChart D.isHolomorphicDisk D.isSectionOf hG.contDiffOn
    hG.bijective hG.fibreDeriv_smul h2 (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin g => ℂ) v)
  rw [mem_ofPred_eq, hQ q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
  refine (congrArg (fun w => (-(I / k)) • (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin g => ℂ).symm w) h3).trans (smul_comm (-(I / k)) I _)

end SeibergWitten.HeegaardPlug
