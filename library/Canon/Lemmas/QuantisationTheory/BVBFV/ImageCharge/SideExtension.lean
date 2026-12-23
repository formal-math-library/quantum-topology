/-
Forms on pairs of a piece extended across the seam.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.BoundaryKernel.Basic
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Forms on pairs of a piece extended across a seam

A map of manifolds with boundary with bijective differentials has near each point a chart of the
source, extended across the wall, as a left inverse.  So a smooth form on the
pairs of the source is near the image of a pair of equal points the pull-back of a smooth form,
and by a partition of unity it is so near the image of a compact family of such pairs.

## Main results

* `QuantisationTheory.BVBFV.exists_chartLeftInverse`: the left inverse.
* `QuantisationTheory.BVBFV.exists_sideExtension`: the extension of a form on pairs.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {Q P : PolarisedManifold n} {f : Q.M → P.M}

/-- **A chart as left inverse.**  Where a map has bijective differential, a chart of the source,
extended across the wall, factors through it. -/
theorem exists_chartLeftInverse (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {a : Q.M}
    (hfd : Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a)) :
    ∃ (V : Set P.M) (g : P.M → PointVector n), IsOpen V ∧ f a ∈ V ∧
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ∞ g V ∧
      ∀ᶠ y in 𝓝 a, f y ∈ V ∧ g (f y) = extChartAt (𝓡∂ (n + 1)) a y := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I a
  set κ := extChartAt I (f a)
  set u₀ := e a
  set φ : PointVector n → PointVector n := κ ∘ f ∘ e.symm
  have hrange : range I = {b : PointVector n | 0 ≤ b 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have hD : e.target ∩ e.symm ⁻¹' (f ⁻¹' κ.source) ∈ 𝓝[range I] u₀ := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin a) (mem_nhdsWithin_of_mem_nhds ?_)
    refine (continuousAt_extChartAt_symm a).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hf.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (f a))
  obtain ⟨U, hU, huU, hUD⟩ := mem_nhdsWithin.1 hD
  have hφ : ContDiffOn ℝ ∞ φ (U ∩ {b | 0 ≤ b 0}) := by
    rw [← hrange]
    refine ((contMDiff_iff.1 hf).2 a (f a)).mono fun b hb => ?_
    exact ⟨(hUD hb).1, (hUD hb).2⟩
  obtain ⟨g₀, O₁, hO₁, huO₁, hg₀, hg₀e⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ)
      (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := φ) (x := u₀) hφ
      (hU.mem_nhds huU)
  -- the differential of the extension
  have hat := hg₀.contDiffAt (hO₁.mem_nhds huO₁)
  have hgd := (hat.differentiableAt (by simp)).hasFDerivAt
  have hev : φ =ᶠ[𝓝[range I] u₀] g₀ := by
    filter_upwards [nhdsWithin_le_nhds (hO₁.mem_nhds huO₁), self_mem_nhdsWithin] with b hb hbr
    rw [hrange] at hbr
    exact (hg₀e b hb hbr).symm
  have hd : mfderiv I I f a = fderiv ℝ g₀ u₀ := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    show fderivWithin ℝ φ (range I) u₀ = _
    rw [hev.fderivWithin_eq_of_mem (mem_range_self _)]
    exact hgd.hasFDerivWithinAt.fderivWithin (I.uniqueDiffOn u₀ (mem_range_self _))
  have hgi : Injective (fderiv ℝ g₀ u₀) := hd ▸ hfd.1
  set A : PointVector n ≃L[ℝ] PointVector n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g₀ u₀).toLinearMap hgi).toContinuousLinearEquiv
  have hA : HasFDerivAt g₀ (A : PointVector n →L[ℝ] PointVector n) u₀ :=
    hgd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  set Ξ := hat.toOpenPartialHomeomorph g₀ hA (by simp)
  have hΞ : ⇑Ξ = g₀ := hat.toOpenPartialHomeomorph_coe hA (by simp)
  have huΞ : u₀ ∈ Ξ.source := hat.mem_toOpenPartialHomeomorph_source hA (by simp)
  -- where the inverse is smooth
  set R : Set (PointVector n) := Ξ.source ∩ (O₁ ∩ fderiv ℝ g₀ ⁻¹'
    range ((↑) : (PointVector n ≃L[ℝ] PointVector n) → PointVector n →L[ℝ] PointVector n))
  have hR : IsOpen R := Ξ.open_source.inter
    ((hg₀.continuousOn_fderiv_of_isOpen hO₁ (by simp)).isOpen_inter_preimage hO₁
      ContinuousLinearEquiv.isOpen)
  have huR : u₀ ∈ R := ⟨huΞ, huO₁, ⟨A, hA.fderiv.symm⟩⟩
  have hΞR : IsOpen (Ξ '' R) := Ξ.isOpen_image_of_subset_source hR inter_subset_left
  have hsymm : ContDiffOn ℝ ∞ Ξ.symm (Ξ '' R) := by
    rintro _ ⟨b, ⟨hbs, hbO, B, hB⟩, rfl⟩
    refine (Ξ.contDiffAt_symm (Ξ.map_source hbs) (f₀' := B) ?_ ?_).contDiffWithinAt
    · rw [Ξ.left_inv hbs, hΞ, hB]
      exact ((hg₀.contDiffAt (hO₁.mem_nhds hbO)).differentiableAt (by simp)).hasFDerivAt
    · rw [Ξ.left_inv hbs, hΞ]
      exact hg₀.contDiffAt (hO₁.mem_nhds hbO)
  have hφu : φ u₀ = κ (f a) := by simp [φ, u₀, e]
  have hu₀r : (0 : ℝ) ≤ u₀ 0 := by
    have : u₀ ∈ range I := mem_range_self _
    rwa [hrange] at this
  refine ⟨κ.source ∩ κ ⁻¹' (Ξ '' R), Ξ.symm ∘ κ, isOpen_extChartAt_preimage' (f a) hΞR, ?_, ?_,
    ?_⟩
  · exact ⟨mem_extChartAt_source (f a), u₀, huR, by rw [hΞ, hg₀e u₀ huO₁ hu₀r, hφu]⟩
  · exact hsymm.contMDiffOn.comp
      ((contMDiffOn_extChartAt (x := f a)).mono fun x hx => by
        rw [← extChartAt_source (I := I)]; exact hx.1) fun x hx => hx.2
  · have h1 : ∀ᶠ y in 𝓝 a, e y ∈ R ∩ O₁ ∧ y ∈ e.source ∧ f y ∈ κ.source := by
      filter_upwards [(continuousAt_extChartAt a).preimage_mem_nhds
        ((hR.inter hO₁).mem_nhds ⟨huR, huO₁⟩), extChartAt_source_mem_nhds (I := I) a,
        hf.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := I) (f a))] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [h1] with y ⟨⟨hyR, hyO⟩, hys, hyκ⟩
    have he : Ξ (e y) = κ (f y) := by
      have h0 : e y ∈ range I := mem_range_self _
      rw [hrange] at h0
      rw [hΞ, hg₀e _ hyO h0]
      exact congrArg (fun z => κ (f z)) (e.left_inv hys)
    refine ⟨⟨hyκ, e y, hyR, he⟩, ?_⟩
    show Ξ.symm (κ (f y)) = e y
    rw [← he, Ξ.left_inv hyR.1]

/-- A smooth function on the product of two half-spaces extends near each point. -/
theorem exists_contDiffOn_quadrant_nhds {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U : Set (PointVector n × PointVector n)} (hU : IsOpen U)
    {h : PointVector n × PointVector n → W}
    (hh : ContDiffOn ℝ ∞ h (U ∩ {z | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0}))
    {z₀ : PointVector n × PointVector n} (hz₀ : z₀ ∈ U) :
    ∃ (V : Set (PointVector n × PointVector n)) (g : PointVector n × PointVector n → W),
      IsOpen V ∧ z₀ ∈ V ∧ ContDiff ℝ ∞ g ∧ EqOn g h (V ∩ {z | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0}) := by
  set L : (Fin 2 → ℝ) × (SeamVector n × SeamVector n) → PointVector n × PointVector n := fun p =>
    (polarPoint (p.1 0) p.2.1, polarPoint (p.1 1) p.2.2)
  set L' : PointVector n × PointVector n → (Fin 2 → ℝ) × (SeamVector n × SeamVector n) := fun z =>
    (![z.1 0, z.2 0], (horizontal z.1, horizontal z.2))
  have hL : ContDiff ℝ ∞ L := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × SeamVector n => polarPoint p.1 p.2 :=
      (contDiff_fst.smul contDiff_const).add (seamInclusion.contDiff.comp contDiff_snd)
    exact (h1.comp (((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk
      (h1.comp (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hL' : ContDiff ℝ ∞ L' := by
    have h0 : ContDiff ℝ ∞ fun x : PointVector n => x 0 :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).contDiff
    refine (contDiff_pi.2 fun i => ?_).prodMk
      ((horizontal.contDiff.comp contDiff_fst).prodMk (horizontal.contDiff.comp contDiff_snd))
    fin_cases i
    · exact h0.comp contDiff_fst
    · exact h0.comp contDiff_snd
  have hLL : ∀ z, L (L' z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;>
      · ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [L, L', SeamRegularisation.polarPoint]
  obtain ⟨V, g, hV, hzV, -, hg, -, hgh⟩ := exists_contDiff_eqOn_orthant_nhds
    (hU.preimage hL.continuous) (f := h ∘ L) (hh.comp hL.contDiffOn fun p hp => ⟨hp.1, by
      simpa [L] using And.intro (hp.2 0) (hp.2 1)⟩) (x₀ := L' z₀)
    (by rw [mem_preimage, hLL]; exact hz₀)
  refine ⟨L' ⁻¹' V, g ∘ L', hV.preimage hL'.continuous, hzV, hg.comp hL', fun z hz => ?_⟩
  refine (hgh (x := L' z) ⟨hz.1, fun i => ?_⟩).trans (congrArg h (hLL z))
  fin_cases i
  · simpa [L'] using hz.2.1
  · simpa [L'] using hz.2.2

/-- A form on pairs extends across the seam near the image of a pair of equal points. -/
theorem exists_sideExtension_nhds (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {a : Q.M}
    (hfd : Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f a)) {k : ℕ} {γ : Q.PairForm k}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) :
    ∃ (Ω : Set (P.M × P.M)) (E : P.PairForm k), IsOpen Ω ∧ (f a, f a) ∈ Ω ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) Ω E ∧
      ∀ᶠ q in 𝓝 (a, a),
        Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f) E q = γ q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨V, g, hV, haV, hg, hgf⟩ := exists_chartLeftInverse hf hfd
  set c : Q.M × Q.M := (a, a)
  set h := Manifold.formInChartB II c γ
  have hrange : range II = {z : PointVector n × PointVector n | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0} := by
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
    rfl
  obtain ⟨U, hU, hcU, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := II) c)
  obtain ⟨T, ĝ, hT, hcT, hĝ, hĝh⟩ := exists_contDiffOn_quadrant_nhds hU
    (h := h) ((hγ c).mono (hrange ▸ hUt)) hcU
  set G : P.M × P.M → PointVector n × PointVector n := fun q => (g q.1, g q.2)
  set Γ₀ : (z : PointVector n × PointVector n) →
      TangentSpace 𝓘(ℝ, PointVector n × PointVector n) z [⋀^Fin k]→L[ℝ] ℝ := fun z => ĝ z
  have hG : ∀ q ∈ V ×ˢ V, ContMDiffAt II 𝓘(ℝ, PointVector n × PointVector n) ∞ G q := fun q hq =>
    (((hg.contMDiffAt (hV.mem_nhds hq.1)).comp q contMDiffAt_fst)).prodMk_space
      ((hg.contMDiffAt (hV.mem_nhds hq.2)).comp q contMDiffAt_snd)
  refine ⟨V ×ˢ V, Manifold.pullback II 𝓘(ℝ, PointVector n × PointVector n) G Γ₀, hV.prod hV,
    ⟨haV, haV⟩, fun q hq => Manifold.contDiffWithinAt_formInChart_pullback
      (eventually_of_mem ((hV.prod hV).mem_nhds hq) fun q' hq' => hG q' hq') ?_, ?_⟩
  · exact (hĝ.contDiffWithinAt).congr
      (Manifold.LocalCohomology.eqOn_formInChartB_modelSpace
        (I := 𝓘(ℝ, PointVector n × PointVector n)) ĝ (G q))
      (Manifold.LocalCohomology.eqOn_formInChartB_modelSpace
        (I := 𝓘(ℝ, PointVector n × PointVector n)) ĝ (G q) (mem_range_self _))
  have h1 := (continuousAt_fst (p := c)).eventually (eventually_eventually_nhds.2 hgf)
  have h2 := (continuousAt_snd (p := c)).eventually (eventually_eventually_nhds.2 hgf)
  filter_upwards [h1, h2, extChartAt_source_mem_nhds (I := II) c,
    (continuousAt_extChartAt (I := II) c).preimage_mem_nhds (hT.mem_nhds hcT)] with q hq1 hq2 hs ht
  have hev : G ∘ Prod.map f f =ᶠ[𝓝 q] extChartAt II c := by
    filter_upwards [(continuousAt_fst (p := q)).eventually hq1,
      (continuousAt_snd (p := q)).eventually hq2] with q' h1' h2'
    rw [extChartAt_prod]
    exact Prod.ext h1'.2 h2'.2
  rw [← Manifold.BoundaryKernel.pullback_comp_apply
    ((hG (Prod.map f f q) ⟨hq1.self_of_nhds.1, hq2.self_of_nhds.1⟩).mdifferentiableAt (by simp))
    ((hf.prodMap hf).mdifferentiableAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, hev.mfderiv_eq, hev.self_of_nhds]
  have hzr : extChartAt II c q ∈ range II := mem_range_self _
  have hcs : q ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) (EuclideanHalfSpace (n + 1)))
      c).source := by
    rwa [← extChartAt_source (I := II)]
  show ĝ (extChartAt II c q) (fun i => mfderiv II 𝓘(ℝ, _) (extChartAt II c) q (v i)) = _
  rw [hĝh ⟨ht, hrange ▸ hzr⟩, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hcs]
  show γ ((extChartAt II c).symm (extChartAt II c q)) (fun i => tangentCoordChange II c
    ((extChartAt II c).symm (extChartAt II c q)) ((extChartAt II c).symm (extChartAt II c q))
      (tangentCoordChange II q c q (v i))) = _
  rw [(extChartAt II c).left_inv hs]
  refine congrArg (γ q) (funext fun i => ?_)
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hs⟩, mem_extChartAt_source q⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source q))

/-- **A form on pairs of a piece extended across a seam.**  If only `a s` lies over each `f (a s)`,
a smooth form on pairs is over an open set of pairs around all `(f (a s), f (a s))` the pull-back
of a smooth form. -/
theorem exists_sideExtension {S : Type*} [TopologicalSpace S] [CompactSpace S] {a : S → Q.M}
    (ha : Continuous a) (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hfd : ∀ s, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (a s)))
    (hfib : ∀ s x, f x = f (a s) → x = a s) {k : ℕ} {γ : Q.PairForm k}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) :
    ∃ (O : Set (P.M × P.M)) (E : P.PairForm k), IsOpen O ∧ (∀ s, (f (a s), f (a s)) ∈ O) ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O E ∧
      ∀ q, Prod.map f f q ∈ O →
        Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f) E q = γ q := by
  classical
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  choose Ω E hΩ hmem hE hEγ using fun s => exists_sideExtension_nhds hf (hfd s) hγ
  have hproper : IsClosedMap (Prod.map f f) := (hf.continuous.prodMap hf.continuous).isClosedMap
  have hgood : ∀ s, ∀ᶠ p in 𝓝 (f (a s), f (a s)), ∀ q, Prod.map f f q = p →
      Manifold.pullback II II (Prod.map f f) (E s) q = γ q := fun s => by
    have := hproper.eventually_nhds_fiber (f (a s), f (a s))
      (p := fun q => Manifold.pullback II II (Prod.map f f) (E s) q = γ q) fun q hq => ?_
    · filter_upwards [this] with p hp q hq
      exact hp q hq
    · obtain ⟨h1, h2⟩ : f q.1 = f (a s) ∧ f q.2 = f (a s) :=
        ⟨congrArg Prod.fst (show (f q.1, f q.2) = (f (a s), f (a s)) from hq),
          congrArg Prod.snd (show (f q.1, f q.2) = (f (a s), f (a s)) from hq)⟩
      obtain rfl : q = (a s, a s) := Prod.ext (hfib s _ h1) (hfib s _ h2)
      exact hEγ s
  choose Ω' hΩ'sub hΩ' hmem' using fun s =>
    mem_nhds_iff.1 (inter_mem ((hΩ s).mem_nhds (hmem s)) (hgood s))
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun s => (fun u => (f (a u), f (a u))) ⁻¹' Ω' s)
    (fun s => (hΩ' s).preimage (((hf.continuous.comp ha)).prodMk (hf.continuous.comp ha)))
    fun s _ => mem_iUnion.2 ⟨s, hmem' s⟩
  set K := range fun u => (f (a u), f (a u))
  have hK : IsCompact K := isCompact_range ((hf.continuous.comp ha).prodMk (hf.continuous.comp ha))
  have hKU : K ⊆ ⋃ s : F, Ω' s := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, hs, hu⟩ := mem_iUnion₂.1 (hF (mem_univ u))
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hu⟩
  have : LocallyCompactSpace (EuclideanHalfSpace (n + 1)) := (𝓡∂ (n + 1)).locallyCompactSpace
  obtain ⟨K', hK', hKK', hK'U⟩ :=
    exists_compact_between hK (isOpen_iUnion fun s : F => hΩ' s) hKU
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate II hK'.isClosed
    (fun s : F => Ω' s) (fun s => hΩ' s) hK'U
  refine ⟨interior K', ∑ s : F, fun p => ρ s p • E s p, isOpen_interior,
    fun u => hKK' ⟨u, rfl⟩, ?_, fun q hq => ?_⟩
  · refine Manifold.isSmoothFormOn_sum _ fun s _ => ?_
    exact Manifold.IsSmoothFormOn.fun_smul ((hE s).mono inter_subset_right) (ρ s).contMDiff
      ((hρ s).trans fun p hp => (hΩ'sub s hp).1)
  · have hone : ∑ s : F, ρ s (Prod.map f f q) = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (interior_subset hq)
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (by rw [← Finset.sum_mul, hone, one_mul] : ∑ s : F, ρ s (Prod.map f f q) * γ q v = γ q v)
    show ρ s (Prod.map f f q) * _ = _
    by_cases h0 : ρ s (Prod.map f f q) = 0
    · rw [h0, zero_mul, zero_mul]
    refine congrArg _ ?_
    rw [← (hΩ'sub s (hρ s (subset_tsupport _ h0))).2 q rfl]
    exact (Manifold.pullback_apply _ _ _ _).symm

end QuantisationTheory.BVBFV
