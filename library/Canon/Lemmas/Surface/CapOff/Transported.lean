/-
A capped surface carried along a diffeomorphism of the open surfaces.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Canon.Lemmas.Surface.CapOff.Curves
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Capped surfaces and diffeomorphisms

The open part of a capped surface can be shrunk around the capped compact set so that its closure
stays in the old one.  Then, given an orientation preserving diffeomorphism of the open surface
onto another Riemann surface, the capped surface has a second structure of a Riemann surface,
diffeomorphic to the first with orientation, in which it caps off the image of the compact set in
the other surface: the new charts are those of the other surface on the old open part and the
given ones away from the smaller part.

## Main results

* `Surface.CapOff.IsCapOff.exists_restrict`: a smaller open part.
* `Surface.CapOff.exists_transported`: the capped surface of the other surface.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Surface.CapOff

universe u

variable {S S' : Type*} {Y : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  {K : Set S} {ι : OpenPartialHomeomorph S Y}

/-- A cap can be enlarged within the open part, around any compact set of it. -/
theorem IsCapOff.exists_restrict (hι : IsCapOff K ι) (hK : IsCompact K) :
    ∃ (V : Set S) (hV : IsOpen V), closure V ⊆ ι.source ∧ IsCompact (closure V) ∧
      IsCapOff K (ι.restrOpen V hV) := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨W, hW, hKW, hWι, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK ι.open_source hι.subset_source
  have hAo : IsOpen (ι '' W) := ι.isOpen_image_of_subset_source hW (subset_closure.trans hWι)
  have hAc : IsClosed (ι '' closure W) :=
    (hWc.image_of_continuousOn (ι.continuousOn.mono hWι)).isClosed
  have hAt : ι '' closure W ⊆ ι.target := image_subset_iff.2 fun x hx => ι.map_source (hWι hx)
  obtain ⟨w, hw⟩ := hι.isConnected_compl.nonempty
  have hsub : ι.targetᶜ ⊆ (ι '' W)ᶜ :=
    compl_subset_compl.2 ((image_mono subset_closure).trans hAt)
  set C := connectedComponentIn (ι '' W)ᶜ w with hC
  have hcap : ι.targetᶜ ⊆ C :=
    hι.isConnected_compl.isPreconnected.subset_connectedComponentIn hw hsub
  have hCc : IsClosed C := by
    rw [hC, connectedComponentIn_eq_image (hsub hw)]
    exact hAo.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  have hint : ι.targetᶜ ⊆ interior C := by
    intro y hy
    obtain ⟨N, ⟨hNo, hyN, hNc⟩, hNs⟩ :=
      (LocallyConnectedSpace.open_connected_basis y).mem_iff.1
        (hAc.isOpen_compl.mem_nhds fun h => hy (hAt h))
    refine mem_interior.2 ⟨N, ?_, hNo, hyN⟩
    rw [hC, connectedComponentIn_eq (hcap hy)]
    exact hNc.isPreconnected.subset_connectedComponentIn hyN
      (hNs.trans (compl_subset_compl.2 (image_mono subset_closure)))
  have hBt : Cᶜ ⊆ ι.target := compl_subset_comm.1 hcap
  have hclB : closure Cᶜ ⊆ ι.target := by
    rw [closure_compl]
    exact compl_subset_comm.1 hint
  set V := ι.symm '' Cᶜ with hV
  have hVo : IsOpen V := ι.symm.isOpen_image_of_subset_source hCc.isOpen_compl hBt
  have hcB : IsCompact (ι.symm '' closure Cᶜ) :=
    isClosed_closure.isCompact.image_of_continuousOn (ι.continuousOn_symm.mono hclB)
  have hclV : closure V ⊆ ι.symm '' closure Cᶜ :=
    closure_minimal (image_mono subset_closure) hcB.isClosed
  have hVι : V ⊆ ι.source := image_subset_iff.2 fun y hy => ι.map_target (hBt hy)
  have htarget : (ι.restrOpen V hVo).target = Cᶜ := by
    ext y
    show y ∈ ι.target ∩ ι.symm ⁻¹' V ↔ _
    constructor
    · rintro ⟨hy, z, hz, hzy⟩
      exact ι.symm.injOn (hBt hz) hy hzy ▸ hz
    · exact fun hy => ⟨hBt hy, mem_image_of_mem _ hy⟩
  refine ⟨V, hVo, hclV.trans (image_subset_iff.2 fun y hy => ι.map_target (hclB hy)),
    hcB.of_isClosed_subset isClosed_closure hclV, ?_⟩
  refine ⟨fun x hx => ⟨hι.subset_source hx, ι x, ?_, ι.left_inv (hι.subset_source hx)⟩, ?_,
    hι.mdifferentiableOn.mono inter_subset_left, ?_, ?_, ?_⟩
  · exact fun h => connectedComponentIn_subset _ _ h (mem_image_of_mem ι (hKW hx))
  · refine (hcB.of_isClosed_subset isClosed_closure ?_)
    exact (closure_mono inter_subset_right).trans hclV
  · exact hι.mdifferentiableOn_symm.mono (htarget ▸ hBt)
  · rw [htarget, compl_compl]
    exact isConnected_connectedComponentIn_iff.2 (hsub hw)
  · rw [htarget, compl_compl]
    exact hι.interior_compl_nonempty.mono (interior_mono hcap)

omit [RiemannSurface Y] [CompactSpace Y] in
/-- The change between two smooth coordinates with positive Jacobian has positive Jacobian. -/
theorem det_fderiv_change_pos {c c' : OpenPartialHomeomorph Y ℂ}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hs' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (ht : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c' c'.source)
    (hd : ∀ p ∈ c.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c p : ℂ →L[ℝ] ℂ).det)
    (hd' : ∀ p ∈ c'.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c' p : ℂ →L[ℝ] ℂ).det) {z : ℂ}
    (hz : z ∈ (c.symm.trans c').source) :
    0 < (fderiv ℝ (c' ∘ c.symm) z).det := by
  obtain ⟨h1, h2⟩ := hz
  have hp : c.symm z ∈ c.source := c.map_target h1
  have hcs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z :=
    (hs'.contMDiffAt (c.open_target.mem_nhds h1)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm z) :=
    (hs.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c' (c.symm z) :=
    (ht.contMDiffAt (c'.open_source.mem_nhds h2)).mdifferentiableAt (by simp)
  have hinv : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (c (c.symm z)) : ℂ →L[ℝ] ℂ).det := by
    refine FloerAnalysis.det_mfderiv_pos_of_leftInverse ?_ hc ?_ (hd _ hp)
    · rw [c.right_inv h1]; exact hcs
    · filter_upwards [c.open_source.mem_nhds hp] with y hy using c.left_inv hy
  rw [c.right_inv h1] at hinv
  exact lt_of_lt_of_eq (FloerAnalysis.BP.det_mfderiv_comp_pos hcs hc' hinv (hd' _ h2))
    (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv)

omit [CompactSpace Y] in
/-- The charts of the other surface, read through the capped map and the diffeomorphism, are
smooth coordinates with positive Jacobian. -/
theorem IsCapOff.contMDiffOn_readChart (hι : IsCapOff K ι)
    (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hdet : ∀ s, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e s : ℂ →L[ℝ] ℂ).det) (q : S') :
    let c := (ι.symm.trans e.toHomeomorph.toOpenPartialHomeomorph).trans (chartAt ℂ q)
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target ∧
      ∀ p ∈ c.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c p : ℂ →L[ℝ] ℂ).det := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · refine contMDiffOn_chart.comp (e.contMDiff.comp_contMDiffOn
      (hι.contMDiffOn.2.mono fun p hp => hp.1.1)) fun p hp => hp.2
  · refine (hι.contMDiffOn.1.comp (e.symm.contMDiff.comp_contMDiffOn
      (contMDiffOn_chart_symm.mono fun z hz => hz.1)) fun z hz => hz.2.2).congr fun z _ => rfl
  · rintro p ⟨⟨hp1, -⟩, hp2⟩
    have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι.symm p :=
      (hι.contMDiffOn.2.contMDiffAt (ι.open_target.mem_nhds hp1)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (ι.symm p) :=
      e.contMDiff.mdifferentiableAt (by simp)
    have hd3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q) (e (ι.symm p)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hp2
    have hp1d : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι.symm p : ℂ →L[ℝ] ℂ).det :=
      FloerAnalysis.BP.det_mfderiv_pos_of_complex
        ((hι.mdifferentiableOn_symm p hp1).mdifferentiableAt (ι.open_target.mem_nhds hp1))
        ((OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
          (⟨hι.mdifferentiableOn_symm, hι.mdifferentiableOn⟩ :
            ι.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ)) hp1))
    have h := FloerAnalysis.BP.det_mfderiv_comp_pos (f := e ∘ ι.symm) (hd2.comp p hd1) hd3
      (FloerAnalysis.BP.det_mfderiv_comp_pos hd1 hd2 hp1d (hdet _))
      (FloerAnalysis.det_mfderiv_chartAt_pos hp2)
    exact h

/-- **A capped surface of a diffeomorphic open surface.**  The capped surface, with another
structure of a Riemann surface, caps off the image of the compact set. -/
theorem exists_transported [ConnectedSpace Y] (hι : IsCapOff K ι) (hK : IsCompact K)
    (e : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hdet : ∀ s, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e s : ℂ →L[ℝ] ℂ).det) :
    ∃ (Y' : Type u) (_ : TopologicalSpace Y') (_ : ChartedSpace ℂ Y') (_ : RiemannSurface Y')
      (_ : CompactSpace Y') (_ : ConnectedSpace Y') (f : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y')
      (ι' : OpenPartialHomeomorph S' Y'),
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det) ∧ IsCapOff (e '' K) ι' ∧
      (∀ s, e s ∈ ι'.source → s ∈ ι.source ∧ ι' (e s) = f (ι s)) ∧
      ∀ p, p ∉ ι.target → f p ∉ ι'.target := by
  classical
  obtain ⟨V, hVo, hclV, hclc, hres⟩ := hι.exists_restrict hK
  have hBc : IsClosed (ι '' closure V) :=
    (hclc.image_of_continuousOn (ι.continuousOn.mono hclV)).isClosed
  have hBt : ι '' closure V ⊆ ι.target := image_subset_iff.2 fun x hx => ι.map_source (hclV hx)
  set eH := e.toHomeomorph.toOpenPartialHomeomorph with heH
  let Φ : OpenPartialHomeomorph (ULift.{0} Y) Y := Homeomorph.ulift.toOpenPartialHomeomorph
  let c₀ : Y → OpenPartialHomeomorph Y ℂ := fun x =>
    if x ∈ ι.target then (ι.symm.trans eH).trans (chartAt ℂ (e (ι.symm x)))
    else (chartAt ℂ x).restrOpen _ hBc.isOpen_compl
  have hmem : ∀ x, x ∈ (c₀ x).source := fun x => by
    by_cases hx : x ∈ ι.target <;> simp only [c₀, hx, if_true, if_false]
    · exact ⟨⟨hx, mem_univ _⟩, mem_chart_source ℂ _⟩
    · exact ⟨mem_chart_source ℂ x, fun h => hx (hBt h)⟩
  have hgood : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c₀ x) (c₀ x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c₀ x).symm (c₀ x).target ∧
      ∀ p ∈ (c₀ x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c₀ x) p : ℂ →L[ℝ] ℂ).det := fun x => by
    by_cases hx : x ∈ ι.target
    · rw [show c₀ x = _ from if_pos hx]
      exact hι.contMDiffOn_readChart e hdet _
    · rw [show c₀ x = _ from if_neg hx]
      exact ⟨contMDiffOn_chart.mono inter_subset_left,
        contMDiffOn_chart_symm.mono inter_subset_left,
        fun p hp => FloerAnalysis.det_mfderiv_chartAt_pos hp.1⟩
  -- a chart at a point of the smaller part is a chart of the other surface
  have hin : ∀ x p, p ∈ (c₀ x).source → p ∈ ι '' V → x ∈ ι.target := fun x p hp hpV => by
    by_contra hx
    simp only [c₀, hx, if_false] at hp
    exact hp.2 (image_mono subset_closure hpV)
  let c : ULift.{0} Y → OpenPartialHomeomorph (ULift.{0} Y) ℂ := fun x => Φ.trans (c₀ x.down)
  have hcc : ∀ x y, ∀ z, (c y ∘ (c x).symm) z = (c₀ y.down ∘ (c₀ x.down).symm) z :=
    fun x y z => rfl
  have hcs : ∀ x y : ULift.{0} Y, ((c x).symm.trans (c y)).source
      ⊆ ((c₀ x.down).symm.trans (c₀ y.down)).source := fun x y z hz => ⟨hz.1.1, hz.2.2⟩
  obtain ⟨cs, hR, hcomp⟩ := Manifold.exists_riemannSurface_of_positiveCharts_conformal c
    (fun x => ⟨mem_univ _, hmem _⟩)
    (fun x y => (contMDiffOn_iff_contDiffOn.1 ((hgood y.down).1.comp
      ((hgood x.down).2.1.mono fun z hz => (hcs x y hz).1) fun z hz => (hcs x y hz).2)).congr
        fun z _ => hcc x y z)
    (fun x y z hz => det_fderiv_change_pos (hgood x.down).1 (hgood x.down).2.1 (hgood y.down).1
      (hgood x.down).2.2 (hgood y.down).2.2 (hcs x y hz))
  let := cs
  have := hR
  -- the identity in charts
  have hup : ∀ p : Y, ∀ᶠ w in 𝓝 p, chartAt ℂ (ULift.up.{0} p) (ULift.up.{0} w) =
      (chartAt ℂ (ULift.up.{0} p) ∘ (c ⟨p⟩).symm) (c₀ p w) := fun p => by
    filter_upwards [(c₀ p).open_source.mem_nhds (hmem p)] with w hw
    exact congrArg (chartAt ℂ (ULift.up.{0} p)) (congrArg ULift.up.{0} ((c₀ p).left_inv hw).symm)
  have hzmem : ∀ p : Y, c₀ p p ∈ ((c ⟨p⟩).symm.trans (chartAt ℂ (ULift.up.{0} p))).source := fun p => by
    refine ⟨(c ⟨p⟩).map_source (x := ⟨p⟩) ⟨mem_univ _, hmem p⟩, ?_⟩
    show (⟨(c₀ p).symm (c₀ p p)⟩ : ULift.{0} Y) ∈ (chartAt ℂ (⟨p⟩ : ULift.{0} Y)).source
    rw [(c₀ p).left_inv (hmem p)]
    exact mem_chart_source ℂ _
  have hchange : ∀ p : Y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (chartAt ℂ (ULift.up.{0} p) ∘ (c ⟨p⟩).symm) (c₀ p p) := fun p =>
    (((hcomp ⟨p⟩ ⟨p⟩).1).contDiffAt
      (((c ⟨p⟩).symm.trans _).open_source.mem_nhds (hzmem p))).contMDiffAt
  have hchart : ∀ p : Y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (chartAt ℂ (ULift.up.{0} p) ∘ ULift.up.{0}) p ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (ULift.up.{0} p) ∘ ULift.up.{0}) p : ℂ →L[ℝ] ℂ).det := by
    intro p
    have h0 := (hgood p).1.contMDiffAt ((c₀ p).open_source.mem_nhds (hmem p))
    refine ⟨((hchange p).comp p h0).congr_of_eventuallyEq (hup p), ?_⟩
    refine lt_of_lt_of_eq ?_
      (congrArg ContinuousLinearMap.det (Filter.EventuallyEq.mfderiv_eq (hup p)).symm)
    refine FloerAnalysis.BP.det_mfderiv_comp_pos (f := c₀ p)
      (g := chartAt ℂ (⟨p⟩ : ULift.{0} Y) ∘ (c ⟨p⟩).symm) (h0.mdifferentiableAt (by simp))
      ((hchange p).mdifferentiableAt (by simp)) ((hgood p).2.2 p (hmem p)) ?_
    exact lt_of_lt_of_eq ((hcomp ⟨p⟩ ⟨p⟩).2.2.1 _ (hzmem p))
      (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm
  have hUp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.up.{0} : Y → ULift.{0} Y) := fun p => by
    refine ((contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ (ULift.up.{0} p)).open_target.mem_nhds
      ((chartAt ℂ _).map_source (mem_chart_source ℂ _)))).comp p (hchart p).1).congr_of_eventuallyEq
      ?_
    filter_upwards [continuous_uliftUp.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (ULift.up.{0} p)).open_source.mem_nhds (mem_chart_source ℂ _))] with w hw
    exact ((chartAt ℂ (ULift.up.{0} p)).left_inv hw).symm
  have hDown : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ULift.down : ULift.{0} Y → Y) := by
    rintro ⟨p⟩
    have hp : (⟨p⟩ : ULift.{0} Y) ∈ (c ⟨p⟩).source := ⟨mem_univ _, hmem p⟩
    set φ := chartAt ℂ (⟨p⟩ : ULift.{0} Y) with hφ
    have hz : φ ⟨p⟩ ∈ (φ.symm.trans (c ⟨p⟩)).source := by
      refine ⟨φ.map_source (mem_chart_source ℂ _), ?_⟩
      show φ.symm (φ ⟨p⟩) ∈ (c ⟨p⟩).source
      rwa [φ.left_inv (mem_chart_source ℂ _)]
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (⟨p⟩ : ULift.{0} Y) :=
      contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source ℂ _))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c ⟨p⟩ ∘ φ.symm) (φ ⟨p⟩) :=
      ((hcomp ⟨p⟩ ⟨p⟩).2.1.contDiffAt ((φ.symm.trans (c ⟨p⟩)).open_source.mem_nhds hz)).contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c₀ p).symm ((c ⟨p⟩ ∘ φ.symm) (φ ⟨p⟩)) :=
      (hgood p).2.1.contMDiffAt ((c₀ p).open_target.mem_nhds (by
        rw [comp_apply, φ.left_inv (mem_chart_source ℂ _)]
        exact (c₀ p).map_source (hmem p)))
    have h21 := h2.comp (⟨p⟩ : ULift.{0} Y) h1
    refine ((h3.comp (⟨p⟩ : ULift.{0} Y) h21)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ _),
      (c ⟨p⟩).open_source.mem_nhds hp] with w hw hw'
    show w.down = (c₀ p).symm (c₀ p (φ.symm (φ w)).down)
    rw [φ.left_inv hw]
    exact ((c₀ p).left_inv hw'.2).symm
  let f : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ULift.{0} Y :=
    ⟨Equiv.ulift.symm, hUp, hDown⟩
  have : ConnectedSpace (ULift.{0} Y) :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  have : CompactSpace (ULift.{0} Y) := Homeomorph.ulift.symm.compactSpace
  let ι' : OpenPartialHomeomorph S' (ULift.{0} Y) := (eH.symm.trans (ι.restrOpen V hVo)).trans Φ.symm
  refine ⟨ULift.{0} Y, inferInstance, cs, hR, inferInstance, inferInstance, f, ι', fun p => ?_,
    ?_, fun s hs => ⟨?_, ?_⟩, fun p hp hp' => hp hp'.2.1.1⟩
  · -- orientation
    have hd : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (ULift.up.{0} p)) (ULift.up.{0} p) :
        ℂ →L[ℝ] ℂ).det :=
      FloerAnalysis.det_mfderiv_chartAt_pos (mem_chart_source ℂ _)
    have h := FloerAnalysis.det_mfderiv_comp (g := chartAt ℂ (ULift.up.{0} p)) (f := ULift.up.{0}) (x := p)
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _))
      (hUp.mdifferentiableAt (by simp))
    exact pos_of_mul_pos_right (h ▸ (hchart p).2) hd.le
  · -- the new cap
    have hloc : ∀ s ∈ V, s ∈ ι.source → ∀ y : ULift.{0} Y, y = ⟨ι s⟩ →
        DifferentiableAt ℂ (chartAt ℂ y ∘ (c y).symm) (c y y) ∧
          DifferentiableAt ℂ (c y ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ∧
          ∀ z, c y z = chartAt ℂ (e s) (e (ι.symm z.down)) := by
      rintro s hsV hs _ rfl
      have hx : ι s ∈ ι.target := ι.map_source hs
      have hcx : ∀ z, c ⟨ι s⟩ z = chartAt ℂ (e (ι.symm (ι s))) (e (ι.symm z.down)) := fun z => by
        show c₀ (ι s) z.down = _
        simp only [c₀, hx, if_true]
        rfl
      rw [ι.left_inv hs] at hcx
      have hall : ∀ i j, (⟨ι s⟩ : ULift.{0} Y) ∈ (c i).source →
          (⟨ι s⟩ : ULift.{0} Y) ∈ (c j).source →
          DifferentiableAt ℂ (c j ∘ (c i).symm) (c i ⟨ι s⟩) := by
        intro i j hi hj
        have hi' := hin _ _ hi.2 (mem_image_of_mem ι hsV)
        have hj' := hin _ _ hj.2 (mem_image_of_mem ι hsV)
        have hi2 : ι s ∈ ((ι.symm.trans eH).trans (chartAt ℂ (e (ι.symm i.down)))).source := by
          have h : ι s ∈ (c₀ i.down).source := hi.2
          rwa [show c₀ i.down = _ from if_pos hi'] at h
        have hj2 : ι s ∈ ((ι.symm.trans eH).trans (chartAt ℂ (e (ι.symm j.down)))).source := by
          have h : ι s ∈ (c₀ j.down).source := hj.2
          rwa [show c₀ j.down = _ from if_pos hj'] at h
        set φ := chartAt ℂ (e (ι.symm i.down)) with hφ
        set ψ := chartAt ℂ (e (ι.symm j.down)) with hψ
        have hval : c i ⟨ι s⟩ = φ (e s) := by
          show c₀ i.down (ι s) = _
          simp only [c₀, hi', if_true]
          show φ (e (ι.symm (ι s))) = _
          rw [ι.left_inv hs]
        have hsφ : e s ∈ φ.source := by
          have h : e (ι.symm (ι s)) ∈ φ.source := hi2.2
          rwa [ι.left_inv hs] at h
        have hsψ : e s ∈ ψ.source := by
          have h : e (ι.symm (ι s)) ∈ ψ.source := hj2.2
          rwa [ι.left_inv hs] at h
        rw [hval]
        refine (chartChange (chart_mem_atlas ℂ _) (chart_mem_atlas ℂ _) hsφ hsψ).1
          |>.congr_of_eventuallyEq ?_
        have hev : ∀ᶠ q in 𝓝 (e s), e.symm q ∈ ι.source := by
          refine (e.symm.continuous.continuousAt.eventually (ι.open_source.mem_nhds ?_))
          rwa [e.symm_apply_apply]
        filter_upwards [(φ.continuousAt_symm (φ.map_source hsφ)).eventually
          (by rwa [φ.left_inv hsφ])] with z hz
        show c₀ j.down ((c₀ i.down).symm z) = ψ (φ.symm z)
        simp only [c₀, hi', hj', if_true]
        show ψ (e (ι.symm (ι (e.symm (φ.symm z))))) = _
        rw [ι.left_inv hz, e.apply_symm_apply]
      have h := (hcomp ⟨ι s⟩ ⟨ι s⟩).2.2.2 _ ⟨⟨mem_univ _, hmem _⟩, mem_chart_source ℂ _⟩ hall
      exact ⟨h.1, h.2, hcx⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
      show e.symm (e s) ∈ (ι.restrOpen V hVo).source
      rw [e.symm_apply_apply]
      exact hres.subset_source hs
    · refine ((hclc.image e.continuous).of_isClosed_subset isClosed_closure
        (closure_minimal ?_ (hclc.image e.continuous).isClosed))
      rintro q ⟨⟨-, -, hq⟩, -⟩
      exact ⟨e.symm q, subset_closure hq, e.apply_symm_apply q⟩
    · rintro q ⟨⟨-, hq1, hq2⟩, -⟩
      set s := e.symm q with hs
      have hsq : e s = q := e.apply_symm_apply q
      obtain ⟨hd, -, hcx⟩ := hloc s hq2 hq1 _ rfl
      set y : ULift.{0} Y := ⟨ι s⟩ with hy
      refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2
        ⟨ι'.continuousAt ⟨⟨mem_univ _, hq1, hq2⟩, mem_univ _⟩, ?_⟩)
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps]
      refine differentiableWithinAt_univ.2 ?_
      set κ := chartAt ℂ q
      have hκ : q ∈ κ.source := mem_chart_source ℂ q
      have hyq : c y y = κ q := by rw [hcx, show ι.symm y.down = s from ι.left_inv hq1, hsq]
      rw [hyq] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [κ.open_target.mem_nhds (κ.map_source hκ),
        ((e.symm.continuous.continuousAt.comp (κ.continuousAt_symm (κ.map_source hκ)))).eventually
          (show ∀ᶠ w in 𝓝 ((e.symm ∘ κ.symm) (κ q)), w ∈ ι.source by
            rw [comp_apply, κ.left_inv hκ]; exact ι.open_source.mem_nhds hq1),
        (κ.continuousAt_symm (κ.map_source hκ)).eventually
          (show ∀ᶠ w in 𝓝 (κ.symm (κ q)), (⟨ι (e.symm w)⟩ : ULift.{0} Y) ∈ (c y).source by
            rw [κ.left_inv hκ]
            refine (continuous_uliftUp.continuousAt.comp ((ι.continuousAt hq1).comp
              e.symm.continuous.continuousAt)).eventually ((c y).open_source.mem_nhds ?_)
            exact ⟨mem_univ _, hmem _⟩)] with z hz hzι hzc
      show chartAt ℂ y ⟨ι (e.symm (κ.symm z))⟩ = chartAt ℂ y ((c y).symm z)
      congr 1
      refine ((c y).left_inv hzc).symm.trans (congrArg _ ?_)
      rw [hcx]
      show chartAt ℂ (e s) (e (ι.symm (ι (e.symm (κ.symm z))))) = z
      rw [hsq]
      rw [ι.left_inv (show e.symm (κ.symm z) ∈ ι.source from hzι), e.apply_symm_apply]
      exact κ.right_inv hz
    · rintro y ⟨-, ⟨⟨hy1, hy2⟩, -⟩⟩
      set s := ι.symm y.down with hs
      have hs1 : s ∈ ι.source := ι.map_target hy1
      have hyeq : y = ⟨ι s⟩ := congrArg ULift.up.{0} (ι.right_inv hy1).symm
      obtain ⟨-, hd, hcx⟩ := hloc s hy2 hs1 y hyeq
      refine MDifferentiableAt.mdifferentiableWithinAt ((mdifferentiableAt_iff _ _).2
        ⟨ι'.continuousAt_symm ⟨mem_univ _, ⟨hy1, hy2⟩, mem_univ _⟩, ?_⟩)
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps]
      refine differentiableWithinAt_univ.2 ?_
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact (hcx _).symm
    · have hT : ι'.targetᶜ = ULift.up.{0} '' (ι.restrOpen V hVo).targetᶜ := by
        ext y
        exact ⟨fun h => ⟨y.down, fun h' => h ⟨mem_univ _, h', mem_univ _⟩, rfl⟩,
          fun ⟨w, hw, hwy⟩ h => hw (by subst hwy; exact h.2.1)⟩
      rw [hT]
      exact hres.isConnected_compl.image _ continuous_uliftUp.continuousOn
    · have hT : ι'.targetᶜ = ULift.down ⁻¹' (ι.restrOpen V hVo).targetᶜ := by
        ext y
        exact not_congr ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, mem_univ _⟩⟩
      rw [hT]
      obtain ⟨w, hw⟩ := hres.interior_compl_nonempty
      exact ⟨⟨w⟩, preimage_interior_subset_interior_preimage continuous_uliftDown hw⟩
  · obtain ⟨⟨-, h, -⟩, -⟩ := hs
    replace h : e.symm (e s) ∈ ι.source := h
    rwa [e.symm_apply_apply] at h
  · show ULift.up.{0} (ι (e.symm (e s))) = ULift.up.{0} (ι s)
    rw [e.symm_apply_apply]

end Surface.CapOff
