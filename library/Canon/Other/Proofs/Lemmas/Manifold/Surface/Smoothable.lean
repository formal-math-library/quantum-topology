import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Region
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Closed topological surfaces are smoothable

A compact Hausdorff space with plane charts has a smooth atlas: charts are added one at a time,
and each new chart is first changed on a compact set, by smoothing plane embeddings, to be
compatible with the atlas built so far.

Route: no triangulation is used; each step changes one chart inside the charts already placed, by
smoothing embeddings of plane domains disc by disc with conformal maps of Jordan domains.

## Main results

* `Canon.exists_isSmoothFamily_of_isCompact`: a smooth family of charts over a compact set.
* `Canon.exists_isSmoothFamily_extend`: a smooth family extended over a compact set.
* `Canon.exists_smoothAtlas`: a smooth atlas of a compact space with plane charts.
* `Canon.exists_chartedSpace_isManifold_of_surface`: closed surfaces are smoothable.
-/

noncomputable section

open Set Metric Function Filter
open scoped Topology ContDiff Manifold

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A map defined near a point of the surface is regular at it in every chart of the family. -/
def IsRegularFor (𝒜 : Set (OpenPartialHomeomorph X ℂ)) (f : X → ℂ) (x : X) : Prop :=
  ∀ χ ∈ 𝒜, x ∈ χ.source → IsRegularAt (f ∘ χ.symm) (χ x)

/-- The charts of the family have regular changes of coordinates. -/
def IsSmoothFamily (𝒜 : Set (OpenPartialHomeomorph X ℂ)) : Prop :=
  ∀ e ∈ 𝒜, ∀ x ∈ e.source, IsRegularFor 𝒜 e x

variable {𝒜 : Set (OpenPartialHomeomorph X ℂ)}

/-- Regularity in one chart of a smooth family gives it in all. -/
lemma IsSmoothFamily.isRegularFor (h : IsSmoothFamily 𝒜) {f : X → ℂ} {x : X}
    {χ : OpenPartialHomeomorph X ℂ} (hχ : χ ∈ 𝒜) (hx : x ∈ χ.source)
    (hf : IsRegularAt (f ∘ χ.symm) (χ x)) : IsRegularFor 𝒜 f x := fun e he hxe => by
  have h1 := h χ hχ x hx e he hxe
  have h2 : IsRegularAt (f ∘ χ.symm) ((χ ∘ e.symm) (e x)) := by
    rwa [comp_apply, e.left_inv hxe]
  refine (h2.comp h1).congr_of_eventuallyEq ?_
  have hs : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ χ.source :=
    (e.continuousAt_symm (e.map_source hxe)).eventually_mem
      (by rw [e.left_inv hxe]; exact χ.open_source.mem_nhds hx)
  filter_upwards [hs] with y hy
  simp only [comp_apply, χ.left_inv hy]

/-- The state of a chart changed to be compatible near a compact set. -/
def IsAdjustedNear (𝒜 : Set (OpenPartialHomeomorph X ℂ)) (W : Set X) (f : X → ℂ) (C : Set X) :
    Prop :=
  ContinuousOn f W ∧ InjOn f W ∧ ∃ O, IsOpen O ∧ O ⊆ W ∧ C ⊆ O ∧ ∀ x ∈ O, IsRegularFor 𝒜 f x

/-- A chart can be made compatible also near a compact set inside one chart of the family, by a
change on a compact set that keeps the image. -/
lemma IsAdjustedNear.exists_union [T2Space X] (h𝒜 : IsSmoothFamily 𝒜) {W : Set X} (hW : IsOpen W)
    {f : X → ℂ} {C : Set X} (hC : closure C ∩ W ⊆ C) (hf : IsAdjustedNear 𝒜 W f C)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : χ ∈ 𝒜) {D : Set X} (hD : IsCompact D)
    (hDχ : D ⊆ χ.source ∩ W) :
    ∃ f', IsAdjustedNear 𝒜 W f' (C ∪ D) ∧ f' '' W = f '' W ∧
      ∃ T, IsCompact T ∧ T ⊆ W ∧ ∀ x, x ∉ T → f' x = f x := by
  classical
  obtain ⟨hfc, hfi, O, hO, hOW, hCO, hreg⟩ := hf
  set V := χ.target ∩ χ.symm ⁻¹' W
  have hV : IsOpen V := χ.isOpen_inter_preimage_symm hW
  have hVW : MapsTo χ.symm V (χ.source ∩ W) := fun z hz => ⟨χ.map_target hz.1, hz.2⟩
  have hK : closure (V ∩ χ.symm ⁻¹' C) ∩ V ⊆ V ∩ χ.symm ⁻¹' C := fun z hz => ⟨hz.2, by
    have h1 : ContinuousWithinAt χ.symm (V ∩ χ.symm ⁻¹' C) z :=
      (χ.continuousAt_symm hz.2.1).continuousWithinAt
    exact hC ⟨closure_mono (image_subset_iff.2 inter_subset_right) (h1.mem_closure_image hz.1),
      (hVW hz.2).2⟩⟩
  obtain ⟨g', ⟨S, hS, hSV, hSe⟩, hgc, hgi, hgim, O', hO', hO'V, hKO', hreg'⟩ :=
    exists_regular_near_union (g := f ∘ χ.symm) hV
      (hfc.comp (χ.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2)
      (fun a ha b hb hab => χ.symm.injOn ha.1 hb.1 (hfi ha.2 hb.2 hab))
      (O := V ∩ χ.symm ⁻¹' O)
      (χ.isOpen_inter_preimage_symm hO |>.inter hV |> fun h => by
        convert h using 1; ext z; simp only [V, mem_inter_iff]; tauto)
      inter_subset_left
      (fun z hz => by
        have := hreg _ hz.2 χ hχ (χ.map_target hz.1.1)
        rwa [χ.right_inv hz.1.1] at this)
      hK (inter_subset_inter_right _ (preimage_mono hCO))
      (hD.image_of_continuousOn (χ.continuousOn.mono (hDχ.trans inter_subset_left)))
      (image_subset_iff.2 fun x hx => ⟨χ.map_source (hDχ hx).1, by
        rw [mem_preimage, χ.left_inv (hDχ hx).1]; exact (hDχ hx).2⟩)
  set f' : X → ℂ := fun x => if x ∈ χ.source ∩ W then g' (χ x) else f x
  set T := χ.symm '' S
  have hTc : IsCompact T :=
    hS.image_of_continuousOn (χ.continuousOn_symm.mono fun z hz => (hSV hz).1)
  have hT : IsClosed T := hTc.isClosed
  have hin : ∀ x ∈ χ.source ∩ W, f' x = g' (χ x) := fun x hx => if_pos hx
  have hout : ∀ x, x ∉ T → f' x = f x := fun x hx => by
    by_cases h : x ∈ χ.source ∩ W
    · rw [hin x h, hSe _ fun hS' => hx ⟨_, hS', χ.left_inv h.1⟩, comp_apply, χ.left_inv h.1]
    · exact if_neg h
  have hTW : T ⊆ χ.source ∩ W := image_subset_iff.2 fun z hz => hVW (hSV hz)
  have hmem : MapsTo χ (χ.source ∩ W) V := fun x hx =>
    ⟨χ.map_source hx.1, by rw [mem_preimage, χ.left_inv hx.1]; exact hx.2⟩
  have hWo : IsOpen (χ.source ∩ W) := χ.open_source.inter hW
  have himg : f' '' W = f '' W := by
    refine subset_antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩ <;> by_cases h : x ∈ χ.source ∩ W
    · obtain ⟨z, hz, hze⟩ := hgim.subset (mem_image_of_mem g' (hmem h))
      exact ⟨χ.symm z, (hVW hz).2, by rw [hin x h, ← hze, comp_apply]⟩
    · exact ⟨x, hx, (if_neg h).symm⟩
    · obtain ⟨z, hz, hze⟩ := hgim.superset (mem_image_of_mem (f ∘ χ.symm) (hmem h))
      refine ⟨χ.symm z, (hVW hz).2, ?_⟩
      rw [hin _ (hVW hz), χ.right_inv hz.1, hze, comp_apply, χ.left_inv h.1]
    · exact ⟨x, hx, if_neg h⟩
  refine ⟨f', ⟨fun x hx => ?_, fun a ha b hb hab => ?_,
    (χ.source ∩ W) ∩ χ ⁻¹' O' ∪ O \ T, ?_, ?_, ?_, ?_⟩, himg, T, hTc,
    hTW.trans inter_subset_right, hout⟩
  · by_cases h : x ∈ χ.source ∩ W
    · exact ((((hgc.comp (χ.continuousOn.mono inter_subset_left) hmem).congr hin).continuousAt
        (hWo.mem_nhds h))).continuousWithinAt
    · refine (((hfc.mono sdiff_subset).congr fun y hy => hout y hy.2).continuousAt
        ((hW.sdiff hT).mem_nhds ⟨hx, fun hxT => h (hTW hxT)⟩)).continuousWithinAt
  · have key : ∀ a ∈ χ.source ∩ W, ∀ b ∈ W, b ∉ χ.source ∩ W → f' a ≠ f' b :=
      fun a ha b hb hbn e => by
      rw [hin a ha, show f' b = f b from if_neg hbn] at e
      obtain ⟨z, hz, hze⟩ : f b ∈ (f ∘ χ.symm) '' V :=
        hgim ▸ e ▸ mem_image_of_mem g' (hmem ha)
      exact hbn (hfi (hVW hz).2 hb hze ▸ hVW hz)
    by_cases h : a ∈ χ.source ∩ W <;> by_cases h' : b ∈ χ.source ∩ W
    · rw [hin a h, hin b h'] at hab
      exact χ.injOn h.1 h'.1 (hgi (hmem h) (hmem h') hab)
    · exact absurd hab (key a h b hb h')
    · exact absurd hab.symm (key b h' a ha h)
    · rw [show f' a = f a from if_neg h, show f' b = f b from if_neg h'] at hab
      exact hfi ha hb hab
  · exact ((χ.continuousOn.mono inter_subset_left).isOpen_inter_preimage hWo hO').union
      (hO.sdiff hT)
  · exact union_subset (inter_subset_left.trans inter_subset_right) (sdiff_subset.trans hOW)
  · rintro x (hx | hx)
    · by_cases h : x ∈ χ.source ∩ W
      · exact .inl ⟨h, hKO' (.inl ⟨hmem h, by rwa [mem_preimage, χ.left_inv h.1]⟩)⟩
      · exact .inr ⟨hCO hx, fun hxT => h (hTW hxT)⟩
    · exact .inl ⟨hDχ hx, hKO' (.inr (mem_image_of_mem _ hx))⟩
  · rintro x (⟨hx, hx'⟩ | hx)
    · refine h𝒜.isRegularFor hχ hx.1 ((hreg' _ hx').congr_of_eventuallyEq ?_)
      filter_upwards [hV.mem_nhds (hmem hx)] with z hz
      rw [comp_apply, hin _ (hVW hz), χ.right_inv hz.1]
    · intro e he hxe
      refine (hreg x hx.1 e he hxe).congr_of_eventuallyEq ?_
      filter_upwards [(e.continuousAt_symm (e.map_source hxe)).eventually_mem
        (by rw [e.left_inv hxe]; exact hT.isOpen_compl.mem_nhds hx.2)] with z hz
      exact hout _ hz

/-- A chart can be made compatible with a smooth family near a compact set in its domain. -/
lemma exists_isAdjustedNear [T2Space X] [LocallyCompactSpace X] (h𝒜 : IsSmoothFamily 𝒜)
    (φ : OpenPartialHomeomorph X ℂ) {C : Set X} (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hCU : ∀ x ∈ C, ∃ χ ∈ 𝒜, x ∈ χ.source) :
    ∃ f, IsAdjustedNear 𝒜 φ.source f C := by
  have hnb : ∀ x : C, ∃ χ ∈ 𝒜, ∃ N : Set X, IsCompact N ∧ N ∈ 𝓝 (x : X) ∧
      N ⊆ χ.source ∩ φ.source := fun x => by
    obtain ⟨χ, hχ, hx⟩ := hCU x x.2
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
      ((χ.open_source.inter φ.open_source).mem_nhds ⟨hx, hCφ x.2⟩)
    exact ⟨χ, hχ, N, hNc, hN, hNs⟩
  choose χ hχ N hNc hN hNs using hnb
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (N x))
    (fun x => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN ⟨x, hx⟩)⟩
  suffices h : ∀ t : Finset C, ∃ f, IsAdjustedNear 𝒜 φ.source f (⋃ x ∈ t, N x) by
    obtain ⟨f, hc, hi, O, hO, hOW, hsub, hr⟩ := h t
    exact ⟨f, hc, hi, O, hO, hOW,
      (ht.trans (iUnion₂_mono fun x _ => interior_subset)).trans hsub, hr⟩
  intro t
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨φ, φ.continuousOn, φ.injOn, ∅, isOpen_empty, empty_subset _, by simp, by simp⟩
  | insert x t _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨f', hf', -⟩ := hf.exists_union h𝒜 φ.open_source
      (inter_subset_left.trans (t.isCompact_biUnion fun y _ => hNc y).isClosed.closure_subset)
      (hχ x) (hNc x) (hNs x)
    exact ⟨f', by rwa [Finset.set_biUnion_insert, union_comm]⟩

/-- A compact set under a smooth family and a compact part of one more chart lie under one smooth
family, which keeps the old charts near the first set. -/
lemma exists_isSmoothFamily_union [T2Space X] [LocallyCompactSpace X] (hX : HasPlaneCharts X)
    (h𝒜 : IsSmoothFamily 𝒜) {K : Set X} (hK : IsCompact K) (hKU : ∀ x ∈ K, ∃ χ ∈ 𝒜, x ∈ χ.source)
    (φ : OpenPartialHomeomorph X ℂ) {L D : Set X} (hD : IsCompact D) (hDφ : D ⊆ φ.source)
    (hLD : L ⊆ interior D) :
    ∃ 𝒜' : Set (OpenPartialHomeomorph X ℂ),
      IsSmoothFamily 𝒜' ∧ (∀ x ∈ K ∪ L, ∃ χ ∈ 𝒜', x ∈ χ.source) ∧
      ∀ x ∈ K, ∀ χ ∈ 𝒜, x ∈ χ.source →
        ∃ χ' ∈ 𝒜', x ∈ χ'.source ∧ χ'.source ⊆ χ.source ∧ EqOn χ' χ χ'.source := by
  classical
  rcases isEmpty_or_nonempty X with hX' | hX'
  · exact ⟨∅, fun e he => absurd he (notMem_empty e), fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  set U := ⋃ χ ∈ 𝒜, χ.source
  obtain ⟨U', hU', hKU', hU'U, hU'c⟩ := exists_open_between_and_isCompact_closure hK
    (isOpen_biUnion fun χ _ => χ.open_source : IsOpen U) fun x hx => by simpa [U] using hKU x hx
  obtain ⟨f, hfc, hfi, O, hO, hOW, hCO, hreg⟩ := exists_isAdjustedNear h𝒜 φ
    (hU'c.inter_right hD.isClosed) (inter_subset_right.trans hDφ)
    (fun x hx => by simpa [U] using hU'U hx.1)
  set Ω := interior D
  have hΩW : Ω ⊆ φ.source := interior_subset.trans hDφ
  let ψ : OpenPartialHomeomorph X ℂ :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hfi.mono hΩW).toPartialEquiv f Ω)
      (hfc.mono hΩW) (fun V hV => by
        rw [domRestrict_eq, image_comp]
        refine isOpen_image_of_planeCharts hX hasPlaneCharts_plane ?_ ?_ ?_
        · exact isOpen_interior.isOpenMap_subtype_val V hV
        · exact hfc.mono ((Subtype.coe_image_subset _ _).trans hΩW)
        · exact hfi.mono ((Subtype.coe_image_subset _ _).trans hΩW)) isOpen_interior
  set 𝒜' : Set (OpenPartialHomeomorph X ℂ) :=
    insert ψ ((fun χ => χ.restrOpen U' hU') '' 𝒜)
  -- the new chart against an old one
  have hnew : ∀ χ ∈ 𝒜, ∀ x ∈ χ.source, x ∈ U' → x ∈ Ω → IsRegularAt (ψ ∘ χ.symm) (χ x) :=
    fun χ hχ x hx hxU hxΩ => hreg x (hCO ⟨subset_closure hxU, interior_subset hxΩ⟩) χ hχ hx
  have hself : ∀ (e : OpenPartialHomeomorph X ℂ) (x : X), x ∈ e.source →
      IsRegularAt (e ∘ e.symm) (e x) := fun e x hx =>
    IsRegularAt.id.congr_of_eventuallyEq (e.eventually_right_inverse (e.map_source hx))
  refine ⟨𝒜', ?_, ?_, fun x hx χ hχ hxχ => ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hχ),
    ⟨hxχ, hKU' hx⟩, inter_subset_left, fun _ _ => rfl⟩⟩
  · intro e he x hxe χ hχ hxχ
    rcases he with rfl | ⟨e, he, rfl⟩ <;> rcases hχ with rfl | ⟨χ, hχ, rfl⟩
    · exact hself _ x hxe
    · exact hnew χ hχ x hxχ.1 hxχ.2 hxe
    · -- the inverse of a regular change of coordinates
      have h1 := hnew e he x hxe.1 hxe.2 hxχ
      obtain ⟨F, hF, hFx, hFl, -⟩ := h1.exists_inverse
      rw [comp_apply, e.left_inv hxe.1] at hF
      refine hF.congr_of_eventuallyEq ?_
      have hc := ψ.continuousAt_symm (ψ.map_source hxχ)
      have hc' : Tendsto (e ∘ ψ.symm) (𝓝 (ψ x)) (𝓝 (e x)) := by
        have := ContinuousAt.comp (g := e) (f := ψ.symm)
          (by rw [ψ.left_inv hxχ]; exact e.continuousAt hxe.1) hc
        rwa [ContinuousAt, comp_apply, ψ.left_inv hxχ] at this
      filter_upwards [hc'.eventually hFl, ψ.eventually_right_inverse (ψ.map_source hxχ),
        hc.eventually_mem (by rw [ψ.left_inv hxχ]; exact e.open_source.mem_nhds hxe.1)]
        with z hz hz' hze
      show e (ψ.symm z) = F z
      conv_rhs => rw [← hz']
      simp only [comp_apply, e.left_inv hze] at hz
      exact hz.symm
    · exact h𝒜 e he x hxe.1 χ hχ hxχ.1
  · rintro x (hx | hx)
    · obtain ⟨χ, hχ, hxχ⟩ := hKU x hx
      exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hχ), hxχ, hKU' hx⟩
    · exact ⟨ψ, mem_insert _ _, hLD hx⟩

/-- A smooth family extends over a compact set, keeping its charts near a compact set that it
covers. -/
theorem exists_isSmoothFamily_extend [T2Space X] [LocallyCompactSpace X] (hX : HasPlaneCharts X)
    {𝒜₀ : Set (OpenPartialHomeomorph X ℂ)} (h𝒜₀ : IsSmoothFamily 𝒜₀) {K₀ : Set X}
    (hK₀ : IsCompact K₀) (hK₀A : ∀ x ∈ K₀, ∃ χ ∈ 𝒜₀, x ∈ χ.source) {K : Set X}
    (hK : IsCompact K) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ),
      IsSmoothFamily 𝒜 ∧ (∀ x ∈ K₀ ∪ K, ∃ χ ∈ 𝒜, x ∈ χ.source) ∧
      ∀ x ∈ K₀, ∀ χ ∈ 𝒜₀, x ∈ χ.source →
        ∃ χ' ∈ 𝒜, x ∈ χ'.source ∧ χ'.source ⊆ χ.source ∧ EqOn χ' χ χ'.source := by
  classical
  have hnb : ∀ x : X, ∃ (φ : OpenPartialHomeomorph X ℂ) (L D : Set X), IsCompact L ∧ L ∈ 𝓝 x ∧
      IsCompact D ∧ L ⊆ interior D ∧ D ⊆ φ.source := fun x => by
    obtain ⟨φ, hφ⟩ := hX x
    obtain ⟨D, hD, hDφ, hDc⟩ := local_compact_nhds (φ.open_source.mem_nhds hφ)
    obtain ⟨L, hL, hLD, hLc⟩ :=
      local_compact_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hD))
    exact ⟨φ, L, D, hLc, hL, hDc, hLD, hDφ⟩
  choose φ L D hLc hL hD hLD hDφ using hnb
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => interior (L x))
    (fun x => isOpen_interior) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hL x)⟩
  suffices h : ∀ t : Finset X, ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ), IsSmoothFamily 𝒜 ∧
      (∀ x ∈ K₀ ∪ ⋃ y ∈ t, L y, ∃ χ ∈ 𝒜, x ∈ χ.source) ∧
      ∀ x ∈ K₀, ∀ χ ∈ 𝒜₀, x ∈ χ.source →
        ∃ χ' ∈ 𝒜, x ∈ χ'.source ∧ χ'.source ⊆ χ.source ∧ EqOn χ' χ χ'.source by
    obtain ⟨𝒜, h1, h2, h3⟩ := h t
    exact ⟨𝒜, h1, fun x hx => h2 x (hx.imp_right fun hx =>
      iUnion₂_mono (fun y _ => interior_subset) (ht hx)), h3⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨𝒜₀, h𝒜₀, by simpa using hK₀A, fun x _ χ hχ hx => ⟨χ, hχ, hx, subset_rfl, eqOn_refl _ _⟩⟩
  | insert y t _ ih =>
    obtain ⟨𝒜, h1, h2, h3⟩ := ih
    obtain ⟨𝒜', h4, h5, h6⟩ := exists_isSmoothFamily_union hX h1
      (hK₀.union (t.isCompact_biUnion fun z _ => hLc z)) h2 (φ y) (hD y) (hDφ y) (hLD y)
    refine ⟨𝒜', h4, fun x hx => h5 x ?_, fun x hx χ hχ hxχ => ?_⟩
    · rwa [Finset.set_biUnion_insert, union_comm (L y), ← union_assoc] at hx
    · obtain ⟨χ₁, hχ₁, hx₁, hs₁, he₁⟩ := h3 x hx χ hχ hxχ
      obtain ⟨χ₂, hχ₂, hx₂, hs₂, he₂⟩ := h6 x (.inl hx) χ₁ hχ₁ hx₁
      exact ⟨χ₂, hχ₂, hx₂, hs₂.trans hs₁, fun z hz => (he₂ hz).trans (he₁ (hs₂ hz))⟩

/-- A compact set of a space with plane charts lies under a smooth family of charts. -/
theorem exists_isSmoothFamily_of_isCompact [T2Space X] [LocallyCompactSpace X]
    (hX : HasPlaneCharts X) {K : Set X} (hK : IsCompact K) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ),
      IsSmoothFamily 𝒜 ∧ ∀ x ∈ K, ∃ χ ∈ 𝒜, x ∈ χ.source := by
  obtain ⟨𝒜, h, hc, -⟩ := exists_isSmoothFamily_extend hX (𝒜₀ := ∅)
    (fun e he => absurd he (notMem_empty e)) (K₀ := ∅) isCompact_empty (by simp) hK
  exact ⟨𝒜, h, fun x hx => hc x (.inr hx)⟩

/-- **A compact Hausdorff space with plane charts has a smooth atlas.** -/
theorem exists_smoothAtlas [T2Space X] [CompactSpace X] (hX : HasPlaneCharts X) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph X ℂ),
      IsSmoothFamily 𝒜 ∧ ∀ x, ∃ χ ∈ 𝒜, x ∈ χ.source := by
  simpa using exists_isSmoothFamily_of_isCompact hX (isCompact_univ (X := X))

/-- **Radó's theorem for closed surfaces.** A compact Hausdorff surface without boundary has a
smooth structure. -/
theorem exists_chartedSpace_isManifold_of_surface [T2Space X] [CompactSpace X]
    (h : manifoldInterior 2 X = univ) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs := by
  obtain ⟨𝒜, h𝒜, hcov⟩ := exists_smoothAtlas (hasPlaneCharts_of_manifoldInterior_eq_univ h)
  set r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  choose χ hχ hxχ using hcov
  let to2 : OpenPartialHomeomorph X ℂ → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)) :=
    fun e => e.trans r.toHomeomorph.toOpenPartialHomeomorph
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X :=
    { atlas := to2 '' 𝒜
      chartAt := fun x => to2 (χ x)
      mem_chart_source := fun x => by simp [to2, hxχ x]
      chart_mem_atlas := fun x => mem_image_of_mem _ (hχ x) }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs ?_⟩
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  rintro z hz
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq] at hz
  obtain ⟨hz₁, hz₂⟩ := hz
  have hz₁' : r.symm z ∈ e.target := by simpa [to2] using hz₁
  have hz₂' : e.symm (r.symm z) ∈ e'.source := by simpa [to2] using hz₂
  have hreg := h𝒜 e' he' _ hz₂' e he (e.map_target hz₁')
  rw [e.right_inv hz₁'] at hreg
  exact ((r.contDiff.contDiffAt.comp z (hreg.contDiffAt.comp z r.symm.contDiff.contDiffAt)
    ).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [to2])).contDiffWithinAt

end Canon
