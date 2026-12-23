import Canon.Other.Proofs.Lemmas.Manifold.Inward.Push
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Inward pushes reflect compact regions

A member of an inward family is a closed embedding. On a surface, a compact region whose frontier
lies in its image lies in its image altogether: a point off the image is joined to the boundary
outside the image, and the open part of the region meets no boundary point. So the region comes
from one bounded by the preimage of the frontier.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A member of an inward family is a closed embedding. -/
theorem IsInwardFamily.isClosedEmbedding {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ) :
    Topology.IsClosedEmbedding (g s) := by
  obtain ⟨S, hS, hgS⟩ := hg.exists_isCompact s
  have hc := (hg.contMDiff_apply s).continuous
  refine .of_continuous_injective_isClosedMap hc (hg.injective s) fun A hA => ?_
  have hid : ∀ x ∈ closure Sᶜ, g s x = x := fun x hx =>
    closure_minimal (fun y hy => hgS y hy) (isClosed_eq hc continuous_id) hx
  have heq : g s '' A = g s '' (A ∩ S) ∪ (A ∩ closure Sᶜ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyS : y ∈ S
      · exact .inl ⟨y, ⟨hy, hyS⟩, rfl⟩
      · exact .inr (by rw [hgS y hyS]; exact ⟨hy, subset_closure hyS⟩)
    · rintro (⟨y, hy, rfl⟩ | hx)
      · exact ⟨y, hy.1, rfl⟩
      · exact ⟨x, hx.1, hid x hx.2⟩
  rw [heq]
  exact ((hS.inter_left hA).image hc).isClosed.union (hA.inter isClosed_closure)

omit [T2Space M] in
/-- A continuous injection of an open set of a space of the dimension of the manifold has open
image, in the interior. -/
theorem isOpen_image_and_interior_of_injOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hP : finrank ℝ P = finrank ℝ E) {U : Set P} (hU : IsOpen U)
    {f : P → M} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) ∧ ∀ x ∈ U, I.IsInteriorPoint (f x) := by
  have key : ∀ x ∈ U, f '' U ∈ 𝓝 (f x) ∧ I.IsInteriorPoint (f x) := fun x hx => by
    set e := extChartAt I (f x) with he
    set V := U ∩ f ⁻¹' e.source with hV
    have hVo : IsOpen V := hf.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
    let L : E ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq hP.symm
    have hLo : IsOpen ((fun y => L (e (f y))) '' V) :=
      isOpen_image_of_continuousOn_injOn hVo
        (L.continuous.comp_continuousOn ((continuousOn_extChartAt (f x)).comp
          (hf.mono inter_subset_left) fun y hy => hy.2))
        fun a ha b hb hab => hi ha.1 hb.1 (e.injOn ha.2 hb.2 (L.injective hab))
    have hOo : IsOpen ((fun y => e (f y)) '' V) := by
      have : (fun y => e (f y)) '' V = L ⁻¹' ((fun y => L (e (f y))) '' V) := by
        rw [← image_image L (fun y => e (f y)), L.injective.preimage_image]
      rw [this]; exact hLo.preimage L.continuous
    set O := (fun y => e (f y)) '' V
    have hxV : x ∈ V := ⟨hx, mem_extChartAt_source _⟩
    have hOt : O ⊆ e.target := image_subset_iff.2 fun y hy => e.map_source hy.2
    have hint : e (f x) ∈ interior (range I) :=
      interior_maximal (hOt.trans (extChartAt_target_subset_range _)) hOo ⟨x, hxV, rfl⟩
    refine ⟨mem_of_superset (((continuousOn_extChartAt (f x)).isOpen_inter_preimage
      (isOpen_extChartAt_source _) hOo).mem_nhds ⟨hxV.2, x, hxV, rfl⟩) ?_,
      (Skein.isInteriorPoint_iff_extChartAt (mem_extChartAt_source _)).2 hint⟩
    rintro y ⟨hy, w, hw, hwy⟩
    exact ⟨w, hw.1, e.injOn hw.2 hy hwy⟩
  refine ⟨isOpen_iff_mem_nhds.2 ?_, fun x hx => (key x hx).2⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (key x hx).1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- An embedded compact region whose frontier is in the image of a member of an inward family and
whose rest is open and free of boundary points comes from an embedded region. -/
theorem IsInwardFamily.exists_comp_eq {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : K → M} (hf : Topology.IsEmbedding f)
    {S : Set K} (hS : f '' S ⊆ range (g s)) (hopen : IsOpen (f '' Sᶜ))
    (hint : ∀ x ∈ Sᶜ, I.IsInteriorPoint (f x)) :
    ∃ f' : K → M, Topology.IsEmbedding f' ∧ ∀ x, g s (f' x) = f x := by
  have hsub : range f ⊆ range (g s) := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨C, hC, hxC, ⟨b, hbC, hb⟩, hCg⟩ := hg.exists_isPreconnected s _ (.inl hx)
    have hC' : ∀ y ∈ C, y ∉ f '' S := fun y hy hyS => by
      have : y = f x := hCg ⟨hy, hS hyS⟩
      exact hx (this ▸ hS hyS)
    have hxS : x ∈ Sᶜ := fun h => hC' _ hxC ⟨x, h, rfl⟩
    have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    have hbin : b ∈ f '' Sᶜ := by
      by_contra hbn
      obtain ⟨y, hyC, ⟨hy1, hy2⟩⟩ := hC (f '' Sᶜ) (range f)ᶜ hopen hcl.isOpen_compl
        (fun y hy => by
          by_cases hyr : y ∈ range f
          · obtain ⟨z, rfl⟩ := hyr
            exact .inl ⟨z, fun h => hC' _ hy ⟨z, h, rfl⟩, rfl⟩
          · exact .inr hyr)
        ⟨f x, hxC, x, hxS, rfl⟩ ⟨b, hbC, fun ⟨z, hz⟩ => hbn ⟨z, fun h => hC' b hbC ⟨z, h, hz⟩, hz⟩⟩
      exact hy2 (image_subset_range _ _ hy1)
    obtain ⟨z, hz, rfl⟩ := hbin
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hint z hz)
  choose f' hf' using fun x => hsub ⟨x, rfl⟩
  have he : g s ∘ f' = f := funext hf'
  refine ⟨f', ?_, hf'⟩
  have hcont : Continuous f' := by
    rw [(hg.isClosedEmbedding s).isInducing.continuous_iff, he]
    exact hf.continuous
  exact Topology.IsEmbedding.of_comp hcont (hg.isClosedEmbedding s).continuous (he ▸ hf)

end Canon
