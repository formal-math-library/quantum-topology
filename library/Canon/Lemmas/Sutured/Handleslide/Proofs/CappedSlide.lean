/-
A handleslide of balanced diagrams on a capped surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmoothPants
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification
import Canon.Sutured.DiagramMove

/-!
# Handleslides on a capped surface

The pants of a handleslide of balanced diagrams are only topological.  Once the open part of a
capped surface holds them, the smooth circles bound smooth pants inside them, so on the closed
surface the circles before and after form a smooth handleslide off the basepoint.

## Main results

* `Sutured.BalancedDiagram.exists_compact_isSmoothHandleslide`: one family of circles.
* `Sutured.BalancedDiagram.IsHandleslide.exists_capped`: the two diagrams.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A handleslide of smooth circles of the surface that is given in the manifold is, on every
capping around a suitable compact set, a smooth handleslide off the basepoint. -/
theorem exists_compact_isSmoothHandleslide (D : BalancedDiagram γ) {n : ℕ}
    {c c' : Fin n → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hc' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (h : Manifold3.IsCircleHandleslide (range D.inclusion) ∅ (fun i => D.inclusion ∘ c i)
      fun i => D.inclusion ∘ c' i) :
    ∃ K₀ : Set D.Surface, IsCompact K₀ ∧ (∀ i, range (c i) ∪ range (c' i) ⊆ K₀) ∧
      ∀ (K : Set D.Surface), K₀ ⊆ K → ∀ C : D.Capping K,
        FloerAnalysis.IsSmoothHandleslide ({C.base} : Set C.Closed) (fun i => C.map ∘ c i)
          fun i => C.map ∘ c' i := by
  obtain ⟨i, j, hij, hrest, P, hP, hPr, hdis, hcirc⟩ := h
  set ι := D.inclusion
  have hι : IsEmbedding ι := D.isEmbedding
  have hmem : ∀ z, P z ∈ range ι := fun z => (hPr (mem_range_self z)).1
  set P₀ : C(Manifold3.discWithHoles 2, D.Surface) :=
    ⟨fun z => hι.toHomeomorph.symm ⟨P z, hmem z⟩,
      hι.toHomeomorph.symm.continuous.comp (P.continuous.subtype_mk hmem)⟩
  have hP₀ : ∀ z, ι (P₀ z) = P z := fun z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨P z, hmem z⟩)
  have hP₀e : IsEmbedding P₀ := hι.of_comp_iff.1
    (show IsEmbedding (ι ∘ P₀) by rwa [show ι ∘ P₀ = P from funext hP₀])
  have hPim : ∀ A : Set (Manifold3.discWithHoles 2), P '' A = ι '' (P₀ '' A) := fun A => by
    simp only [image_image, hP₀]
  have hpre : ({P₀ '' {z | ‖(z : ℂ)‖ = 3}, P₀ '' {z | ‖(z : ℂ)‖ = 1 / 4},
      P₀ '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set D.Surface)) =
      {range (c i), range (c j), range (c' j)} := by
    simp only [hPim, range_comp] at hcirc
    simpa [image_insert_eq, hι.injective.preimage_image] using
      congrArg (image (preimage ι)) hcirc
  have : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
  refine ⟨range P₀ ∪ ((⋃ l, range (c l)) ∪ ⋃ l, range (c' l)),
    (isCompact_range P₀.continuous).union ((isCompact_iUnion fun l =>
      isCompact_range (hc l).contMDiff.continuous).union (isCompact_iUnion fun l =>
      isCompact_range (hc' l).contMDiff.continuous)), fun l => ?_, fun K hK C => ?_⟩
  · exact (union_subset_union (subset_iUnion (fun l => range (c l)) l)
      (subset_iUnion (fun l => range (c' l)) l)).trans subset_union_right
  have hsrc : range P₀ ∪ ((⋃ l, range (c l)) ∪ ⋃ l, range (c' l)) ⊆ C.map.source :=
    hK.trans C.subset_source
  have hPsrc : ∀ z, P₀ z ∈ C.map.source := fun z => hsrc (Or.inl (mem_range_self z))
  have hcsrc : ∀ l, range (c l) ⊆ C.map.source := fun l =>
    (subset_iUnion (fun l => range (c l)) l).trans
      ((subset_union_left.trans subset_union_right).trans hsrc)
  have hc'src : ∀ l, range (c' l) ⊆ C.map.source := fun l =>
    (subset_iUnion (fun l => range (c' l)) l).trans
      ((subset_union_right.trans subset_union_right).trans hsrc)
  set P₁ : C(Manifold3.discWithHoles 2, C.Closed) :=
    ⟨fun z => C.map (P₀ z), C.map.continuousOn.comp_continuous P₀.continuous hPsrc⟩
  have hP₁ : IsEmbedding P₁ := (P₁.continuous.isClosedEmbedding fun z z' e =>
    hP₀e.injective (C.map.injOn (hPsrc z) (hPsrc z') e)).isEmbedding
  have hP₁im : ∀ A : Set (Manifold3.discWithHoles 2), P₁ '' A = C.map '' (P₀ '' A) := fun A => by
    rw [image_image]
    rfl
  have hsm : ∀ A ∈ ({range (c i), range (c j), range (c' j)} : Set (Set D.Surface)),
      ∃ a : Circle → C.Closed, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧
        range a = C.map '' A := by
    rintro A (rfl | rfl | rfl)
    · exact ⟨_, C.isCapOff.isSmoothEmbedding_comp (hc i) (hcsrc i), range_comp _ _⟩
    · exact ⟨_, C.isCapOff.isSmoothEmbedding_comp (hc j) (hcsrc j), range_comp _ _⟩
    · exact ⟨_, C.isCapOff.isSmoothEmbedding_comp (hc' j) (hc'src j), range_comp _ _⟩
  obtain ⟨a₀, ha₀, hr₀⟩ := hsm _ (hpre.subset (mem_insert _ _))
  obtain ⟨a₁, ha₁, hr₁⟩ := hsm _ (hpre.subset (mem_insert_of_mem _ (mem_insert _ _)))
  obtain ⟨a₂, ha₂, hr₂⟩ := hsm _ (hpre.subset
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  obtain ⟨g, hg⟩ := C.exists_isOfType
  obtain ⟨U, Q, hU, hsub, hQi, hQ, hQ', hq3, hq0, hq1, hQP⟩ :=
    FloerAnalysis.MOV.exists_smoothPants hg hP₁ (c := ![a₀, a₁, a₂])
      (fun l => by fin_cases l <;> assumption)
      ((hP₁im _).trans hr₀.symm) ((hP₁im _).trans hr₁.symm) ((hP₁im _).trans hr₂.symm)
  refine ⟨Equiv.refl _, i, j, hij, fun l hl => ?_, U, Q, hU, hsub, hQi, hQ, hQ', ?_,
    fun l hli hlj => ?_, ?_⟩
  · have hl' : range (c' l) = range (c l) := hι.injective.image_injective (by
      rw [← range_comp, ← range_comp]
      exact hrest l hl)
    simp only [Equiv.refl_apply, range_comp, hl']
  · refine disjoint_singleton_right.2 fun hb => C.base_notMem ?_
    obtain ⟨z, hz⟩ := hQP hb
    exact hz ▸ C.map.map_source (hPsrc z)
  · refine Disjoint.mono_left hQP (disjoint_left.2 ?_)
    rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
    have he := C.map.injOn (hcsrc l (mem_range_self u)) (hPsrc z) hu
    exact disjoint_left.1 (hdis l hli hlj) (mem_range_self z)
      ⟨u, (congrArg ι he).trans (hP₀ z)⟩
  · rw [hq3, hq0, hq1]
    simpa [image_insert_eq, range_comp, hr₀, hr₁, hr₂] using
      congrArg (image (image C.map)) hpre

/-- **A handleslide on a capped surface.**  The surface of the old diagram is that of the new one
through an orientation preserving diffeomorphism over the manifold, and on every capping of the
new diagram around a suitable compact set one family slides smoothly off the basepoint and the
other keeps its circles. -/
theorem IsHandleslide.exists_capped {D D' : BalancedDiagram γ} (h : IsHandleslide D D') :
    ∃ (hs : D'.size = D.size) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      FloerAnalysis.IsOrientationPreservingOn e univ ∧
      (∀ x, D'.inclusion (e x) = D.inclusion x) ∧
      ∃ K₀ : Set D'.Surface, IsCompact K₀ ∧
        (∀ i, range (e ∘ D.lower i) ∪ range (e ∘ D.upper i) ⊆ K₀) ∧
        ∀ (K : Set D'.Surface), K₀ ⊆ K → ∀ C : D'.Capping K,
          (FloerAnalysis.IsSmoothHandleslide ({C.base} : Set C.Closed)
              (fun i => C.map ∘ e ∘ D.lower i) C.lower ∧
            ∀ i, range (C.upper (Fin.cast hs.symm i)) = range (C.map ∘ e ∘ D.upper i)) ∨
          (FloerAnalysis.IsSmoothHandleslide ({C.base} : Set C.Closed)
              (fun i => C.map ∘ e ∘ D.upper i) C.upper ∧
            ∀ i, range (C.lower (Fin.cast hs.symm i)) = range (C.map ∘ e ∘ D.lower i)) := by
  obtain ⟨hs, hrange, hmove⟩ := h
  obtain ⟨e, hor, he⟩ := exists_diffeomorph_of_range_eq D D' hrange
  refine ⟨hs, e, hor, he, ?_⟩
  -- one family
  have key : ∀ (a : Fin D.size → Circle → D.Surface) (a' : Fin D'.size → Circle → D'.Surface),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) →
      Manifold3.IsCircleHandleslide (range D.inclusion) ∅ (fun i => D.inclusion ∘ a i)
        (fun i => D'.inclusion ∘ a' (Fin.cast hs.symm i)) →
      ∃ K₀ : Set D'.Surface, IsCompact K₀ ∧ (∀ i, range (e ∘ a i) ⊆ K₀) ∧
        ∀ (K : Set D'.Surface), K₀ ⊆ K → ∀ C : D'.Capping K,
          FloerAnalysis.IsSmoothHandleslide ({C.base} : Set C.Closed)
            (fun i => C.map ∘ e ∘ a i) fun i => C.map ∘ a' i := by
    intro a a' ha ha' hh
    have hcomp : (fun i => D'.inclusion ∘ e ∘ a i) = fun i => D.inclusion ∘ a i :=
      funext fun i => funext fun u => he (a i u)
    obtain ⟨K₀, hK₀, hsub, hslide⟩ := exists_compact_isSmoothHandleslide D'
      (c := fun i => e ∘ a i) (c' := fun i => a' (Fin.cast hs.symm i))
      (fun i => (ha i).diffeomorph_comp e) (fun i => ha' _) (by rwa [hrange, hcomp])
    refine ⟨K₀, hK₀, fun i => subset_union_left.trans (hsub i), fun K hK C => ?_⟩
    obtain ⟨σ, i, j, hij, hrest, hpants⟩ := hslide K hK C
    exact ⟨σ.trans (finCongr hs.symm), i, j, hij, hrest, hpants⟩
  -- the family that stays
  have hstay : ∀ (a : Fin D.size → Circle → D.Surface) (a' : Fin D'.size → Circle → D'.Surface),
      (∀ i, range (D'.inclusion ∘ a' (Fin.cast hs.symm i)) = range (D.inclusion ∘ a i)) →
      ∀ i, range (a' (Fin.cast hs.symm i)) = range (e ∘ a i) := fun a a' h i =>
    D'.isEmbedding.injective.image_injective (by
      rw [← range_comp, ← range_comp, h i]
      exact congrArg range (funext fun u => (he (a i u)).symm))
  have hcpt : ∀ a : Fin D.size → Circle → D.Surface, (∀ i, Continuous (a i)) →
      IsCompact (⋃ i, range (e ∘ a i)) := fun a ha =>
    isCompact_iUnion fun i => isCompact_range (e.continuous.comp (ha i))
  rcases hmove with ⟨hslide, hup⟩ | ⟨hslide, hlow⟩
  · obtain ⟨K₀, hK₀, hsub, hC⟩ :=
      key D.lower D'.lower D.lower_isSmoothEmbedding D'.lower_isSmoothEmbedding hslide
    refine ⟨K₀ ∪ ⋃ i, range (e ∘ D.upper i),
      hK₀.union (hcpt _ fun i => (D.upper_isSmoothEmbedding i).contMDiff.continuous), fun i => ?_,
      fun K hK C => Or.inl ⟨hC K (subset_union_left.trans hK) C, fun i => ?_⟩⟩
    · exact union_subset ((hsub i).trans subset_union_left)
        ((subset_iUnion (fun l => range (e ∘ D.upper l)) i).trans subset_union_right)
    · rw [Capping.upper, range_comp, hstay D.upper D'.upper hup i, ← range_comp]
  · obtain ⟨K₀, hK₀, hsub, hC⟩ :=
      key D.upper D'.upper D.upper_isSmoothEmbedding D'.upper_isSmoothEmbedding hslide
    refine ⟨K₀ ∪ ⋃ i, range (e ∘ D.lower i),
      hK₀.union (hcpt _ fun i => (D.lower_isSmoothEmbedding i).contMDiff.continuous), fun i => ?_,
      fun K hK C => Or.inr ⟨hC K (subset_union_left.trans hK) C, fun i => ?_⟩⟩
    · exact union_subset ((subset_iUnion (fun l => range (e ∘ D.lower l)) i).trans
        subset_union_right) ((hsub i).trans subset_union_left)
    · rw [Capping.lower, range_comp, hstay D.lower D'.lower hlow i, ← range_comp]

end Sutured.BalancedDiagram
