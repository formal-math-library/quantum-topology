/-
A flat surface in space is made smooth by a homeomorphism with small support.
-/
import Canon.Lemmas.Links2.RegularDomain.FirstCoordinate
import Canon.Lemmas.Manifold3.FlatSeparation
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Main
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SpaceLevels

/-!
# Locally flat surfaces in space can be made smooth

A closed locally flat surface in a three-dimensional vector space, smooth off a compact set, is made
smooth by a homeomorphism with compact support in a given neighbourhood of the set.

## Main results

* `SurfaceSmoothing.exists_homeomorph_isHypersurface`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace SurfaceSmoothing

open FurtherNotions TopManifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where the boundary of a closed set is flat and the zero set of a regular equation, the set is a
smooth half-space. -/
theorem isSmoothSideAt_of_flatSide {P : Set E3} (hP : IsClosed P) {x : E3}
    (hx : IsFlatSideAt 2 P x) {U : Set E3} {f : E3 → ℝ} (hU : IsOpen U) (hxU : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ y ∈ U, y ∈ frontier P ↔ f y = 0) (hdf : fderiv ℝ f x ≠ 0) :
    Manifold.IsSmoothSideAt 3 P x := by
  obtain ⟨R, hR, hRU, hpos, hneg⟩ := exists_isPreconnected_sides (hU.mem_nhds hxU)
    (hf.contDiffAt (hU.mem_nhds hxU)) hdf
  have hcase : ∀ T ⊆ R, IsPreconnected T → (∀ y ∈ T, f y ≠ 0) → T ⊆ interior P ∨ T ⊆ Pᶜ := by
    intro T hT hTc hT0
    refine isPreconnected_iff_subset_of_disjoint.1 hTc _ _ isOpen_interior hP.isOpen_compl
      (fun y hy => ?_) ?_
    · by_contra h
      rw [mem_union, not_or, notMem_compl_iff] at h
      exact hT0 y hy ((hz y (hRU (hT hy))).1 ⟨subset_closure h.2, h.1⟩)
    · rw [eq_empty_iff_forall_notMem]
      exact fun y hy => hy.2.2 (interior_subset hy.2.1)
  have h0P : ∀ y ∈ R, f y = 0 → y ∈ P := fun y hy h0 => hP.frontier_subset ((hz y (hRU hy)).2 h0)
  have hx0 : f x = 0 := (hz x hxU).1 hx.mem_frontier
  obtain ⟨g, hg, hgd, hgx, hgP⟩ : ∃ g : E3 → ℝ, ContDiffOn ℝ ∞ g U ∧ fderiv ℝ g x ≠ 0 ∧
      g x = 0 ∧ ∀ y ∈ R, y ∈ P ↔ 0 ≤ g y := by
    rcases hcase _ inter_subset_left hpos fun y hy => ne_of_gt hy.2 with h1 | h1 <;>
      rcases hcase _ inter_subset_left hneg fun y hy => ne_of_lt hy.2 with h2 | h2
    · refine absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset hR fun y hy => ?_))
        hx.mem_frontier.2
      rcases lt_trichotomy (f y) 0 with h | h | h
      exacts [interior_subset (h2 ⟨hy, h⟩), h0P y hy h, interior_subset (h1 ⟨hy, h⟩)]
    · refine ⟨f, hf, hdf, hx0, fun y hy => ?_⟩
      rcases lt_trichotomy (f y) 0 with h | h | h
      exacts [iff_of_false (h2 ⟨hy, h⟩) h.not_ge, iff_of_true (h0P y hy h) h.ge,
        iff_of_true (interior_subset (h1 ⟨hy, h⟩)) h.le]
    · refine ⟨-f, hf.neg, by rwa [fderiv_neg, neg_ne_zero], neg_eq_zero.2 hx0, fun y hy => ?_⟩
      rw [Pi.neg_apply, neg_nonneg]
      rcases lt_trichotomy (f y) 0 with h | h | h
      exacts [iff_of_true (interior_subset (h2 ⟨hy, h⟩)) h.le, iff_of_true (h0P y hy h) h.le,
        iff_of_false (h1 ⟨hy, h⟩) h.not_ge]
    · refine absurd (mem_interior_iff_mem_nhds.2 (mem_of_superset hR fun y hy => ?_))
        hx.closure_compl.mem_frontier.2
      rcases lt_trichotomy (f y) 0 with h | h | h
      · exact subset_closure (h2 ⟨hy, h⟩)
      · have := (hz y (hRU hy)).2 h
        rw [frontier_eq_closure_inter_closure] at this
        exact this.2
      · exact subset_closure (h1 ⟨hy, h⟩)
  obtain ⟨e, he, hxe, heR, hef⟩ := Manifold.exists_mem_maximalAtlas_apply_zero_eq
    (isOpen_interior : IsOpen (interior R)) (mem_interior_iff_mem_nhds.2 hR)
    (contMDiffOn_iff_contDiffOn.2 (hg.mono (interior_subset.trans hRU)))
    (by rwa [mfderiv_eq_fderiv])
  refine ⟨e, he, hxe, (hef x hxe).trans hgx, fun y hy => ?_⟩
  rw [mem_ofPred_eq, hef y hy, hgP y (interior_subset (heR hy))]

/-- The boundary of a smooth half-space is a smooth surface. -/
private theorem exists_equation_of_isSmoothSideAt {P : Set E3} {x : E3}
    (h : Manifold.IsSmoothSideAt 3 P x) : ∃ (U : Set E3) (f : E3 → ℝ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ y ∈ U, y ∈ frontier P ↔ f y = 0) ∧ fderiv ℝ f x ≠ 0 := by
  obtain ⟨φ, hφ, hxφ, h0, hP⟩ := h
  have hc : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hf : ContDiffOn ℝ ∞ (fun y => φ y 0) φ.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hc
  refine ⟨φ.source, fun y => φ y 0, φ.open_source, hxφ, hf, fun y hy => ?_, fun hd => ?_⟩
  · have := hP.frontier hy
    rw [frontier_halfSpace] at this
    exact this.symm.trans (by simp [eq_comm])
  · have hs : ContDiffOn ℝ ∞ φ.symm φ.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
    have h1 := ((hs.contDiffAt (φ.open_target.mem_nhds (φ.map_source hxφ))).differentiableAt
      (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => φ y 0) (fderiv ℝ (fun y => φ y 0) x) (φ.symm (φ x)) := by
      rw [φ.left_inv hxφ]
      exact ((hf.contDiffAt (φ.open_source.mem_nhds hxφ)).differentiableAt (by simp)).hasFDerivAt
    have h3 := (h2.comp (φ x) h1).unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hxφ)) fun v hv =>
          congrArg (fun w : E3 => w 0) (φ.right_inv hv)))
    have := congrArg (fun A : E3 →L[ℝ] ℝ => A (EuclideanSpace.single 0 1)) h3
    simp [hd] at this

private theorem exists_homeomorph_aux {S B W : Set E3} (hS : IsClosed S)
    (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) (hB : IsCompact B) (hW : IsOpen W) (hBW : B ⊆ W)
    (hs : IsHypersurface (S \ B)) : ∃ (g : E3 ≃ₜ E3) (C : Set E3), IsCompact C ∧ C ⊆ W ∧
      (∀ x ∉ C, g x = x) ∧ IsHypersurface (g '' S) := by
  obtain ⟨P, hP, rfl, hflat⟩ := exists_flatSide_of_simplyConnected
    (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) hS h
  obtain ⟨g, C, hC, hCW, hgC, hg⟩ := Manifold3.exists_homeomorph_isSmoothSideAt hP hflat hB hW hBW
    fun x hx hxB => by
      obtain ⟨U, f, hU, hxU, hf, hz, hd⟩ := hs x ⟨hx, hxB⟩
      refine isSmoothSideAt_of_flatSide hP (hflat x hx) (hU.inter hB.isClosed.isOpen_compl)
        ⟨hxU, hxB⟩ (hf.mono inter_subset_left) (fun y hy => ?_) hd
      rw [← hz y hy.1]
      exact (and_iff_left hy.2).symm
  refine ⟨g, C, hC, hCW, hgC, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [g.image_frontier]
  exact exists_equation_of_isSmoothSideAt (hg x hx)

private theorem isHypersurface_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) {S : Set E} (hS : IsHypersurface S) :
    IsHypersurface (L '' S) := by
  rw [show L '' S = L.symm ⁻¹' S from L.toEquiv.image_eq_preimage_symm S]
  exact hS.preimage L.symm.contDiff fun x => by
    rw [L.symm.fderiv]
    exact L.symm.surjective

/-- **A locally flat surface in space is made smooth near a compact set.**  A closed locally flat
surface in a three-dimensional vector space, smooth off a compact set, becomes smooth by a
homeomorphism with compact support in a given neighbourhood of the set. -/
theorem exists_homeomorph_isHypersurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 3) {S B W : Set E} (hS : IsClosed S)
    (h : ∀ x ∈ S, HasFlatChartAt 3 2 S x) (hB : IsCompact B) (hW : IsOpen W) (hBW : B ⊆ W)
    (hs : IsHypersurface (S \ B)) : ∃ (g : E ≃ₜ E) (C : Set E), IsCompact C ∧ C ⊆ W ∧
      (∀ x ∉ C, g x = x) ∧ IsHypersurface (g '' S) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let L : E ≃L[ℝ] E3 := .ofFinrankEq (by simp [hE])
  obtain ⟨g, C, hC, hCW, hgC, hg⟩ := exists_homeomorph_aux (S := L '' S) (B := L '' B) (W := L '' W)
    (L.toHomeomorph.isClosedMap _ hS) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (h x hx).image_homeomorph L.toHomeomorph) (hB.image L.continuous)
    (L.toHomeomorph.isOpenMap _ hW) (image_mono hBW) (by
      rw [← image_sdiff L.injective]
      exact isHypersurface_image L hs)
  refine ⟨(L.toHomeomorph.trans g).trans L.symm.toHomeomorph, L.symm '' C,
    hC.image L.symm.continuous, ?_, fun x hx => ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hCW hy
    rwa [L.symm_apply_apply]
  · have : L x ∉ C := fun h => hx ⟨_, h, L.symm_apply_apply x⟩
    show L.symm (g (L x)) = x
    rw [hgC _ this, L.symm_apply_apply]
  · have := isHypersurface_image L.symm hg
    rwa [image_image, image_image] at this

end SurfaceSmoothing
