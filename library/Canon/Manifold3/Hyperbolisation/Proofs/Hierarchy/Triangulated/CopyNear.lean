/-
Copies near a homeomorphism of a level, and surfaces least outside its cusp part.
-/
import Canon.Lemmas.TopManifold.SubmanifoldPathConnected
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Manifold3.Hierarchy.Proofs.Bounded.Witness
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies

/-!
# Copies near a given homeomorphism

If a homeomorphism of the component of a datum puts some rims of a surface into an open part of
the cusp part, the surface has a copy with no more rims outside the cusp part than it has outside
that open part.  A rim of a copy inside the cusp part misses its frontier, which crosses the band.
So a least copy of a least surface makes it least for the complexity relative to the part of the
boundary that its homeomorphism puts inside the cusp part.

## Main results

* `Manifold3.Hyperbolisation.exists_isCopy_rimsOutside_le`
* `Manifold3.Hyperbolisation.IsPolyhedralBand.disjoint_outerBoundary_of_rim_subset`
* `Manifold3.Hyperbolisation.cuspComplexity_le_of_minimal_surface`
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex
open NormalSurfaces NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

/-- A compact proper surface has finitely many rims, each compact and open in their union. -/
theorem finite_rims {M : Type} [TopologicalSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSc : IsCompact S)
    (hb : IsClosed (TopManifold.boundary 3 M)) :
    (rims S).Finite ∧ ∀ R ∈ rims S, IsCompact R ∧
      ∃ U, IsOpen U ∧ R ⊆ U ∧ U ∩ (S ∩ TopManifold.boundary 3 M) ⊆ R := by
  have hB : Canon.manifoldBoundary 3 M = TopManifold.boundary 3 M :=
    (TopManifold.boundary_eq_other_of_other hM.toOther).symm
  let T : Set (TopManifold.boundary 3 M) := Subtype.val ⁻¹' S
  have hT : TopManifold.IsProperSubmanifold 2 1 T := hS.preimage_boundary
  have : LocallyPathConnectedSpace T := hT.locallyPathConnectedSpace
  have : CompactSpace T := by
    refine isCompact_iff_compactSpace.1 (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe]
    exact hSc.inter_left hb
  have : DiscreteTopology (ConnectedComponents T) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : Finite (ConnectedComponents T) := finite_of_compact_of_discrete
  let ι : T → M := fun x => x.1.1
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range ι = S ∩ Canon.manifoldBoundary 3 M := by
    rw [hB]
    exact ext fun y => ⟨fun ⟨x, hx⟩ => hx ▸ ⟨x.2, x.1.2⟩, fun hy => ⟨⟨⟨y, hy.2⟩, hy.1⟩, rfl⟩⟩
  have hcomp : ∀ x, ι '' connectedComponent x =
      connectedComponentIn (S ∩ Canon.manifoldBoundary 3 M) (ι x) := fun x => by
    rw [← connectedComponentIn_univ, hι.image_connectedComponentIn_eq, image_univ, hrange]
  refine ⟨(finite_range fun c : ConnectedComponents T =>
      ι '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hrange.ge hy
    exact ⟨ConnectedComponents.mk x, by
      show ι '' _ = _
      rw [connectedComponents_preimage_singleton, hcomp]⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := hrange.ge hy
    rw [← hcomp]
    obtain ⟨U, hU, hUx⟩ :=
      hι.isInducing.isOpen_iff.1 (isOpen_connectedComponent (x := x))
    refine ⟨isClosed_connectedComponent.isCompact.image hι.continuous, U, hU, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hUx.ge hz
    · rintro z ⟨hzU, hz⟩
      rw [← hB] at hz
      obtain ⟨w, rfl⟩ := hrange.ge hz
      exact mem_image_of_mem ι (hUx.le hzU)

/-- An open embedding carries rims to rims. -/
theorem rims_image {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]
    (hY : TopManifold.IsTopologicalManifold 3 Y) (hM : TopManifold.IsTopologicalManifold 3 M)
    {φ : Y → M} (hφ : IsOpenEmbedding φ) (T : Set Y) : rims (φ '' T) = image φ '' rims T := by
  have h : φ '' T ∩ Canon.manifoldBoundary 3 M = φ '' (T ∩ Canon.manifoldBoundary 3 Y) := by
    rw [← TopManifold.boundary_eq_other_of_other hY.toOther,
      ← TopManifold.boundary_eq_other_of_other hM.toOther, ← image_inter_preimage]
    congr 2
    exact ext fun y => TopManifold.mem_boundary_iff_of_isOpenEmbedding hφ y
  simp only [rims, h, image_image]
  exact image_congr fun y _ => (hφ.isEmbedding.image_connectedComponentIn_eq _ y).symm

variable {Inv : LevelProperty} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X]

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] in
/-- A homeomorphism of the component to the polyhedron carries the surface of a copy back to the
surface. -/
theorem image_symm_eq {d : LevelDatum Inv X} {T : Set X} {S : Set d.E}
    (hT : T ⊆ connectedComponent d.point) {g : connectedComponent d.point ≃ₜ d.carrier}
    (hg : g '' (Subtype.val ⁻¹' T) = Subtype.val ⁻¹' S) :
    (fun a : d.carrier => (g.symm a : X)) '' (Subtype.val ⁻¹' S) = T := by
  rw [← hg, image_image]
  simp [inter_eq_right.2 hT, Subtype.image_preimage_coe]

/-- **A copy near a given homeomorphism.** It has no more rims outside the cusp part than the
surface has outside the part that the homeomorphism puts into an open part of the cusp part. -/
theorem exists_isCopy_rimsOutside_le (hor : Canon.IsOrientableManifold 3 X) {S₀ : Set X}
    (hS₀ : IsCompact S₀) (D : Canon.CutFrame S₀) (hw : IsTopologicalHaken.IsWitness S₀)
    (hc : IsConnected S₀) (d : LevelDatum Inv X) (hsub : S₀ ⊆ connectedComponent d.point)
    (g : connectedComponent d.point ≃ₜ d.carrier) {V : Set d.carrier}
    (hV : IsOpen (Subtype.val ⁻¹' V : Set (TopManifold.boundary 3 d.carrier)))
    (hVC : V ⊆ Subtype.val ⁻¹' d.cusp) :
    ∃ S H : Set d.E, IsCopy d S₀ S H ∧
      rimsOutside (Subtype.val ⁻¹' d.cusp : Set d.carrier) (Subtype.val ⁻¹' S) ≤
        rimsOutside (Subtype.val '' (g ⁻¹' V)) S₀ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) X
  have hX : TopManifold.IsTopologicalManifold 3 X := .ofOther hor.1
  have hbX : IsClosed (TopManifold.boundary 3 X) := by
    rw [TopManifold.boundary_eq_modelBoundary]
    exact (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨hfin, hR⟩ := finite_rims hX hw.1 hS₀ hbX
  set Z := ⋃₀ {R ∈ rims S₀ | R ⊆ Subtype.val '' (g ⁻¹' V)}
  obtain ⟨S, H, hb, ht, hQ, hL, g', hg', hgV⟩ := exists_polyhedralBand hor hS₀ D hw hc
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ isConnected_connectedComponent hsub
    d.level.isCompactPolyhedron g d.level.graph
    (d.level.graph_subset.trans (setBoundary_subset _)) d.level.isCompactPolyhedron_frontier
    d.level.frontier_subset d.level.sides d.level.sides_subset_graph
    ((hfin.subset fun _ h => h.1).isCompact_sUnion fun R h => (hR R h.1).1 : IsCompact Z)
    (sUnion_subset fun R h => (rims_spec h.1).2.2.trans inter_subset_left)
    (sUnion_subset fun R h => (rims_spec h.1).2.2.trans (inter_subset_right.trans
      (TopManifold.boundary_eq_other_of_other hX.toOther).ge)) hV
    (fun u ⟨R, hRZ, hu⟩ => by
      obtain ⟨u', hu', e⟩ := hRZ.2 hu
      rwa [← Subtype.ext e])
  refine ⟨S, H, ⟨hb, ht, hQ, hL, g', hg'⟩, ?_⟩
  let φ : d.carrier → X := fun a => g'.symm a
  have hφ : IsOpenEmbedding φ :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp g'.symm.isOpenEmbedding
  have hrims : rims S₀ = image φ '' rims (Subtype.val ⁻¹' S) := by
    rw [← rims_image d.level.isManifold hX hφ, image_symm_eq hsub hg']
  refine ncard_le_ncard_of_injOn (image φ) (fun R hR => ⟨hrims.ge ⟨R, hR.1, rfl⟩, fun hO =>
    hR.2 fun a ha => ?_⟩) hφ.injective.image_injective.injOn (hfin.subset fun _ h => h.1)
  have := hgV (g'.symm a) ⟨φ '' R, ⟨hrims.ge ⟨R, hR.1, rfl⟩, hO⟩, mem_image_of_mem φ ha⟩
  rw [g'.apply_symm_apply] at this
  exact hVC this

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X]

/-- **A rim inside the cusp part misses its frontier**: there the frontier crosses the band, so
what is outside the cusp part would lie on both sides of the rim. -/
theorem IsPolyhedralBand.disjoint_outerBoundary_of_rim_subset {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A C L P S H : Set E} (hl : IsTowerLevel A C L P)
    (hb : IsPolyhedralBand A S H) (hQ : IsTransverseBand S H (C ∩ outerBoundary A C))
    (hout : ∀ x ∈ (Subtype.val ⁻¹' C ∩
        closure (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C) : Set A), ∀ U ∈ 𝓝 x,
      ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsPreconnected (N ∩ (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C)))
    {R : Set A} (hR : R ∈ rims (Subtype.val ⁻¹' S : Set A)) (hRC : R ⊆ Subtype.val ⁻¹' C) :
    Disjoint R (Subtype.val ⁻¹' outerBoundary A C) := by
  have hAc := Canon.GluingSpines.isCompact_of_isCompactPolyhedron hl.isCompactPolyhedron
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have hbA : IsClosed (TopManifold.boundary 3 A) := hl.isManifold.isClosed_boundary
  obtain ⟨-, hRo⟩ := finite_rims hl.isManifold hb.witness.1
    ((Canon.GluingSpines.isCompact_of_isCompactPolyhedron
      hb.surface_isCompactPolyhedron).isClosed.preimage continuous_subtype_val).isCompact hbA
  obtain ⟨-, U₀, hU₀, hRU₀, hU₀R⟩ := hRo R hR
  obtain ⟨c, hc, hc0, hcH⟩ := hb.exists_collar
  have houter : outerBoundary A C =
      closure (Subtype.val '' (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C)) := by
    rw [image_sdiff_preimage]
    rfl
  have hcl : ∀ a : A, (a : E) ∈ outerBoundary A C →
      a ∈ closure (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C) := fun a ha =>
    closure_subtype.2 (houter ▸ ha)
  rw [disjoint_left]
  intro z hzR hzo
  have hzS : z ∈ (Subtype.val ⁻¹' S : Set A) := (rims_spec hR).2.2 hzR |>.1
  set W := c '' (univ ×ˢ Ioo (-1) 1)
  have hzW : z ∈ W := ⟨(⟨z, hzS⟩, 0), ⟨trivial, by norm_num⟩, hc0 _⟩
  obtain ⟨N, hN, hNU, hNpre⟩ := hout z ⟨hRC hzR, hcl z hzo⟩ (U₀ ∩ W)
    ((hU₀.inter (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))).mem_nhds ⟨hRU₀ hzR, hzW⟩)
  obtain ⟨N', hN'N, hN', hzN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hN'
  have hSH : ∀ y t, (c (y, t) : E) ∈ H ↔ t ∈ Icc (0 : ℝ) 1 := fun y t => by
    rw [← hcH, Subtype.val_injective.mem_set_image, hc.injective.mem_set_image]
    rfl
  -- a point of the frontier on a side gives one outside the cusp part there
  have hside : ∀ q ∈ (C ∩ outerBoundary A C) ∩ O, ∀ I : Set ℝ, IsOpen I →
      (∀ y t, (c (y, t) : E) = q → t ∈ Ioo (-1 : ℝ) 1 → t ∈ I) →
      ((N ∩ (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C)) ∩ c '' (univ ×ˢ I)).Nonempty := by
    intro q hq I hI hqI
    let a : A := ⟨q, setBoundary_subset _ (hl.cusp_subset hq.1.1)⟩
    obtain ⟨⟨y, t⟩, ⟨-, ht⟩, hyt⟩ := (hNU (hN'N (show a ∈ _ from hq.2))).2
    have haI : a ∈ c '' (univ ×ˢ I) :=
      ⟨(y, t), ⟨trivial, hqI y t (congrArg Subtype.val hyt) ht⟩, hyt⟩
    obtain ⟨w, ⟨hwO, hwI⟩, hw⟩ := mem_closure_iff.1 (hcl a hq.1.2) _
      ((hO.preimage continuous_subtype_val).inter (hc.isOpenMap _ (isOpen_univ.prod hI)))
      ⟨hq.2, haI⟩
    exact ⟨w, ⟨hN'N hwO, hw⟩, hwI⟩
  have hzQ : (z : E) ∈ (C ∩ outerBoundary A C) ∩ S := ⟨⟨hRC hzR, hzo⟩, hzS⟩
  obtain ⟨q, hqO, hqQ, hqH, hqS⟩ := mem_closure_iff.1 (hQ.2 _ hzQ).1 O hO hzN'
  obtain ⟨q', hq'O, hq'Q, hq'H⟩ := mem_closure_iff.1 (hQ.2 _ hzQ).2 O hO hzN'
  have hp := hside q ⟨hqQ, hqO⟩ (Ioi 0) isOpen_Ioi fun y t e _ => by
    refine lt_of_le_of_ne ((hSH y t).1 (e ▸ hqH)).1 fun h0 => hqS ?_
    subst h0
    rw [← e, hc0]
    exact y.2
  have hm := hside q' ⟨hq'Q, hq'O⟩ (Iio 0) isOpen_Iio fun y t e ht => by
    by_contra h
    exact hq'H (e ▸ (hSH y t).2 ⟨not_lt.1 h, ht.2.le⟩)
  obtain ⟨w, -, ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩, ⟨y', t'⟩, ⟨-, ht'⟩, e⟩ := hNpre _ _
    (hc.isOpenMap _ (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ)))))
    (hc.isOpenMap _ (isOpen_univ.prod (isOpen_Iio (a := (0 : ℝ))))) (fun w hw => by
      obtain ⟨⟨y, t⟩, -, rfl⟩ := (hNU hw.1).2
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact .inr ⟨(y, t), ⟨trivial, h⟩, rfl⟩
      · refine absurd (hRC (hU₀R ⟨(hNU hw.1).1, ?_, hw.2.1⟩)) hw.2.2
        rw [hc0]
        exact y.2
      · exact .inl ⟨(y, t), ⟨trivial, h⟩, rfl⟩) hp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.injective e)
  exact lt_irrefl (0 : ℝ) ((show (0 : ℝ) < _ from ht).trans ht')

variable [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [CompactSpace X]

/-- **A least surface is least outside the cusp part of its least copy**: a cut surface of no
smaller measure has no fewer rims, at the same complexity, outside what the homeomorphism of the
least copy puts inside the cusp part. -/
theorem cuspComplexity_le_of_minimal_surface [ConnectedSpace X]
    (hor : Canon.IsOrientableManifold 3 X) {d : LevelDatum Inv X} {S₀ : Set X} {S H : Set d.E}
    (hcopy : IsCopy d S₀ S H)
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hout : ∀ x ∈ (Subtype.val ⁻¹' d.cusp ∩
        closure (TopManifold.boundary 3 d.carrier \ Subtype.val ⁻¹' d.cusp) : Set d.carrier),
      ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, N ⊆ U ∧
        IsPreconnected (N ∩ (TopManifold.boundary 3 d.carrier \ Subtype.val ⁻¹' d.cusp)))
    {g : connectedComponent d.point ≃ₜ d.carrier}
    (hg : g '' (Subtype.val ⁻¹' S₀) = Subtype.val ⁻¹' S) {U : Set X} (hU : IsCutSurface U)
    (hleast : surfaceMeasure d S₀ ≤ surfaceMeasure d U) :
    cuspComplexity (Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹'
        (d.cusp \ outerBoundary d.carrier d.cusp)))) S₀ ≤
      cuspComplexity (Subtype.val '' (g ⁻¹' (Subtype.val ⁻¹'
        (d.cusp \ outerBoundary d.carrier d.cusp)))) U := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) X
  have hX : TopManifold.IsTopologicalManifold 3 X := .ofOther hor.1
  have huniv : connectedComponent d.point = univ :=
    PreconnectedSpace.connectedComponent_eq_univ _
  refine Prod.Lex.toLex_le_toLex.2 ?_
  rcases (surfaceComplexity_le_of_surfaceMeasure_le hleast).lt_or_eq with hlt | heq
  · exact .inl hlt
  refine .inr ⟨heq, ?_⟩
  obtain ⟨hUs, hUinj, hUc, hUb, -⟩ := id hU
  obtain ⟨DU⟩ := hUs.nonempty_cutFrame
  have hV : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' (d.cusp \ outerBoundary d.carrier d.cusp)) :
      Set (TopManifold.boundary 3 d.carrier)) := by
    rw [show (Subtype.val ⁻¹' (Subtype.val ⁻¹' (d.cusp \ outerBoundary d.carrier d.cusp)) :
        Set (TopManifold.boundary 3 d.carrier)) =
          (fun a : TopManifold.boundary 3 d.carrier => (a.1 : d.E)) ⁻¹'
          (outerBoundary d.carrier d.cusp)ᶜ from ext fun a => ⟨fun h => h.2, fun h =>
            ⟨by_contra fun hC => h (subset_closure ⟨⟨a.1, a.2, rfl⟩, hC⟩), h⟩⟩]
    exact isClosed_closure.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨S', H', hcopy', hle⟩ := exists_isCopy_rimsOutside_le hor hUs.1.isCompact DU
    (isWitness_of_smooth hor hUs hUc hUinj hUb fun _ => hU.not_boundsDiscIn) hUc d
    (huniv ▸ subset_univ _) g hV fun a ha => ha.1
  have hweight := cutWeight_le_of_minimal_surface hmin hleast heq.ge hcopy'
  refine le_trans ?_ ((Prod.Lex.monotone_fst _ _ hweight).trans hle)
  let φ : d.carrier → X := fun a => g.symm a
  have hφ : IsOpenEmbedding φ :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp g.symm.isOpenEmbedding
  have hrims : rims S₀ = image φ '' rims (Subtype.val ⁻¹' S) := by
    rw [← rims_image d.level.isManifold hX hφ, image_symm_eq (huniv ▸ subset_univ _) hg]
  have hfin : (rims (Subtype.val ⁻¹' S : Set d.carrier)).Finite := by
    have : CompactSpace d.carrier := isCompact_iff_compactSpace.1
      (Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron)
    exact (finite_rims d.level.isManifold hcopy.band.witness.1
      ((Canon.GluingSpines.isCompact_of_isCompactPolyhedron
        hcopy.band.surface_isCompactPolyhedron).isClosed.preimage
          continuous_subtype_val).isCompact d.level.isManifold.isClosed_boundary).1
  refine (ncard_le_ncard ?_ ((hfin.subset fun _ h => h.1).image _)).trans
    (ncard_image_le (f := image φ) (hfin.subset fun _ h => h.1))
  intro R₀ hR₀
  obtain ⟨R, hR, rfl⟩ := hrims.le hR₀.1
  refine mem_image_of_mem _ ⟨hR, fun hRC => hR₀.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨g.symm a, ?_, rfl⟩
  show g (g.symm a) ∈ Subtype.val ⁻¹' (d.cusp \ outerBoundary d.carrier d.cusp)
  rw [g.apply_symm_apply]
  exact ⟨hRC ha, fun ho => disjoint_left.1 (hcopy.band.disjoint_outerBoundary_of_rim_subset d.level
    hcopy.transverse_frontier hout hR hRC) ha ho⟩

end Manifold3.Hyperbolisation

end
