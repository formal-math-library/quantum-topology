import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CirclePush
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingPosition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ParallelSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CircleInjective
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceClosure
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PushPosition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RegionClosed
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RimRegionClosed
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.OfPosition
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# The position of a surface in a closed manifold

In a closed orientable manifold in which spheres bound balls let a homeomorphism induce the identity
on the group, along a track, and let a connected π₁-injective surface be given that is no sphere.
An isotopy makes the image cross the surface in circles, then removes those that bound discs, then
all of them by pushes across product regions, the manifold being read as a side without edge. An
image that misses the surface is parallel to it, as the track carries a piece over the surface to
one with the same stabiliser, and is pushed onto it.

Route: Waldhausen's proof, the extremal piece being found in the tree of the surface and the region
that it cuts off in the universal cover.

## Main results

* `Canon.exists_crossing_image_closed`
* `Canon.exists_crossing_isPi1Injective`
* `Canon.exists_image_eq_of_disjoint`
* `Canon.exists_isIsotopicToIdRel_image_eq_closed`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A surface without boundary and its image under a homeomorphism have plane charts. -/
private theorem hasPlaneCharts_closed_surface {X : Type} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hint : manifoldInterior 2 S = univ) (g : X ≃ₜ X) :
    HasPlaneCharts ↥(S ∩ univ) ∧ HasPlaneCharts ↥(g '' S ∩ univ) := by
  have hY : HasPlaneCharts ↥(S ∩ univ) := fun z => by
    obtain ⟨c, hc⟩ := hasPlaneCharts_of_manifoldInterior_eq_univ hint ⟨z.1, z.2.1⟩
    refine ⟨(Homeomorph.setCongr (inter_univ S)).toOpenPartialHomeomorph.trans c, ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨trivial, hc⟩
  have h1 := hasPlaneCharts_image_sdiff hY isClosed_empty g (fun x => iff_of_true trivial trivial)
  rw [sdiff_empty] at h1
  exact ⟨hY, h1⟩

/-- In a closed manifold an isotopy makes a smooth surface and its image cross in circles. -/
theorem exists_crossing_image_closed {S : Set M}
    (hS : letI := spaceHalfCharts M; haveI := isManifold_spaceHalfCharts M
      IsSmoothTwoSidedSurface S) (f : M ≃ₜ M) :
    ∃ ψ : M ≃ₜ M, IsIsotopicToIdRel ∅ ψ ∧ Nonempty (Crossing S (ψ '' (f '' S)) univ) ∧
      ∀ p ∈ S ∩ ψ '' (f '' S) ∩ univ, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ S ∩ ψ '' (f '' S) ∩ univ := by
  obtain ⟨φ₁, hφ₁, -, hreg⟩ := Smoothing.exists_isIsotopicToIdRel_regular f (K := ∅) isCompact_univ
    isClosed_empty (empty_subset _) isOpen_univ subset_rfl
  let := spaceHalfCharts M
  have := isManifold_spaceHalfCharts M
  have hint : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hbd : manifoldBoundary 3 M = ∅ := manifoldBoundary_eq_empty_iff.2 hint
  let D : M ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ M :=
    { toEquiv := Equiv.refl M
      contMDiff_toFun := contMDiff_id_of_halfSpace _ _
      contMDiff_invFun := contMDiff_id_to_halfSpace _ _ }
  have hfs : ∀ x ∉ (𝓡∂ 3).boundary M, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (φ₁.trans f) x :=
    fun x _ => ((D.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := M) (hreg (.inl (mem_univ x)))).comp
      (K := 𝓡∂ 3) (P := M) (D.symm.isLocalDiffeomorph _)
  obtain ⟨c, ρ, τ, g, Φ, φ, -, -, -, -, -, hΦc, hΦb, hΦ0, hΦ1, -, -, X, harcs, -⟩ :=
    exists_crossing_position hS hfs (V₀ := ∅) isOpen_empty hbd.le fun _ h => h.elim
  have hφ : IsIsotopicToIdRel ∅ φ :=
    IsIsotopicToIdRel.of_bijective Φ hΦc hΦb hΦ0 hΦ1 fun _ _ h => h.elim
  refine ⟨(f.symm.trans (φ₁.trans f)).trans φ.symm,
    ((hφ₁.conj f).mono (empty_subset _)).trans hφ.symm, ?_⟩
  have hF : IsOpenEmbedding fun x : manifoldInterior 3 M => φ.symm x :=
    φ.symm.isOpenEmbedding.comp isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  obtain ⟨C, -⟩ := X.exists_map isOpen_manifoldInterior hF
  rw [hint, inter_univ, inter_univ, image_univ_of_surjective φ.symm.surjective] at C
  have hT : ((f.symm.trans (φ₁.trans f)).trans φ.symm) '' (f '' S) =
      φ.symm '' ((φ₁.trans f) '' S) := by
    rw [← image_comp, ← image_comp]
    exact congrArg (· '' S) (funext fun x => by simp)
  rw [hT]
  rw [show φ.symm '' (φ '' S) = S from φ.toEquiv.symm_image_image S] at C
  refine ⟨⟨C⟩, fun q hq => ?_⟩
  have hc : IsCompact (φ '' S ∩ (φ₁.trans f) '' S ∩ manifoldInterior 3 M) := by
    rw [hint, inter_univ]
    exact (φ.isClosedMap S hS.1).isCompact.inter_right
      ((φ₁.trans f).isClosedMap S hS.1)
  obtain ⟨y, hy, hyq⟩ := hq.1.2
  obtain ⟨γ, hγ, ⟨z, hz⟩, hr⟩ := harcs.exists_circle_mem hc (p := φ q)
    ⟨⟨mem_image_of_mem φ hq.1.1, by rw [← hyq, φ.apply_symm_apply]; exact hy⟩,
      hint ▸ mem_univ _⟩
  refine ⟨(φ.symm : C(M, M)).comp γ, φ.symm.injective.comp hγ, ⟨z, by simp [hz]⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨⟨⟨u, hu, huw⟩, hw⟩, -⟩ := hr (mem_range_self w)
  exact ⟨⟨by simpa [← huw] using hu, mem_image_of_mem _ hw⟩, mem_univ _⟩

/-- In a closed orientable manifold in which spheres bound balls an isotopy carries the image of a
connected π₁-injective surface, no sphere, onto it, if the two miss each other and the map has a
loop track. -/
theorem exists_image_eq_of_disjoint [ConnectedSpace M] (hor : IsOrientableManifold 3 M)
    (hB : Chartwise.SpheresBoundBalls (univ : Set M)) {S : Set M} (hts : IsTwoSided S)
    (hSc : IsCompact S) (hint : manifoldInterior 2 S = univ) (hconn : IsConnected S)
    (hinj : IsPi1Injective S) (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : E3) 1)) {x₀ : M}
    {g : M ≃ₜ M} {p : Quotient x₀ (g x₀)} (hp : IsLoopTrack (g : C(M, M)) p)
    (hd : S ∩ g '' S = ∅) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ φ '' (g '' S) = S := by
  let := spaceHalfCharts M
  have := isManifold_spaceHalfCharts M
  have := hor.1.secondCountable
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 3) (M := M)
  have hirr : IsIrreducible M :=
    (hB.isIrreducible o isOpen_univ).of_homeomorph (Homeomorph.Set.univ M)
  obtain ⟨C, rfl⟩ := hts.exists_twoSidedCut hSc
  obtain ⟨D, hD⟩ := (hts.image g).exists_twoSidedCut (hSc.image g.continuous)
  let d : C.surface ≃ₜ D.surface := (g.image C.surface).trans (Homeomorph.setCongr hD.symm)
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace D.surface := d.surjective.connectedSpace d.continuous
  obtain ⟨s, hs⟩ := hconn.nonempty
  have hW : MapsTo g C.surface D.surface := fun x hx => hD.ge ⟨x, hx, rfl⟩
  let e : Piece x₀ C.surface := Piece.of hs (qmk (PathConnectedSpace.somePath x₀ s))
  obtain ⟨φ, hφ, hφS⟩ := TwoSidedCut.exists_isIsotopicToIdRel_of_parallel hor hirr
    (fun x => hirr.subsingleton_piTwo hor x) C D
    (by rw [disjoint_iff_inter_eq_empty, hD, hd]) hint
    (by rw [← image_manifoldInterior d, hint, image_univ_of_surjective d.surjective])
    hinj (hD ▸ hinj.image g) hsph
    ⟨fun k => hsph.false (d.trans k)⟩ (e := e) (e' := Piece.push hp hW e) (by
      ext γ
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Piece.push_smul]
      exact ((Piece.bijective_push hp hD.symm).1.eq_iff).symm)
  exact ⟨φ, hφ, hD ▸ hφS⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The fundamental group of a compact connected two-sided surface without boundary in an orientable
3-manifold is torsion-free. -/
theorem TwoSidedCut.isMulTorsionFree_fundamentalGroup (C : TwoSidedCut M)
    [ConnectedSpace C.surface] (hor : IsOrientableManifold 3 M)
    (hint : manifoldInterior 2 C.surface = univ) (s : C.surface) :
    IsMulTorsionFree (FundamentalGroup C.surface s) := by
  have hX := C.isOrientableManifold_surface hor hint
  have := hX.1.secondCountable
  have := hX.1.t2Space
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hX.isSmoothlyOrientable (n := 2) (M := C.surface)
  exact (isMulTorsionFree_and_noncommutingPairsFree_of_surface finrank_euclideanSpace_fin
    (fun y => BoundarylessManifold.isInteriorPoint) o s).1

omit [CompactSpace M] in
/-- In a closed manifold in which spheres bound balls an isotopy moves the image of a connected
π₁-injective surface, no sphere, crossed by it in circles so that these become π₁-injective. -/
theorem exists_crossing_isPi1Injective (hor : IsOrientableManifold 3 M)
    (hB : Chartwise.SpheresBoundBalls (univ : Set M)) {S : Set M} (hts : IsTwoSided S)
    (hSc : IsCompact S) (hint : manifoldInterior 2 S = univ) (hconn : IsConnected S)
    (hinj : IsPi1Injective S) (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : E3) 1)) (g : M ≃ₜ M)
    (C : Crossing S (g '' S) univ) (hcirc : ∀ p ∈ S ∩ g '' S ∩ univ,
      ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ g '' S ∩ univ) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ Nonempty (Crossing S (φ '' (g '' S)) univ) ∧
      (∀ p ∈ S ∩ φ '' (g '' S) ∩ univ, ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧
        range γ ⊆ S ∩ φ '' (g '' S) ∩ univ) ∧
      IsPi1Injective (S ∩ φ '' (g '' S)) := by
  have := hor.1.secondCountable
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 3) (M := M)
  obtain ⟨C₀, rfl⟩ := hts.exists_twoSidedCut hSc
  have : ConnectedSpace C₀.surface := isConnected_iff_connectedSpace.1 hconn
  set S := C₀.surface
  obtain ⟨hY, hTY⟩ := hasPlaneCharts_closed_surface hint g
  have hTconn : IsPreconnected (g '' S) := hconn.isPreconnected.image g g.continuous.continuousOn
  have hTcl : IsClosed (g '' S) := (hSc.image g.continuous).isClosed
  have hr : Chartwise.DiscsRetreat univ (g '' S ∩ univ) := by
    refine Chartwise.discsRetreat_of_isPi1Injective
      (G := (Homeomorph.Set.univ M).symm '' (g '' S)) ?_ ((hinj.image g).image _)
    rw [← image_comp, inter_univ]
    exact (image_id _).symm
  have hns : ∀ x ∈ g '' S ∩ univ, IsCompact (connectedComponentIn (g '' S ∩ univ) x) →
      ¬ IsSimplyConnected (connectedComponentIn (g '' S ∩ univ) x) := by
    rintro x hx - hsc
    rw [inter_univ, hTconn.connectedComponentIn hx.1] at hsc
    have hSs := (g.isSimplyConnected_image.1 hsc).simplyConnectedSpace
    obtain ⟨y, hy⟩ := hconn.nonempty
    have := C₀.infinite_fundamentalGroup hor hint hsph ⟨y, hy⟩
    exact not_subsingleton (FundamentalGroup S ⟨y, hy⟩) inferInstance
  obtain ⟨K, ψ, -, -, hψ, ⟨C₁, -⟩, hcirc₁, hno⟩ := C.exists_push_circles o isOpen_univ isOpen_univ
    subset_rfl hB hY hTY (by rw [hTcl.closure_eq]; exact inter_subset_left) hcirc hr hns
  refine ⟨ψ, hψ.mono (empty_subset _), ⟨C₁⟩, hcirc₁, ?_⟩
  refine IsPi1Injective.of_circles_of_no_disc hinj (C₀.isMulTorsionFree_fundamentalGroup hor hint)
    inter_subset_left (fun x hx => ?_) fun ⟨F, hF, hFm, hFi, hFe⟩ => hno ⟨F, hF,
      fun z hz => ⟨hFm hz, trivial⟩, hFi, hFe.trans inter_subset_right⟩
  obtain ⟨γ, hγ, hxγ, hr'⟩ := hcirc₁ x ⟨hx, trivial⟩
  refine ⟨γ, hγ, hxγ, hr'.trans inter_subset_left, ?_⟩
  exact (C₁.isClopen_of_mem_circlesIn hY (c := range γ) ⟨γ, hγ, rfl, hr'⟩).preimage
    (f := fun w : ↥(S ∩ ψ '' (g '' S)) => (⟨w.1, w.2, trivial⟩ : ↥(S ∩ ψ '' (g '' S) ∩ univ)))
    (by fun_prop)

/-- In a closed manifold, read as a side without edge, a position with common points of a connected
π₁-injective surface, no sphere, and its image under a map with a loop track loses some circles and
gains none by a push across a product region. -/
theorem exists_push_of_loopTrack [ConnectedSpace M] (hor : IsOrientableManifold 3 M)
    (hB : Chartwise.SpheresBoundBalls (univ : Set M)) {h : M → ℝ} (hh : Continuous h)
    (hall : ∀ x, 0 < h x) {S : Set {x // 0 ≤ h x}} (hts : IsTwoSided S) (hSc : IsCompact S)
    (hint : manifoldInterior 2 S = univ) (hconn : IsConnected S) (hSinj : IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : E3) 1)) {b : {x // 0 ≤ h x}}
    {g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}} {p : Quotient b (g b)}
    (hp : IsLoopTrack (g : C({x // 0 ≤ h x}, {x // 0 ≤ h x})) p)
    (hpos : IsEdgePosition h S (g '' S))
    (hinj : IsPi1Injective ((S ∩ g '' S) \ {x | h x.1 = 0}))
    (hne : ((S ∩ g '' S) \ {x | h x.1 = 0}).Nonempty) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      IsEdgePosition h S (φ '' (g '' S)) ∧ ∃ W : Set {x // 0 ≤ h x},
        IsClopen (Subtype.val ⁻¹' W : Set ↥((S ∩ g '' S) \ {x | h x.1 = 0})) ∧
        (W ∩ ((S ∩ g '' S) \ {x | h x.1 = 0})).Nonempty ∧
        (S ∩ φ '' (g '' S)) \ {x | h x.1 = 0} =
          ((S ∩ g '' S) \ {x | h x.1 = 0}) \ W := by
  have := hor.1.secondCountable
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 3) (M := M)
  let e : {x // 0 ≤ h x} ≃ₜ M :=
    (Homeomorph.setCongr (eq_univ_of_forall fun x => (hall x).le)).trans (Homeomorph.Set.univ M)
  have : SecondCountableTopology {x // 0 ≤ h x} := e.isInducing.secondCountableTopology
  have hMint : manifoldInterior 3 {x // 0 ≤ h x} = univ := by
    rw [← image_manifoldInterior e.symm, manifoldInterior_eq_univ_of_chartedSpace,
      image_univ_of_surjective e.symm.surjective]
  have hM := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hMint
  have hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0} := by
    rw [manifoldBoundary_eq_empty_iff.2 hMint]
    exact (eq_empty_of_forall_notMem fun x hx => (hall x.1).ne' hx).symm
  have := e.symm.compactSpace
  have : ConnectedSpace {x // 0 ≤ h x} := e.symm.surjective.connectedSpace e.symm.continuous
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace {x // 0 ≤ h x} := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hirr : IsIrreducible M :=
    (hB.isIrreducible o isOpen_univ).of_homeomorph (Homeomorph.Set.univ M)
  have hπ₂ : ∀ x, Subsingleton (π_ 2 {x // 0 ≤ h x} x) := fun x => by
    let := spaceHalfCharts M
    have := isManifold_spaceHalfCharts M
    exact subsingleton_piTwo_of_homeomorph e.symm (hirr.subsingleton_piTwo hor _)
  have hloc : ∀ x : {x // 0 ≤ h x}, ∃ N ∈ 𝓝 x, ∀ (a : {x // 0 ≤ h x}) (l : Path a a),
      range l ⊆ N → l.Homotopic (Path.refl a) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
  obtain ⟨O, S', T', hOo, hsub, hS', hT', hY, hTY, hcirc, C, hC⟩ := hpos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : SideCrossing S (g '' S) (manifoldBoundary 3 {x // 0 ≤ h x}),
      C.IsSideTube C₁ := by
    rw [hbd]
    exact C.exists_sideCrossing hh hC hsub hS' hT'
  obtain ⟨D₀, rfl⟩ := hts.exists_twoSidedCut hSc
  have : ConnectedSpace D₀.surface := isConnected_iff_connectedSpace.1 hconn
  have hSm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  have := hSm.locallyPathConnectedSpace
  have hflip : ∀ z ∈ D₀.surface ∩ g '' D₀.surface, ∀ c : ℝ, c ≠ 0 →
      ∃ᶠ y in 𝓝[g '' D₀.surface] z,
        ∃ h' : y ∈ range D₀.collar, 0 < c * (D₀.coord ⟨y, h'⟩).2 := fun z hz c hc =>
    C₁.frequently_sign D₀ rfl hz (fun hE => (hall z.1).ne' (hbd.le hE)) hc
  obtain ⟨z₀, hz₀, -⟩ := hne
  have hmove : (g '' D₀.surface \ D₀.surface).Nonempty := by
    obtain ⟨y, ⟨hy, hpos⟩, hyT⟩ :=
      ((hflip z₀ hz₀ 1 one_ne_zero).and_eventually eventually_mem_nhdsWithin).exists
    rw [one_mul] at hpos
    refine ⟨y, hyT, fun hyS => hpos.ne' ?_⟩
    exact D₀.collar_mem_surface_iff.1
      ((D₀.collar_coord ⟨y, hy⟩).symm ▸
        (show ((⟨y, hy⟩ : range D₀.collar) : {x // 0 ≤ h x}) ∈ D₀.surface from hyS))
  obtain ⟨y₀, hy₀, ⟨a₀, ha₀, hside⟩, hKpaths, z₁, hz₁⟩ :=
    D₀.exists_piece_homotopic_of_loopTrack hloc g hp hflip ⟨z₀, hz₀⟩ hmove
  have hP : C₁.IsOneSided (pathComponentIn (g '' D₀.surface \ D₀.surface) y₀) := by
    refine ⟨D₀, a₀, rfl, ha₀, fun q hq => ?_⟩
    rw [show (q : {x // 0 ≤ h x}) = D₀.collar (⟨q, q.2.1⟩, 0) from (D₀.collar_zero ⟨q, q.2.1⟩).symm,
      ← D₀.isOpenEmbedding.map_nhds_eq, Filter.eventually_map]
    filter_upwards [hside q ⟨hq, q.2.1⟩] with r hr hrP h'
    rw [show D₀.coord ⟨_, h'⟩ = r from D₀.isOpenEmbedding.injective (D₀.collar_coord ⟨_, h'⟩)]
    exact hr hrP
  obtain ⟨D', hD'⟩ := (hts.image g).exists_twoSidedCut (hSc.image g.continuous)
  have hTm : IsTopologicalManifoldWithBoundary 2 ↥(g '' D₀.surface) :=
    hSm.of_homeomorph (g.image D₀.surface)
  have hTinj : IsPi1Injective (g '' D₀.surface) := hSinj.image g
  rw [← hbd] at hinj
  generalize g '' D₀.surface = T at *
  subst hD'
  have hSclosed := D₀.isCompact.isClosed
  clear hflip hside
  generalize D₀.surface = S at *
  obtain ⟨W, D, a, hD, ha, hW, hUo, hUc, hUne, hclU, -, hKW, hWE, hPside, hQside, hWside, hrim,
    hWpaths⟩ := exists_pieceRegion_closed hMint hπ₂ hint hsph C₁ hSinj hTm hy₀ hP hKpaths hz₁
  have hTE : D'.surface ∩ manifoldBoundary 3 {x // 0 ≤ h x} ⊆ S := fun x hx =>
    absurd (hbd.le hx.2) (hall x.1).ne'
  have hKinj := C₁.isPi1Injective_closure_piece hSclosed hTm hTinj hinj hTE hP
  obtain ⟨hQ, hpaths⟩ := exists_path_homotopic_into_rimRegion_closed hMint hπ₂ hD C₁ hTm hint
    hSinj hsph hy₀ hP hKinj hW ha hclU hKW hKpaths hPside hQside hWside hrim hWpaths hz₁
  subst hD
  obtain ⟨C', hC', R, hin, -, -, -, hU, -, ⟨n, ⟨ι⟩⟩, hball, hQi, hPi, hclass⟩ :=
    Crossing.exists_pieceRegion_of_piece hh hM hbd hsub hY hTY hC hcirc hS' hT' hC₁ hSm hTm
      hSinj hTinj hinj hy₀ hz₁ hW ha hUo ⟨hUne, hUc⟩ hclU hKW hWE hPside hQside hrim hQ hpaths
  obtain ⟨P, f, hf, -, -, hfW⟩ := R.exists_isFilling hor hY hTY ι isOpen_univ
    (hB.isIrreducible o isOpen_univ) (subset_univ _)
    (fun f hf _ => hball f hf fun x _ => hall x) hQi hPi hclass
  refine hf.exists_isEdgePosition hh hOo hsub hS' hT' hY hTY
    (fun x _ => ⟨chartAt E3 x, mem_chart_source E3 x⟩) hC' hcirc (fun x _ => (hall x).le)
    (fun x _ h0 => absurd h0 (hall x).ne') ?_
  refine ⟨z₁, hfW.ge (hin.ge (mem_image_of_mem _ (hKW hz₁.1))), ⟨hS'.ge hz₁.2, hT'.ge ?_⟩, hall _⟩
  exact closure_minimal (pathComponentIn_subset.trans sdiff_subset) D'.isCompact.isClosed hz₁.1

/-- In a closed orientable manifold in which spheres bound balls a homeomorphism inducing the
identity on the group is moved by an isotopy to one that keeps a connected π₁-injective surface
that is no sphere. -/
theorem exists_isIsotopicToIdRel_image_eq_closed [ConnectedSpace M]
    (hor : IsOrientableManifold 3 M) (hB : Chartwise.SpheresBoundBalls (univ : Set M)) {S : Set M}
    (hS : letI := spaceHalfCharts M; haveI := isManifold_spaceHalfCharts M
      IsSmoothTwoSidedSurface S) (hconn : IsConnected S) (hinj : IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : E3) 1)) {x₀ : M} {f : M ≃ₜ M}
    (hf : InducesOnFundamentalGroup (f : C(M, M)) (MonoidHom.id (FundamentalGroup M x₀))) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel ∅ φ ∧ φ '' (f '' S) = S := by
  have := hor.1.secondCountable
  obtain ⟨hts, hSc, hint⟩ : IsTwoSided S ∧ IsCompact S ∧ manifoldInterior 2 S = univ := by
    let := spaceHalfCharts M
    have := isManifold_spaceHalfCharts M
    refine ⟨hS.isTwoSided, hS.1.isCompact, manifoldBoundary_eq_empty_iff.1
      (image_eq_empty.1 (hS.boundary_eq.trans ?_))⟩
    rw [manifoldBoundary_eq_empty_iff.2
      (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M)), inter_empty]
  obtain ⟨q₀, hq₀⟩ := hf
  have hp₀ : IsLoopTrack (f : C(M, M)) (qmk q₀).symm := fun γ => by
    have h := hq₀ γ
    rw [quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]
    exact h.symm
  -- crossing without circles that bound discs
  obtain ⟨ψ, hψ, ⟨C⟩, hcirc⟩ := exists_crossing_image_closed hS f
  have hcomp : ∀ (u v : M ≃ₜ M), (u.trans v) '' S = v '' (u '' S) := fun u v => image_comp v u S
  rw [← hcomp] at C hcirc
  obtain ⟨φ₁, hφ₁, ⟨C₁⟩, hcirc₁, hinj₁⟩ :=
    exists_crossing_isPi1Injective hor hB hts hSc hint hconn hinj hsph (f.trans ψ) C hcirc
  rw [← hcomp] at C₁ hcirc₁ hinj₁
  obtain ⟨K₁, -, -⟩ := (hψ.trans hφ₁).exists_homotopy
  have hp₁ := hp₀.comp (IsLoopTrack.of_homotopy (x₀ := x₀) K₁)
  set g₁ := (f.trans ψ).trans φ₁ with hg₁
  -- the manifold as a side without edge
  let h : M → ℝ := fun _ => 1
  have hall : ∀ x, 0 < h x := fun _ => one_pos
  let e : {x // 0 ≤ h x} ≃ₜ M :=
    (Homeomorph.setCongr (eq_univ_of_forall fun x => (hall x).le)).trans (Homeomorph.Set.univ M)
  let g : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x} := e.trans (g₁.trans e.symm)
  obtain ⟨p, hp⟩ := hp₁.exists_conj e.symm (g := (g : C(_, _))) fun x => by simp [g, g₁]
  let S₀ : Set {x // 0 ≤ h x} := Subtype.val ⁻¹' S
  have hS₀ : e.symm '' S = S₀ := congrFun e.image_symm S
  let d : S ≃ₜ S₀ := (e.symm.image S).trans (Homeomorph.setCongr hS₀)
  have hgS : g '' S₀ = Subtype.val ⁻¹' (g₁ '' S) := by
    rw [← hS₀, ← image_comp, show ⇑g ∘ ⇑e.symm = ⇑e.symm ∘ ⇑g₁ from funext fun x => by simp [g],
      image_comp, e.image_symm]
    rfl
  have hpos : IsEdgePosition h S₀ (g '' S₀) := by
    obtain ⟨hY, hTY⟩ := hasPlaneCharts_closed_surface hint g₁
    refine ⟨univ, S, g₁ '' S, isOpen_univ, subset_univ _, rfl, hgS.symm, hY, hTY, hcirc₁, C₁,
      ⟨fun q => (hall q.1).le, ?_, fun q h0 => absurd h0 (hall q).ne'⟩⟩
    convert isClopen_empty using 1
    exact eq_empty_of_forall_notMem fun q hq => (hall q).ne' hq
  have hE : {x : {x // 0 ≤ h x} | h x.1 = 0} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (hall x.1).ne' hx
  have hinj₀ : IsPi1Injective ((S₀ ∩ g '' S₀) \ {x | h x.1 = 0}) := by
    rw [hgS, hE, sdiff_empty, ← preimage_inter]
    exact congrFun e.image_symm (S ∩ g₁ '' S) ▸ hinj₁.image e.symm
  have hints : manifoldInterior 2 S₀ = univ := by
    rw [← image_manifoldInterior d, hint, image_univ_of_surjective d.surjective]
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} :=
    have := hor.1.locallyPathConnectedSpace
    e.isOpenEmbedding.locallyPathConnectedSpace
  -- no common points
  obtain ⟨φ₂, hφ₂, ⟨⟨p₂, hp₂⟩, -⟩, hdisj⟩ := exists_image_disjoint_of_push
    (E := {x : {x // 0 ≤ h x} | h x.1 = 0}) (S := S₀)
    (fun g => (∃ p : Quotient (e.symm x₀) (g (e.symm x₀)),
        IsLoopTrack (g : C({x // 0 ≤ h x}, {x // 0 ≤ h x})) p) ∧
      IsEdgePosition h S₀ (g '' S₀))
    (fun g hg => hg.2.finite_components (continuous_const : Continuous h))
    (fun g ⟨⟨p, hp⟩, hpos⟩ hi hne => by
      obtain ⟨φ, hφ, hφpos, hW⟩ := exists_push_of_loopTrack hor hB continuous_const hall
        (hS₀ ▸ hts.image e.symm) (hS₀ ▸ hSc.image e.symm.continuous) hints
        (hS₀ ▸ hconn.image e.symm e.symm.continuous.continuousOn) (hS₀ ▸ hinj.image e.symm)
        ⟨fun k => hsph.false (d.trans k)⟩ hp hpos hi hne
      obtain ⟨K, -, -⟩ := hφ.exists_homotopy
      exact ⟨φ, hφ, ⟨⟨_, hp.comp (IsLoopTrack.of_homotopy K)⟩,
        by rwa [← image_comp] at hφpos⟩, hW⟩)
    (g := g) ⟨⟨p, hp⟩, hpos⟩ hinj₀
  -- back in the manifold
  rw [hE, sdiff_empty] at hdisj
  rw [hE] at hφ₂
  let g₂ : M ≃ₜ M := e.symm.trans ((g.trans φ₂).trans e)
  obtain ⟨q, hq⟩ := hp₂.exists_conj e (g := (g₂ : C(M, M))) fun x => by simp [g₂]
  have hd : S ∩ g₂ '' S = ∅ := by
    have heS : e '' S₀ = S := by rw [← hS₀, ← image_comp, e.self_comp_symm, image_id]
    have h2 : g₂ '' S = e '' (φ₂ '' (g '' S₀)) := by
      rw [← hS₀, ← image_comp, ← image_comp, ← image_comp]
      rfl
    rw [h2]
    nth_rw 1 [← heS]
    rw [← image_inter e.injective, hdisj, image_empty]
  obtain ⟨φ₃, hφ₃, hφ₃S⟩ := exists_image_eq_of_disjoint hor hB hts hSc hint hconn hinj hsph hq hd
  refine ⟨((ψ.trans φ₁).trans (e.symm.trans (φ₂.trans e))).trans φ₃,
    ((hψ.trans hφ₁).trans ((hφ₂.conj e).mono (empty_subset _))).trans hφ₃, ?_⟩
  rw [← image_comp]
  refine (image_congr fun x _ => ?_).trans ((image_comp φ₃ g₂ S).trans hφ₃S)
  simp [g₂, g, g₁]

end Canon

end
