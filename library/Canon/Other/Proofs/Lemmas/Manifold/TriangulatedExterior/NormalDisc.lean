import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.Slide
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Surface
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscBicollar
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The normal disc of a vector with an odd pattern

The surface of a connected acyclic pattern with an odd count on the edges dual to a root cocycle is
a properly embedded disc with essential rim, and it meets every tetrahedron in elementary discs
with the coordinates of the pattern.

## Main results

* `Canon.Triangulation.exists_normal_disc`
-/

open Set Topology Metric

namespace Canon

open TetraComplex TriangleSurface

/-- A disc of triangles is the image of the closed disc, the boundary edges that of the circle. -/
theorem TriangleSurface.IsDisc.exists_homeomorph_closedDisc {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Finset (Finset α)} (hD : IsDisc D) {g : α → E}
    (hg : PLDisc.IsEmbedded D g) :
    ∃ e : ClosedDisc ≃ₜ ↥(⋃ t ∈ D, convexHull ℝ (g '' (t : Set α))),
      Subtype.val '' (e '' {w | ‖(w : ℂ)‖ = 1}) =
        ⋃ e ∈ TriangleSurface.boundary D, convexHull ℝ (g '' (e : Set α)) := by
  obtain ⟨j, hj, hjs⟩ := hD.exists_bijOn_plBall hg.affineIndependent hg.convexHull_inter
  obtain ⟨E₀, hE₀, hE₁⟩ := exists_homeomorph_disc_plBall
  let φ : ℂ ≃ₜ (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toHomeomorph.trans E₀
  have himg : ∀ s : Set ℂ, φ '' s = E₀ '' (Complex.orthonormalBasisOneI.repr '' s) := fun s ↦ by
    rw [image_image]
    rfl
  have hb : φ '' closedBall 0 1 = plBall 2 := by
    rw [himg, LinearIsometryEquiv.image_closedBall, map_zero, hE₀]
  have hs : φ '' sphere 0 1 = plSphere 1 := by
    rw [himg, LinearIsometryEquiv.image_sphere, map_zero, hE₁]
  have hmem : ∀ w : ClosedDisc, φ w ∈ plBall 2 := fun w ↦ hb ▸ mem_image_of_mem φ w.2
  let f : ClosedDisc → ↥(⋃ t ∈ D, convexHull ℝ (g '' (t : Set α))) := fun w ↦
    ⟨j (φ w), hj.bijOn.mapsTo (hmem w)⟩
  have hf : Continuous f :=
    ((hj.isPiecewiseAffineOn.1.comp_continuous (φ.continuous.comp continuous_subtype_val)
      hmem).subtype_mk _)
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (φ.injective
      (hj.bijOn.injOn (hmem a) (hmem b) (congrArg Subtype.val h))), fun q ↦ ?_⟩
    obtain ⟨x, hx, e⟩ := hj.bijOn.surjOn q.2
    obtain ⟨w, hw, rfl⟩ := hb.symm.subset hx
    exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), ?_⟩
  rw [← hjs, ← hs, image_image, image_image]
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, mem_closedBall_zero_iff.2 hw.le⟩, hw, rfl⟩

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}
  {P : T.tetraComplex.Pattern}

/-- A point of the surface is read back through the homeomorphism. -/
theorem val_image_preimage_spaceHomeo {A : Set (Fin T.numVertices → ℝ)}
    (hA : A ⊆ T.geometricComplex.space) :
    Subtype.val '' (T.homeo ⁻¹' (T.spaceHomeo '' (Subtype.val ⁻¹' A))) = A := by
  ext x
  constructor
  · rintro ⟨q, ⟨y, hy, hyq⟩, rfl⟩
    have : Homeomorph.setCongr T.space_geometricComplex y = q := T.homeo.injective hyq
    exact this ▸ hy
  · intro hx
    exact ⟨Homeomorph.setCongr T.space_geometricComplex ⟨x, hA hx⟩, ⟨⟨x, hA hx⟩, hx, rfl⟩, rfl⟩

/-- The surface of a connected acyclic pattern with a point on the boundary is a disc. -/
theorem isDisc_disc (hK : T.tetraComplex.IsPseudoManifold) (hR : P.IsReduced) (hP : P.IsAcyclic)
    (hc : P.IsConnected) (hb : ∃ F x, P.IsIncidence F x ∧ T.tetraComplex.IsBoundaryTriangle F) :
    IsDisc P.disc := by
  obtain ⟨F, x, hi, hF⟩ := hb
  have h3 := hR.isEmbedded_disc_place.card_eq
  have hd := fun e he ↦ hR.degree_disc_le hK (e := e) he
  have hconn := hR.isConnected_disc hK hc
  have hbd : (TriangleSurface.boundary P.disc).Nonempty :=
    ⟨_, hR.mem_boundary_disc.2 ⟨F, x, hi, hF, rfl⟩⟩
  exact isDisc_of_eulerChar_eq_one h3 hd hconn hbd
    ((isAcyclic_iff_eulerChar_eq_one h3 hd hconn hbd).1 (hR.isAcyclic_disc hP))

/-- An odd count on the dual edges puts a point of the pattern on the boundary. -/
theorem exists_boundary_incidence_of_odd {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (h : (P.countOn (T.tetraComplex.capEdges w) : ZMod 2) = 1) :
    ∃ F x, P.IsIncidence F x ∧ T.tetraComplex.IsBoundaryTriangle F := by
  have h0 : P.countOn (T.tetraComplex.capEdges w) ≠ 0 := fun e ↦ by simp [e] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
  obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
  obtain ⟨F, hF, h1⟩ := exists_boundary_of_mem_capEdges hxe
  exact ⟨F, x, Pattern.isIncidence_of_mem_trianglesAt hxp hF, (Finset.mem_filter.1 hF).1, h1⟩

/-- The surface of a reduced pattern meets a tetrahedron in as many elementary discs of each type
as the pattern has curves cutting off that part. -/
theorem exists_discs_discSpace (hR : P.IsReduced)
    {v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ}
    (hcoord : ∀ s ∈ T.tetraComplex.tets, ∀ U ∈ discParts s, P.coord s U = v s U)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.simplicesOfDim 3) :
    ∃ E : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (onDiscTypes v d.1)) →
        Set (Fin T.numVertices → ℝ),
      (∀ i, T.IsElementaryDisc i.1.1 (E i)) ∧ Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
      ⋃ i, E i = P.discSpace ∩ closedSimplex s := by
  have hs' : s ∈ T.tetraComplex.tets := hs
  obtain ⟨E, h1, h2, h3⟩ := exists_discs_of_finset (v := v) (P.curvesIn s)
    (Pattern.curvePart s) (Pattern.curveDisc s) (fun C hC ↦ (hR.curve_edges hs' hC).2.2.1)
    (fun U hU ↦ hcoord s hs' U hU)
    (fun C hC d hd hdC ↦ by
      obtain ⟨G, hG, hsign, heq⟩ := hR.exists_fold hs' hC
      subst hd
      have := isElementaryDisc_of_forms d G hG (fun γ hγ v hv ↦ (hsign γ hγ).1 v (hdC ▸ hv))
        fun γ hγ v hv ↦ (hsign γ hγ).2 v (Finset.mem_sdiff.1 hv).1
          (hdC ▸ (Finset.mem_sdiff.1 hv).2)
      simp only [mem_closedSimplex_iff_isWeight] at this
      rwa [heq])
    (fun C hC C' hC' hne ↦ hR.disjoint_curveDisc hs' hC hC' hne) hs
  exact ⟨E, h1, h2, h3.trans (hR.discSpace_inter_closedSimplex hs').symm⟩

/-- Admissible coordinates whose pattern is connected, acyclic and odd on the edges dual to a root
cocycle are those of a normal spanning disc. -/
theorem exists_normal_disc (hM : IsTopologicalManifoldWithBoundary 3 M) [CompactSpace M]
    (hK : T.tetraComplex.IsPseudoManifold) {θ : (Fin T.numVertices → ℝ) → ℂ}
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0)
    (hw : T.IsRootCocycle θ w)
    (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ)
    (hv : T.tetraComplex.IsAdmissible v)
    (hP : (ofVector hK hv).IsOddSpanning (T.tetraComplex.capEdges w))
    (hc : (ofVector hK hv).IsConnected) :
    ∃ D : Set M, IsSpanningDisc D ∧ T.IsNormalSurfaceWithCoordinates D (onDiscTypes v) := by
  classical
  set P := ofVector hK hv
  have hR : P.IsReduced := isReduced_ofVector hK hv
  have hX := T.isPLManifoldSet_geometricComplex hM
  have : T2Space M := hM.t2Space
  obtain ⟨F₀, x₀, hi₀, hF₀⟩ := exists_boundary_incidence_of_odd hP.2
  obtain ⟨e, he⟩ := (isDisc_disc hK hR hP.1 hc ⟨F₀, x₀, hi₀, hF₀⟩).exists_homeomorph_closedDisc
    hR.isEmbedded_disc_place
  have hsub : P.discSpace ⊆ T.geometricComplex.space := discSpace_subset_space hR
  set S : Set T.geometricComplex.space := Subtype.val ⁻¹' P.discSpace
  set D : Set M := T.spaceHomeo '' S with hD
  -- the parametrisation of the disc
  let g : ClosedDisc → M := fun u ↦ T.spaceHomeo ⟨(e u).1, hsub (e u).2⟩
  have hgc : Continuous g := T.spaceHomeo.continuous.comp
    ((continuous_subtype_val.comp e.continuous).subtype_mk _)
  have hgi : Function.Injective g := fun u u' h ↦
    e.injective (Subtype.ext (congrArg (fun q : T.geometricComplex.space ↦ q.1)
      (T.spaceHomeo.injective h)))
  have hgD : range g = D := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (e u).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm ⟨y.1, hy⟩, by simp [g]⟩
  let h : ClosedDisc ≃ₜ D :=
    (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgD)
  have hh : ∀ u, (h u : M) = g u := fun u ↦ rfl
  have hsurf : IsTopologicalManifoldWithBoundary 2 D :=
    isTopologicalManifoldWithBoundary_closedDisc.of_homeomorph h
  have hbi : IsLocallyBicollared D :=
    (isLocallyBicollared_discSpace hX hR).image T.spaceHomeo.isOpenEmbedding
  have hprop : IsProperlyEmbeddedSurface D :=
    ⟨hgD ▸ (hgc.isClosedEmbedding hgi).isClosed_range, hsurf, hbi.image_manifoldBoundary_eq hsurf,
      hbi⟩
  have hcirc : ∀ u : ClosedDisc, g u ∈ manifoldBoundary 3 M ↔ ‖(u : ℂ)‖ = 1 := fun u ↦ by
    rw [← hh, hbi.mem_manifoldBoundary_iff hsurf, ← mem_manifoldBoundary_closedDisc_iff]
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff h.toOpenPartialHomeomorph
      (mem_univ u)).symm
  -- the rim
  let emb : Circle → ClosedDisc := fun z ↦ ⟨z, by simp [Circle.norm_coe]⟩
  have hembc : Continuous emb := continuous_subtype_val.subtype_mk _
  let c : C(Circle, manifoldBoundary 3 M) :=
    ⟨fun z ↦ ⟨g (emb z), (hcirc _).2 (Circle.norm_coe z)⟩, (hgc.comp hembc).subtype_mk _⟩
  have hci : Function.Injective c := fun z z' h ↦ by
    have := congrArg (fun u : ClosedDisc ↦ (u : ℂ)) (hgi (congrArg Subtype.val h))
    exact Subtype.ext this
  have hrange : range c = Subtype.val ⁻¹' D := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact hgD ▸ mem_range_self (f := g) (emb z)
    · intro hp
      obtain ⟨u, hu⟩ := hgD.symm.subset hp
      exact ⟨⟨u, mem_sphere_zero_iff_norm.2 ((hcirc u).1 (hu ▸ p.2))⟩, Subtype.ext hu⟩
  have hnull : ¬ c.Nullhomotopic := by
    intro hn
    have hbd : ∀ p : manifoldBoundary 3 M,
        (T.spaceHomeo.symm p.1).1 ∈ plBoundary 3 T.geometricComplex.space := fun p ↦ by
      rw [T.mem_plBoundary_iff hM, Homeomorph.apply_symm_apply]
      exact p.2
    let θ' : C(manifoldBoundary 3 M, {z : ℂ // z ≠ 0}) :=
      ⟨fun p ↦ ⟨θ (T.spaceHomeo.symm p.1).1, h0 _ (hbd p)⟩, (hθ.comp_continuous
        (continuous_subtype_val.comp (T.spaceHomeo.symm.continuous.comp continuous_subtype_val))
        hbd).subtype_mk _⟩
    obtain ⟨r, hrc, hr⟩ := exists_sq_root_of_nullhomotopic (hn.comp_right θ')
    let ι : Circle → Fin T.numVertices → ℝ := fun z ↦ (e (emb z)).1
    have hι : IsEmbedding ι := (Continuous.isClosedEmbedding
      (continuous_subtype_val.comp (e.continuous.comp hembc)) fun z z' h ↦
        Subtype.ext (congrArg (fun u : ClosedDisc ↦ (u : ℂ))
          (e.injective (Subtype.ext h)))).isEmbedding
    let ρ : (Fin T.numVertices → ℝ) → ℂ := fun x ↦
      if hx : x ∈ range ι then r hx.choose else 0
    have hρ : ∀ z, ρ (ι z) = r z := fun z ↦ by
      have hx : ι z ∈ range ι := ⟨z, rfl⟩
      simp only [ρ, dif_pos hx]
      exact congrArg r (hι.injective hx.choose_spec)
    have hρc : ContinuousOn ρ (range ι) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hι.toHomeomorph.isQuotientMap.continuous_iff).2 ?_
      exact hrc.congr fun z ↦ (hρ z).symm
    have hrim : range ι = ⋃ f ∈ TriangleSurface.boundary P.disc,
        convexHull ℝ (place '' (f : Set (Finset (Fin T.numVertices) × ℤ))) := by
      rw [← he]
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, ⟨emb z, Circle.norm_coe z, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
    have hpos : ∀ x ∈ P.pts, place x ∈ closedSimplex x.1 := fun x hx ↦
      mem_closedSimplex_iff_isWeight.2 (isWeight_place (P.card_fst hx))
    refine absurd (hw.countOn_capEdges_eq_zero_of_root
      (fun F hF x hx ↦ h0 x (closedSimplex_subset_plBoundary hX hF hx)) hK hpos hρc ?_
      fun F x hF hi ↦ ?_) (by rw [hP.2]; decide)
    · rintro _ ⟨z, rfl⟩
      rw [hρ, hr]
      show θ (T.spaceHomeo.symm (T.spaceHomeo ⟨(e (emb z)).1, hsub (e (emb z)).2⟩)).1 = θ (ι z)
      rw [Homeomorph.symm_apply_apply]
    · refine ⟨segment ℝ (place x) (place (P.partner F x)),
        (convex_segment _ _).isPreconnected, subset_inter ?_ ?_, left_mem_segment ℝ _ _,
        right_mem_segment ℝ _ _⟩
      · exact (convex_closedSimplex F).segment_subset
          (closedSimplex_mono hi.2.2 (hpos x hi.2.1))
          (closedSimplex_mono hi.partner.2.2 (hpos _ hi.partner.2.1))
      · rw [hrim]
        refine subset_iUnion₂_of_subset _ (hR.mem_boundary_disc.2 ⟨F, x, hi, hF, rfl⟩) ?_
        rw [Finset.coe_pair, image_pair, convexHull_pair]
  refine ⟨D, ⟨⟨hM, inferInstance⟩, hprop, ⟨h.symm⟩,
    c, (c.continuous.isClosedEmbedding hci).isEmbedding, hrange, hnull⟩, ⟨hM, hprop⟩,
    fun s hs ↦ ?_⟩
  obtain ⟨E, h1, h2, h3⟩ := exists_discs_discSpace hR
    (fun s hs U hU ↦ coord_ofVector hK hv hs hU) hs
  exact ⟨E, h1, h2, h3.trans (by rw [hD, val_image_preimage_spaceHomeo hsub])⟩

end Triangulation

end Canon
