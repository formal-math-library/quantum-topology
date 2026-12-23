import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Map
import Canon.Other.Proofs.Manifold.Surface.ModularGroupoid
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Topology.ExtensionThroughFolding
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency

/-!
# The gluing of a triangulation is determined by its edges

A homeomorphism isotopic to the identity that carries an open face onto an open face carries the
sides of the one to those of the other in the same cyclic order. So re-indexed isotopic
triangulations have the same gluing up to names.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set Topology Filter

namespace Canon

variable {S : MarkedSurface}

/-- Small neighbourhoods in a convex body meet its interior in connected sets. -/
lemma exists_nhds_isPreconnected_interior {K : Set EuclideanPlane} (hK : Convex ℝ K) (z : K)
    {N : Set K}
    (hN : N ∈ 𝓝 z) : ∃ M ⊆ N, M ∈ 𝓝 z ∧ IsPreconnected (M ∩ Subtype.val ⁻¹' interior K) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨Metric.ball z r, hsub, Metric.ball_mem_nhds z hr, ?_⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert ((convex_ball (z : EuclideanPlane) r).inter hK.interior).isPreconnected using 1
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · exact fun hw => ⟨⟨w, interior_subset hw.2⟩, hw, rfl⟩

/-- The interior of a convex body with non-empty interior is dense in it. -/
lemma dense_interior_subtype {K : Set EuclideanPlane} (hK : Convex ℝ K)
    (h : (interior K).Nonempty) :
    Dense (Subtype.val ⁻¹' interior K : Set K) := by
  rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_eq_right.2 interior_subset,
    hK.closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

/-- Two parametrisations of one cell by convex bodies, folded with finite fibres on the boundary,
differ by a homeomorphism of the bodies, which matches their interiors and their boundaries. -/
theorem exists_lift_of_convex {X : Type*} [TopologicalSpace X] [T2Space X]
    {K K' : Set EuclideanPlane} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKn : (interior K).Nonempty) (hK' : IsCompact K') (hKc' : Convex ℝ K')
    (hKn' : (interior K').Nonempty) {f g : EuclideanPlane → X} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K') (hff : ∀ y, (K ∩ f ⁻¹' {y}).Finite)
    (hgf : ∀ y, (K' ∩ g ⁻¹' {y}).Finite)
    (hfi : ∀ a ∈ interior K, ∀ z ∈ K, f z = f a → z = a)
    (hgi : ∀ a ∈ interior K', ∀ z ∈ K', g z = g a → z = a)
    (himg : f '' interior K = g '' interior K') :
    ∃ ψ : EuclideanPlane → EuclideanPlane, ContinuousOn ψ K' ∧ BijOn ψ K' K ∧
      BijOn ψ (interior K') (interior K) ∧ BijOn ψ (frontier K') (frontier K) ∧
      ∀ z ∈ K', f (ψ z) = g z := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  have hval : ∀ {L : Set EuclideanPlane} (h : EuclideanPlane → X),
      (fun z : L => h z) '' (Subtype.val ⁻¹' interior L) = h '' interior L :=
    fun h => Set.ext fun y => ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, e⟩,
      fun ⟨z, hz, e⟩ => ⟨⟨z, interior_subset hz⟩, hz, e⟩⟩
  obtain ⟨Ψ, hΨ, hΨD⟩ := exists_homeomorph_of_finite_fibres (f := fun z : K => f z)
    (g := fun z : K' => g z) (D := Subtype.val ⁻¹' interior K) (E := Subtype.val ⁻¹' interior K')
    hf.domRestrict hg.domRestrict
    (fun y => ((hff y).preimage Subtype.val_injective.injOn).subset fun z hz => ⟨z.2, hz⟩)
    (fun y => ((hgf y).preimage Subtype.val_injective.injOn).subset fun z hz => ⟨z.2, hz⟩)
    (fun a ha a' h => Subtype.ext (hfi a ha a' a'.2 h))
    (fun a ha a' h => Subtype.ext (hgi a ha a' a'.2 h))
    (dense_interior_subtype hKc hKn) (dense_interior_subtype hKc' hKn')
    (by rw [hval, hval, himg])
    (fun a _ hN => exists_nhds_isPreconnected_interior hKc a hN)
    (fun a _ hN => exists_nhds_isPreconnected_interior hKc' a hN)
  let ψ : EuclideanPlane → EuclideanPlane := fun z => if h : z ∈ K' then Ψ ⟨z, h⟩ else z
  have hψ : ∀ z (h : z ∈ K'), ψ z = Ψ ⟨z, h⟩ := fun z h => dif_pos h
  have hb : BijOn ψ K' K := by
    refine ⟨fun z h => hψ z h ▸ (Ψ _).2, fun a ha b hb e => ?_, fun x hx => ?_⟩
    · rw [hψ a ha, hψ b hb] at e
      exact congrArg Subtype.val (Ψ.injective (Subtype.ext e))
    · refine ⟨Ψ.symm ⟨x, hx⟩, (Ψ.symm _).2, ?_⟩
      rw [hψ _ (Ψ.symm _).2, Subtype.coe_eta, Ψ.apply_symm_apply]
  have hint : ∀ z ∈ K', ψ z ∈ interior K ↔ z ∈ interior K' := fun z h => by
    have hm := Ψ.injective.mem_set_image (s := Subtype.val ⁻¹' interior K') (a := ⟨z, h⟩)
    rw [hΨD] at hm
    simpa [hψ z h] using hm
  refine ⟨ψ, ?_, hb, ⟨fun z hz => (hint z (interior_subset hz)).2 hz,
    hb.injOn.mono interior_subset, fun x hx => ?_⟩, ⟨fun z hz => ?_,
    hb.injOn.mono hK'.isClosed.frontier_subset, fun x hx => ?_⟩,
    fun z h => by rw [hψ z h]; exact hΨ ⟨z, h⟩⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    rw [show K'.domRestrict ψ = fun z => (Ψ z : EuclideanPlane) from funext fun z => hψ z z.2]
    fun_prop
  · obtain ⟨z, hz, rfl⟩ := hb.surjOn (interior_subset hx)
    exact ⟨z, (hint z hz).1 hx, rfl⟩
  · rw [hK'.isClosed.frontier_eq] at hz
    rw [hK.isClosed.frontier_eq]
    exact ⟨hb.mapsTo hz.1, fun h => hz.2 ((hint z hz.1).1 h)⟩
  · rw [hK.isClosed.frontier_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hx.1
    exact ⟨z, hK'.isClosed.frontier_eq.symm ▸ ⟨hz, fun h => hx.2 ((hint z hz).2 h)⟩, rfl⟩

/-- Following a positive parametrisation by a homeomorphism isotopic to the identity keeps it
positive. -/
theorem PositivelyEmbeds.comp_isotopicToId {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {γ : EuclideanPlane → S.carrier}
    {U : Set EuclideanPlane} {p : EuclideanPlane} (hU : IsOpen U) (hp : p ∈ U)
    (hc : ContinuousOn γ U) (hi : InjOn γ U) (h : PositivelyEmbeds S.orientation γ p) :
    PositivelyEmbeds S.orientation (φ ∘ γ) p := by
  obtain ⟨Ψ, hlev, h₀, h₁, -⟩ := hφ
  let F : I → S.carrier → S.carrier := fun t x => (Ψ (t, x)).2
  have hFc : Continuous fun q : I × S.carrier => F q.1 q.2 := continuous_snd.comp Ψ.continuous
  have hFi : ∀ t, Function.Injective (F t) := fun t x y h =>
    (Prod.mk.inj (Ψ.injective (Prod.ext ((hlev (t, x)).trans (hlev (t, y)).symm) h))).2
  have e₀ : F 0 ∘ γ = γ := funext fun x => by simp [F, h₀]
  have e₁ : F 1 ∘ γ = φ ∘ γ := funext fun x => by simp [F, h₁]
  exact e₁ ▸ PositivelyEmbeds.isotopy hFc hFi hU hp hc hi (t := 0) (e₀.symm ▸ h)

namespace IdealTriangulation

variable {T T' : IdealTriangulation S}

/-- A homeomorphism isotopic to the identity between two open faces is, in the coordinates of the
faces, a map of the triangles that turns the sides. -/
theorem exists_rotation_faceLift {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {g : Fin T'.numFaces} {f : Fin T.numFaces}
    (himg : φ '' T'.openFace g = T.openFace f) :
    ∃ (d : Fin 3) (ψ : EuclideanPlane → EuclideanPlane), ContinuousOn ψ stdTriangle ∧
      BijOn ψ stdTriangle stdTriangle ∧
      MapsTo ψ stdTriangleInterior stdTriangleInterior ∧
      (∀ z ∈ stdTriangle, T.face f (ψ z) = φ (T'.face g z)) ∧
      ∀ k, MapsTo ψ (stdTriangleSide k) (stdTriangleSide (k + d)) := by
  have hsub : stdTriangleInterior ⊆ stdTriangle := interior_stdTriangle ▸ interior_subset
  have hopen : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hne : (interior stdTriangle).Nonempty := ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) +
    EuclideanSpace.single (1 : Fin 2) (1 / 4), by
      rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩
  obtain ⟨ψE, hc, hb, hint, hfr, hFψ⟩ := exists_lift_of_convex isCompact_stdTriangle
    convex_stdTriangle hne isCompact_stdTriangle convex_stdTriangle hne (T.face_continuousOn f)
    (φ.continuous.comp_continuousOn (T'.face_continuousOn g)) (T.finite_face_fibre f)
    (fun y => (T'.finite_face_fibre g (φ.symm y)).subset fun z ⟨hz, hy⟩ =>
      ⟨hz, φ.eq_symm_apply.2 hy⟩)
    (fun a ha z hz h => (T.eq_of_face_eq_interior hz (interior_stdTriangle ▸ ha) h).2)
    (fun a ha z hz h =>
      (T'.eq_of_face_eq_interior hz (interior_stdTriangle ▸ ha) (φ.injective h)).2)
    (by rw [interior_stdTriangle, image_comp]; exact himg.symm)
  rw [interior_stdTriangle] at hint
  have hv : ∀ z ∈ frontier stdTriangle,
      ψE z ∈ range stdTriangleVertex ↔ z ∈ range stdTriangleVertex := fun z hz => by
    have hz' := isCompact_stdTriangle.isClosed.frontier_subset hz
    rw [← T.face_mem_marked_iff (f := f) (hb.mapsTo hz'), ← T'.face_mem_marked_iff (f := g) hz',
      hFψ z hz', Function.comp_apply]
    refine ⟨fun h => ?_, fun h => by rwa [hφ.apply_marked h]⟩
    have e : φ (T'.face g z) = T'.face g z := φ.injective (hφ.apply_marked h)
    exact e ▸ h
  obtain ⟨c, hc'⟩ := hne
  rw [interior_stdTriangle] at hc'
  have hψc : ψE c ∈ stdTriangleInterior := hint.mapsTo hc'
  have hpos : ∀ (U : IdealTriangulation S) (u : Fin U.numFaces), ∀ z ∈ stdTriangleInterior,
      PositivelyEmbeds S.orientation (U.face u) z := fun U u z hz =>
    positivelyEmbeds_of_mfderiv hopen hz ((U.face_continuousOn u).mono hsub)
      (((U.face_contMDiffOn u).contMDiffAt (hopen.mem_nhds hz)).mdifferentiableAt (by simp))
      (U.face_positive u z hz)
  have ho : IsOrientationPreservingAt ψE c := by
    refine (hpos T f _ hψc).isOrientationPreservingAt (U := stdTriangleInterior) hopen hc'
      (hc.mono hsub) (hb.injOn.mono hsub) hopen hψc ((T.face_continuousOn f).mono hsub)
      (T.face_injOn f) ?_
    refine ((hpos T' g c hc').comp_isotopicToId hφ hopen hc' ((T'.face_continuousOn g).mono hsub)
      (T'.face_injOn g)).congr ?_
    filter_upwards [hopen.mem_nhds hc'] with v hv
    exact (hFψ v (hsub hv)).symm
  obtain ⟨d, hd⟩ := exists_rotation_of_isOrientationPreservingAt hc hb.injOn
    hint.mapsTo hfr.mapsTo hv hc' ho
  exact ⟨d, ψE, hc, hb, hint.mapsTo, hFψ, hd⟩

/-- A homeomorphism isotopic to the identity between two open faces carries their sides in the
same cyclic order. -/
theorem exists_rotation_side_image {φ : S.carrier ≃ₜ S.carrier}
    (hφ : MarkedSurface.IsIsotopicToId φ) {g : Fin T'.numFaces} {f : Fin T.numFaces}
    (himg : φ '' T'.openFace g = T.openFace f) :
    ∃ d : Fin 3, ∀ k, φ '' (T'.edge (T'.side g k)).inner ⊆
      (T.edge (T.side f (k + d))).inner := by
  obtain ⟨d, ψ, -, -, -, hFψ, hd⟩ := exists_rotation_faceLift hφ himg
  refine ⟨d, fun k => ?_⟩
  rw [← (T'.face_side g k).image_eq, image_image]
  rintro _ ⟨z, hz, rfl⟩
  show φ (T'.face g z) ∈ _
  rw [← hFψ z (stdTriangleSide_subset k hz)]
  exact (T.face_side f (k + d)).mapsTo (hd k hz)

/-- An edge whose open arc lies in another edge's is that edge. -/
lemma eq_of_inner_subset {a b : Fin T.numEdges} (h : (T.edge a).inner ⊆ (T.edge b).inner) :
    a = b := by
  by_contra hne
  obtain ⟨x, hx⟩ := (T.edge a).inner_nonempty
  exact (T.edge_disjoint hne).notMem_of_mem_left hx (h hx)

/-- A homeomorphism fixing the marked points that matches the edges matches the skeletons. -/
lemma image_skeleton_eq {φ : S.carrier ≃ₜ S.carrier} (hφ : MarkedSurface.IsIsotopicToId φ)
    (τ : Fin T'.numEdges ≃ Fin T.numEdges)
    (h : ∀ i, φ '' (T'.edge i).inner = (T.edge (τ i)).inner) :
    φ '' T'.skeleton = T.skeleton := by
  have hm : φ '' (S.marked : Set S.carrier) = S.marked := by
    simpa using image_congr (s := (S.marked : Set S.carrier)) fun x hx => hφ.apply_marked hx
  rw [skeleton, skeleton, image_union, hm, image_iUnion, iUnion_congr h,
    τ.surjective.iUnion_comp fun j => (T.edge j).inner]

/-- Re-indexed isotopic triangulations have the same faces, up to rotation and names. -/
theorem IsReindexing.exists_faces {τ : Fin T'.numEdges ≃ Fin T.numEdges}
    (h : IsReindexing T T' τ) :
    ∃ π : Fin T'.numFaces ≃ Fin T.numFaces,
      ∀ g, IsRotation (fun k => τ (T'.side g k)) (T.side (π g)) := by
  obtain ⟨φ, hφ, he⟩ := h
  have hsk := image_skeleton_eq hφ τ he
  choose π hπ using T.exists_image_openFace_eq hsk
  have hbij : Function.Bijective π := by
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · by_contra hne
      obtain ⟨y, hy⟩ := T'.openFace_nonempty a
      have : φ y ∈ φ '' T'.openFace b := by rw [hπ b, ← hab, ← hπ a]; exact mem_image_of_mem φ hy
      exact (T'.face_disjoint hne).notMem_of_mem_left hy (φ.injective.mem_set_image.1 this)
    · obtain ⟨x, hx⟩ := T.openFace_nonempty f
      have hsk' : φ.symm '' T.skeleton = T'.skeleton := by simp [← hsk, image_image]
      obtain ⟨g, hg⟩ := T'.exists_image_openFace_eq hsk' f
      refine ⟨g, ?_⟩
      by_contra hne
      have hxg : x ∈ φ '' T'.openFace g :=
        ⟨φ.symm x, hg ▸ mem_image_of_mem φ.symm hx, φ.apply_symm_apply x⟩
      rw [hπ g] at hxg
      exact (T.face_disjoint hne).notMem_of_mem_left hxg hx
  refine ⟨Equiv.ofBijective π hbij, fun g => ?_⟩
  obtain ⟨d, hd⟩ := exists_rotation_side_image hφ (hπ g)
  exact ⟨d, fun k => eq_of_inner_subset (he _ ▸ hd k)⟩

end IdealTriangulation

end Canon

end
