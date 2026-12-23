import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance

/-!
# The region of an exchanged edge

Let a homeomorphism isotopic to the identity match all edges but one of two triangulations. Then
it matches the regions of the two remaining edges and the other open faces. Either the two edges
are boundary edges and are matched too, or both are interior edges, and then both lie on two sides
of one face or both separate two faces.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- A homeomorphism isotopic to the identity carries every edge but `a` of `T` onto the edge with
the index matched by `π` of `U`. -/
structure MatchesOff (T U : IdealTriangulation S) (a : Fin T.numEdges)
    (π : Fin T.numEdges ≃ Fin U.numEdges) (φ : S.carrier ≃ₜ S.carrier) : Prop where
  isotopic : MarkedSurface.IsIsotopicToId φ
  image_inner : ∀ j, j ≠ a → φ '' (T.edge j).inner = (U.edge (π j)).inner

/-- An isotopy to the identity keeps being marked or not. -/
lemma apply_mem_marked_iff {φ : S.carrier ≃ₜ S.carrier} (hφ : MarkedSurface.IsIsotopicToId φ)
    {x : S.carrier} : φ x ∈ S.marked ↔ x ∈ S.marked :=
  ⟨fun h => by rw [← φ.injective (hφ.apply_marked h)]; exact h,
    fun h => (hφ.apply_marked h).symm ▸ h⟩

/-- Open faces consist of interior points. -/
lemma isInteriorPoint_of_mem_openFace (T : IdealTriangulation S) {f : Fin T.numFaces}
    {x : S.carrier} (hx : x ∈ T.openFace f) : (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have ho : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  exact isInteriorPoint_of_plane_injOn ho
    ((T.face_continuousOn f).mono (interior_stdTriangle ▸ interior_subset)) (T.face_injOn f) hz

/-- An interior edge is a side of two faces, or of one face on two consecutive sides. -/
lemma exists_sides_of_isInterior (T : IdealTriangulation S) {a : Fin T.numEdges}
    (h : (T.edge a).IsInterior) :
    (∃ f n, T.side f n = a ∧ T.side f (n + 1) = a) ∨
      ∃ f₁ n₁ f₂ n₂, f₁ ≠ f₂ ∧ T.side f₁ n₁ = a ∧ T.side f₂ n₂ = a := by
  obtain ⟨⟨f, m⟩, ⟨g, k⟩, hne, he⟩ := ncard_eq_two.1 (T.ncard_interior a h)
  have h₁ : T.side f m = a := he.symm.subset (mem_insert _ _)
  have h₂ : T.side g k = a := he.symm.subset (mem_insert_of_mem _ rfl)
  rcases eq_or_ne f g with rfl | hfg
  · rcases (show ∀ m k : Fin 3, k = m ∨ k = m + 1 ∨ m = k + 1 by decide) m k with rfl | rfl | rfl
    exacts [absurd rfl hne, .inl ⟨f, m, h₁, h₂⟩, .inl ⟨f, k, h₂, h₁⟩]
  · exact .inr ⟨f, m, g, k, hfg, h₁, h₂⟩

/-- The region of an edge misses the open faces away from the edge. -/
lemma disjoint_edgeRegion_openFace (T : IdealTriangulation S) (a : Fin T.numEdges)
    {f : Fin T.numFaces} (hf : ∀ n, T.side f n ≠ a) :
    Disjoint (T.edgeRegion a) (T.openFace f) :=
  disjoint_union_left.2 ⟨T.edge_face_disjoint a f, disjoint_iUnion₂_left.2 fun p hp =>
    T.face_disjoint fun e => hf p.2 (e ▸ hp)⟩

namespace MatchesOff

variable {T U : IdealTriangulation S} {a : Fin T.numEdges}
  {π : Fin T.numEdges ≃ Fin U.numEdges} {φ : S.carrier ≃ₜ S.carrier}

/-- The inverse matches the triangulations the other way round. -/
lemma symm (h : T.MatchesOff U a π φ) : U.MatchesOff T (π a) π.symm φ.symm := by
  refine ⟨h.isotopic.symm, fun j hj => ?_⟩
  have hne : π.symm j ≠ a := fun e => hj (by rw [← e, π.apply_symm_apply])
  have e := h.image_inner _ hne
  rw [π.apply_symm_apply] at e
  rw [← e]
  exact φ.symm_image_image _

/-- The skeletons less the two edges are matched. -/
lemma image_cutSkeleton (h : T.MatchesOff U a π φ) :
    φ '' T.cutSkeleton a = U.cutSkeleton (π a) := by
  have hm : φ '' (S.marked : Set S.carrier) = S.marked := by
    simpa using image_congr (s := (S.marked : Set S.carrier)) fun x hx => h.isotopic.apply_marked hx
  rw [cutSkeleton, cutSkeleton, image_union, hm, image_iUnion₂]
  refine congrArg ((S.marked : Set S.carrier) ∪ ·) (Subset.antisymm ?_ ?_)
  · exact iUnion₂_subset fun j hj => h.image_inner j hj ▸
      subset_iUnion₂_of_subset (π j) (π.injective.ne hj) Subset.rfl
  · refine iUnion₂_subset fun i hi => ?_
    have hne : π.symm i ≠ a := fun e => hi (by rw [← e, π.apply_symm_apply])
    refine subset_iUnion₂_of_subset (π.symm i) hne ?_
    rw [h.image_inner _ hne, π.apply_symm_apply]

/-- The region of an edge is not matched with a single open face. -/
lemma image_edgeRegion_ne (h : T.MatchesOff U a π φ) (g : Fin U.numFaces) :
    φ '' T.edgeRegion a ≠ U.openFace g := by
  intro e
  have hR : T.edgeRegion a = φ.symm '' U.openFace g := e ▸ (φ.symm_image_image _).symm
  have ho : IsOpen stdTriangleInterior := interior_stdTriangle ▸ isOpen_interior
  have hsub : stdTriangleInterior ⊆ stdTriangle := interior_stdTriangle ▸ interior_subset
  rcases (T.edge a).isInterior_or_isBoundary with hi | hb
  swap
  · obtain ⟨x, hx⟩ := (T.edge a).inner_nonempty
    have hφx : φ x ∈ U.openFace g := e ▸ mem_image_of_mem φ (Or.inl hx)
    have := isInteriorPoint_homeomorph φ.symm (U.isInteriorPoint_of_mem_openFace hφx)
    rw [φ.symm_apply_apply] at this
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this (hb hx)
  rcases T.exists_sides_of_isInterior hi with ⟨f, n, h₀, h₁⟩ | ⟨f₁, n₁, f₂, n₂, hne, h₁, h₂⟩
  · refine false_of_folded_region (H := φ.symm ∘ U.face g) (D := stdTriangleInterior) h₀ h₁ ho
      (interior_stdTriangle ▸ convex_stdTriangle.interior)
      (φ.symm.continuous.comp_continuousOn ((U.face_continuousOn g).mono hsub))
      (φ.symm.injective.comp_injOn (U.face_injOn g)) ?_
    rw [image_comp, show U.face g '' stdTriangleInterior = U.openFace g from rfl, ← hR,
      edgeRegion_eq_of_sides h₀ h₁ fun e' =>
        (show ∀ m : Fin 3, m ≠ m + 1 by decide) n (congrArg Prod.snd e'),
      union_self]
  · have h₂₁ : T.side f₂ n₂ = T.side f₁ n₁ := h₂.trans h₁.symm
    obtain ⟨H, hH⟩ := T.exists_quadChart h₂₁ hne
    have hR' : H '' interior quadSquare = (φ.symm ∘ U.face g) '' interior stdTriangle := by
      rw [interior_quadSquare, hH.image_interior, h₁, interior_stdTriangle, image_comp,
        show U.face g '' stdTriangleInterior = U.openFace g from rfl, ← hR,
        edgeRegion_eq_of_sides h₁ h₂ fun e' => hne (congrArg Prod.fst e')]
    obtain ⟨ψ, -, hψ, -, hψf, hψe⟩ := exists_lift_of_convex isCompact_quadSquare
      convex_quadSquare
      ⟨(2⁻¹ : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1), by
        rw [interior_quadSquare]; simp [openQuadSquare]; norm_num⟩
      isCompact_stdTriangle convex_stdTriangle
      ⟨(1 / 4 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1), by
        rw [interior_stdTriangle]; simp [stdTriangleInterior]; norm_num⟩
      hH.continuousOn (φ.symm.continuous.comp_continuousOn (U.face_continuousOn g))
      hH.finite_fibre
      (fun y => (U.finite_face_fibre g (φ y)).subset fun z ⟨hz, hy⟩ =>
        ⟨hz, φ.symm_apply_eq.1 hy⟩)
      (by rw [interior_quadSquare]; exact hH.eq_of_apply_eq)
      (fun x hx z hz e' => (U.eq_of_face_eq_interior hz (interior_stdTriangle ▸ hx)
        (φ.symm.injective e')).2)
      hR'
    -- four corners of the square would match three corners of the triangle
    have key : ψ '' range stdTriangleVertex = range squareVertex := by
      have hiff : ∀ z ∈ stdTriangle, ψ z ∈ range squareVertex ↔ z ∈ range stdTriangleVertex :=
        fun z hz => by
          rw [← hH.mem_marked_iff _ (hψ.mapsTo hz), hψe z hz, ← U.face_mem_marked_iff (f := g) hz]
          exact apply_mem_marked_iff h.isotopic.symm
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨z, ⟨k, rfl⟩, rfl⟩
        exact (hiff _ (stdTriangleVertex_mem k)).2 ⟨k, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hψ.surjOn (show y ∈ quadSquare by
          obtain ⟨k, rfl⟩ := hy
          fin_cases k <;> simp [squareVertex, quadSquare])
        exact ⟨z, (hiff z hz).1 hy, rfl⟩
    have h4 : (range squareVertex).ncard = 4 := by
      rw [← image_univ, ncard_image_of_injective _ injective_squareVertex, ncard_univ]
      simp
    have h3 : (range stdTriangleVertex).ncard = 3 := by
      rw [← image_univ, ncard_image_of_injective _ injective_stdTriangleVertex, ncard_univ]
      simp
    have := ncard_image_le (f := ψ) (finite_range stdTriangleVertex)
    rw [key, h4, h3] at this
    omega

/-- The image of the region of an edge lies in the region of the other edge. -/
lemma image_edgeRegion_subset (h : T.MatchesOff U a π φ) :
    φ '' T.edgeRegion a ⊆ U.edgeRegion (π a) := by
  rcases U.subset_edgeRegion_or_openFace (π a)
      ((T.isPreconnected_edgeRegion a).image φ φ.continuous.continuousOn)
      (h.image_cutSkeleton ▸ (T.disjoint_edgeRegion_cutSkeleton a).image φ.injective.injOn
        (subset_univ _) (subset_univ _)) with hr | ⟨g, -, hr⟩
  · exact hr
  refine absurd (hr.antisymm fun z hz => ?_) (h.image_edgeRegion_ne g)
  have hd : Disjoint (φ.symm '' U.openFace g) (T.cutSkeleton a) := by
    rw [show T.cutSkeleton a = φ.symm '' U.cutSkeleton (π a) by
      rw [← h.image_cutSkeleton]; exact (φ.symm_image_image _).symm]
    exact (U.disjoint_openFace_cutSkeleton (π a) g).image φ.symm.injective.injOn
      (subset_univ _) (subset_univ _)
  obtain ⟨x, hx⟩ := T.edgeRegion_nonempty a
  have hmem : x ∈ φ.symm '' U.openFace g :=
    ⟨φ x, hr (mem_image_of_mem φ hx), φ.symm_apply_apply x⟩
  rcases T.subset_edgeRegion_or_openFace a
      ((U.isPreconnected_openFace g).image φ.symm φ.symm.continuous.continuousOn) hd
      with hc | ⟨f, hf, hc⟩
  · exact ⟨φ.symm z, hc (mem_image_of_mem _ hz), φ.apply_symm_apply z⟩
  · exact absurd (hc hmem) ((T.disjoint_edgeRegion_openFace a hf).notMem_of_mem_left hx)

/-- The regions of the two edges are matched. -/
lemma image_edgeRegion (h : T.MatchesOff U a π φ) :
    φ '' T.edgeRegion a = U.edgeRegion (π a) := by
  have hs := h.symm.image_edgeRegion_subset
  rw [π.symm_apply_apply] at hs
  exact h.image_edgeRegion_subset.antisymm fun y hy =>
    ⟨φ.symm y, hs ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩

/-- If the exchanged edge of `T` is a boundary edge, then so is that of `U`, and they are
matched. -/
lemma image_inner_of_isBoundary (h : T.MatchesOff U a π φ) (hb : (T.edge a).IsBoundary) :
    (U.edge (π a)).IsBoundary ∧ φ '' (T.edge a).inner = (U.edge (π a)).inner := by
  have hsub : φ '' (T.edge a).inner ⊆ (U.edge (π a)).inner := by
    rintro _ ⟨x, hx, rfl⟩
    rcases h.image_edgeRegion.subset (mem_image_of_mem φ (Or.inl hx)) with hin | hin
    · exact hin
    · obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 hin
      have := isInteriorPoint_homeomorph φ.symm (U.isInteriorPoint_of_mem_openFace hp)
      rw [φ.symm_apply_apply] at this
      exact absurd (hb hx) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this)
  have hb' : (U.edge (π a)).IsBoundary := by
    refine (U.edge (π a)).isInterior_or_isBoundary.resolve_left fun hi => ?_
    obtain ⟨x, hx⟩ := (T.edge a).inner_nonempty
    have := isInteriorPoint_homeomorph φ.symm (hi (hsub (mem_image_of_mem φ hx)))
    rw [φ.symm_apply_apply] at this
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this (hb hx)
  refine ⟨hb', hsub.antisymm fun y hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  rcases h.symm.image_edgeRegion.subset (mem_image_of_mem φ.symm (Or.inl hy)) with hin | hin
  · rwa [π.symm_apply_apply] at hin
  · obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 hin
    have := isInteriorPoint_homeomorph φ (T.isInteriorPoint_of_mem_openFace hp)
    rw [φ.apply_symm_apply] at this
    exact absurd (hb' hy) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this)

/-- Matched edges are interior together, the exchanged ones included. -/
theorem isInterior_iff (h : T.MatchesOff U a π φ) (j : Fin T.numEdges) :
    (U.edge (π j)).IsInterior ↔ (T.edge j).IsInterior := by
  suffices key : ∀ {T U : IdealTriangulation S} {a : Fin T.numEdges}
      {π : Fin T.numEdges ≃ Fin U.numEdges} {φ : S.carrier ≃ₜ S.carrier} (_ : T.MatchesOff U a π φ)
      (j : Fin T.numEdges), (T.edge j).IsBoundary → (U.edge (π j)).IsBoundary by
    have excl : ∀ {V : IdealTriangulation S} (i : Fin V.numEdges),
        (V.edge i).IsInterior ↔ ¬(V.edge i).IsBoundary := fun {V} i => by
      refine ⟨fun hi hb => ?_, fun hn => (V.edge i).isInterior_or_isBoundary.resolve_right hn⟩
      obtain ⟨x, hx⟩ := (V.edge i).inner_nonempty
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hi hx) (hb hx)
    rw [excl, excl]
    refine not_congr ⟨fun hb => ?_, key h j⟩
    have := key h.symm (π j) hb
    rwa [π.symm_apply_apply] at this
  intro T U a π φ h j hb
  rcases eq_or_ne j a with rfl | hj
  · exact (h.image_inner_of_isBoundary hb).1
  · refine (U.edge (π j)).isInterior_or_isBoundary.resolve_left fun hi => ?_
    obtain ⟨x, hx⟩ := (T.edge j).inner_nonempty
    have := isInteriorPoint_homeomorph φ.symm
      (hi (h.image_inner j hj ▸ mem_image_of_mem φ hx))
    rw [φ.symm_apply_apply] at this
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left this (hb hx)

/-- If the exchanged edge of `T` has two sides on one face, then so has that of `U`. -/
lemma exists_folded (h : T.MatchesOff U a π φ) {f : Fin T.numFaces} {n : Fin 3}
    (h₀ : T.side f n = a) (h₁ : T.side f (n + 1) = a) :
    ∃ g m, U.side g m = π a ∧ U.side g (m + 1) = π a := by
  have hne : (f, n) ≠ (f, n + 1) := fun e =>
    (show ∀ m : Fin 3, m ≠ m + 1 by decide) n (congrArg Prod.snd e)
  have hi : (T.edge a).IsInterior := by
    refine (T.edge a).isInterior_or_isBoundary.resolve_right fun hb => ?_
    obtain ⟨q, hq⟩ := ncard_eq_one.1 (T.ncard_boundary a hb)
    exact hne ((hq.subset (show (f, n) ∈ _ from h₀)).trans
      (hq.subset (show (f, n + 1) ∈ _ from h₁)).symm)
  rcases U.exists_sides_of_isInterior ((h.isInterior_iff a).2 hi) with
    hf | ⟨g₁, m₁, g₂, m₂, hg, k₁, k₂⟩
  · exact hf
  exfalso
  obtain ⟨H, hH⟩ := U.exists_quadChart (k₂.trans k₁.symm) hg
  refine false_of_folded_region (H := φ.symm ∘ H) (D := openQuadSquare) h₀ h₁
    (interior_quadSquare ▸ isOpen_interior) (interior_quadSquare ▸ convex_quadSquare.interior)
    (φ.symm.continuous.comp_continuousOn
      (hH.continuousOn.mono (interior_quadSquare ▸ interior_subset)))
    (φ.symm.injective.comp_injOn hH.injOn) ?_
  rw [image_comp, hH.image_interior, k₁, ← edgeRegion_eq_of_sides k₁ k₂ fun e =>
    hg (congrArg Prod.fst e), h.symm.image_edgeRegion, π.symm_apply_apply,
    edgeRegion_eq_of_sides h₀ h₁ hne, union_self]

end MatchesOff

end IdealTriangulation

end Canon

end
