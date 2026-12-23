import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.QuadChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The region around one edge

Off the marked points and all edges but one, the surface falls into the region around that edge,
made of the open edge and the open faces along it, and the other open faces. A homeomorphism
preserves interior points. A face with two sides on one edge gives a region that is no plane
domain, since the angle about the corner between those sides has no continuous argument there.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

/-- A homeomorphism between surfaces takes interior points to interior points. -/
theorem isInteriorPoint_homeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] (φ : M ≃ₜ M) {x : M}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : (𝓡∂ 2).IsInteriorPoint (φ x) := by
  set e := extChartAt (𝓡∂ 2) x
  have hp : e x ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.1 hx
  have h := isInteriorPoint_of_plane_injOn (γ := φ ∘ e.symm) isOpen_interior
    (φ.continuous.comp_continuousOn ((continuousOn_extChartAt_symm x).mono interior_subset))
    (φ.injective.comp_injOn (e.symm.injOn.mono interior_subset)) hp
  rwa [Function.comp_apply, e.left_inv (mem_extChartAt_source x)] at h

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) (a : Fin T.numEdges)

/-- The skeleton without one open edge. -/
def cutSkeleton : Set S.carrier :=
  (S.marked : Set S.carrier) ∪ ⋃ (j) (_ : j ≠ a), (T.edge j).inner

/-- The open edge and the open faces that have it as a side. -/
def edgeRegion : Set S.carrier :=
  (T.edge a).inner ∪ ⋃ (p : Fin T.numFaces × Fin 3) (_ : T.side p.1 p.2 = a), T.openFace p.1

variable {T a}

/-- An open face lies in the region of each edge along it. -/
lemma openFace_subset_edgeRegion {f : Fin T.numFaces} {n : Fin 3} (h : T.side f n = a) :
    T.openFace f ⊆ T.edgeRegion a :=
  fun _ hx => .inr (mem_iUnion₂.2 ⟨(f, n), h, hx⟩)

variable (T a)

/-- An open face misses the skeleton less an edge. -/
lemma disjoint_openFace_cutSkeleton (f : Fin T.numFaces) :
    Disjoint (T.openFace f) (T.cutSkeleton a) :=
  (T.disjoint_openFace_skeleton f).mono_right
    (union_subset_union_right _ (iUnion₂_subset fun j _ =>
      subset_iUnion (fun j => (T.edge j).inner) j))

/-- The region of an edge misses the skeleton without it. -/
lemma disjoint_edgeRegion_cutSkeleton : Disjoint (T.edgeRegion a) (T.cutSkeleton a) := by
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact (T.edge a).notMem_marked t ht
  · exact disjoint_iUnion₂_right.2 fun j hj => (T.edge_disjoint hj).symm
  · exact disjoint_iUnion₂_left.2 fun p _ => T.disjoint_openFace_cutSkeleton a p.1

/-- Outside the skeleton less an edge one is in the region of this edge or in another face. -/
lemma mem_edgeRegion_or_exists {x : S.carrier} (hx : x ∉ T.cutSkeleton a) :
    x ∈ T.edgeRegion a ∨ ∃ f, (∀ n, T.side f n ≠ a) ∧ x ∈ T.openFace f := by
  rcases T.cover x with h | ⟨i, hi⟩ | ⟨f, hf⟩
  · exact absurd (Or.inl h) hx
  · rcases eq_or_ne i a with rfl | hne
    · exact .inl (.inl hi)
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨i, hne, hi⟩)) hx
  · by_cases h : ∃ n, T.side f n = a
    · obtain ⟨n, hn⟩ := h
      exact .inl (openFace_subset_edgeRegion hn hf)
    · exact .inr ⟨f, fun n hn => h ⟨n, hn⟩, hf⟩

/-- The region of an edge is not empty. -/
lemma edgeRegion_nonempty : (T.edgeRegion a).Nonempty :=
  (T.edge a).inner_nonempty.mono subset_union_left

/-- An open side of a face is in the closure of the open face. -/
lemma inner_subset_closure_openFace {f : Fin T.numFaces} {n : Fin 3} :
    (T.edge (T.side f n)).inner ⊆ closure (T.openFace f) := by
  rw [← (T.face_side f n).image_eq]
  refine (image_mono (stdTriangleSide_subset n)).trans ?_
  have hcl : closure stdTriangleInterior = stdTriangle := by
    rw [← interior_stdTriangle, convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
      ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
        rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩,
      isCompact_stdTriangle.isClosed.closure_eq]
  conv_lhs => rw [← hcl]
  exact ContinuousOn.image_closure (by rw [hcl]; exact T.face_continuousOn f)

/-- The region of an edge is connected. -/
lemma isPreconnected_edgeRegion : IsPreconnected (T.edgeRegion a) := by
  obtain ⟨x, hx⟩ := (T.edge a).inner_nonempty
  have hpiece : ∀ f n, T.side f n = a → IsPreconnected ((T.edge a).inner ∪ T.openFace f) :=
    fun f n h => (T.isPreconnected_openFace f).subset_closure subset_union_right
      (union_subset (h ▸ T.inner_subset_closure_openFace) subset_closure)
  have he : T.edgeRegion a = ⋃₀ ((fun p : Fin T.numFaces × Fin 3 =>
      (T.edge a).inner ∪ T.openFace p.1) '' {p | T.side p.1 p.2 = a}) := by
    ext y
    simp only [edgeRegion, mem_union, mem_iUnion, sUnion_image, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨p, hp, h⟩)
      · obtain ⟨p, hp⟩ := T.exists_side_eq a
        exact ⟨p, hp, .inl h⟩
      · exact ⟨p, hp, .inr h⟩
    · rintro ⟨p, hp, h | h⟩
      exacts [.inl h, .inr ⟨p, hp, h⟩]
  rw [he]
  refine isPreconnected_sUnion x _ ?_ ?_
  · rintro _ ⟨p, -, rfl⟩
    exact .inl hx
  · rintro _ ⟨p, hp, rfl⟩
    exact hpiece p.1 p.2 hp

/-- A connected set off the skeleton less an edge lies in the region of the edge or in one face
away from it. -/
lemma subset_edgeRegion_or_openFace {C : Set S.carrier} (hC : IsPreconnected C)
    (hd : Disjoint C (T.cutSkeleton a)) :
    C ⊆ T.edgeRegion a ∨ ∃ f, (∀ n, T.side f n ≠ a) ∧ C ⊆ T.openFace f := by
  refine or_iff_not_imp_right.2 fun hn x hx => ?_
  refine (T.mem_edgeRegion_or_exists a (hd.notMem_of_mem_left hx)).resolve_right
    fun ⟨f, hf, hxf⟩ => hn ⟨f, hf, ?_⟩
  refine hC.subset_left_of_subset_union (T.isOpen_openFace f) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨x, hx, hxf⟩
  by_cases hcl : y ∈ closure (T.openFace f)
  · obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono stdTriangleInterior_subset)
      (isCompact_stdTriangle.image_of_continuousOn (T.face_continuousOn f)).isClosed hcl
    rcases mem_stdTriangle_cases hz with h | ⟨k, hk⟩ | ⟨k, rfl⟩
    · exact .inl ⟨z, h, rfl⟩
    · have : T.face f z ∈ T.cutSkeleton a :=
        .inr (mem_iUnion₂.2 ⟨T.side f k, hf k, (T.face_side f k).mapsTo hk⟩)
      exact absurd this (hd.notMem_of_mem_left hy)
    · exact absurd (Or.inl (T.face_vertex_mem_marked f k)) (hd.notMem_of_mem_left hy)
  · exact .inr hcl

variable {T a}

/-- The region of an edge between two sides, as a union of the two open faces and the edge. -/
lemma edgeRegion_eq_of_sides {f₁ f₂ : Fin T.numFaces} {n₁ n₂ : Fin 3} (h₁ : T.side f₁ n₁ = a)
    (h₂ : T.side f₂ n₂ = a) (hne : (f₁, n₁) ≠ (f₂, n₂)) :
    T.edgeRegion a = T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge a).inner := by
  refine Subset.antisymm (union_subset subset_union_right (iUnion₂_subset fun p hp => ?_))
    (union_subset (union_subset (openFace_subset_edgeRegion h₁) (openFace_subset_edgeRegion h₂))
      subset_union_left)
  rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f₁, n₁)) (b := (f₂, n₂))
    (c := p) h₁ h₂ hp with e | e | e
  · exact absurd e hne
  · exact e ▸ subset_union_left.trans subset_union_left
  · exact e ▸ subset_union_right.trans subset_union_left

/-- A face with two sides on one edge gives no plane domain. -/
theorem false_of_folded_region {f : Fin T.numFaces} {n : Fin 3} (h₀ : T.side f n = a)
    (h₁ : T.side f (n + 1) = a) {H : EuclideanPlane → S.carrier} {D : Set EuclideanPlane}
    (hD : IsOpen D) (hDc : Convex ℝ D) (hH : ContinuousOn H D) (hi : InjOn H D)
    (himg : H '' D = T.openFace f ∪ (T.edge a).inner) : False := by
  classical
  set R := T.openFace f ∪ (T.edge a).inner
  set d : Fin 3 := n + 1
  have hd₂ : 2 + d = n := (show ∀ m : Fin 3, 2 + (m + 1) = m by decide) n
  have hd₀ : 0 + d = n + 1 := zero_add _
  have hd₁ : 1 + d = n + 2 := (show ∀ m : Fin 3, 1 + (m + 1) = m + 2 by decide) n
  have hne2 : T.side f (n + 2) ≠ a := fun h => by
    rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, n))
      (b := (f, n + 1)) (c := (f, n + 2)) h₀ h₁ h with e | e | e <;>
      revert e <;> simp [(show ∀ m : Fin 3, m ≠ m + 1 ∧ m ≠ m + 2 ∧ m + 1 ≠ m + 2 by decide) n]
  set h : EuclideanPlane → S.carrier := fun w => T.face f (triangleTurn d w)
  have hc : ContinuousOn h stdTriangle := (T.face_continuousOn f).comp
    (continuous_triangleTurn d).continuousOn fun w hw => triangleTurn_mem d hw
  set g : EuclideanPlane → ℝ := fun w => w 0 / (w 0 + w 1)
  set A := {w | w ∈ stdTriangle ∧ h w ∈ R}
  have hA : ∀ w ∈ A, w ∈ stdTriangleInterior ∨ w ∈ stdTriangleSide 0 ∨ w ∈ stdTriangleSide 2 := by
    rintro w ⟨hw, hR⟩
    have hnm : h w ∉ S.marked := by
      rcases hR with ⟨v, hv, e⟩ | ⟨t, ht, e⟩
      exacts [e ▸ T.notMem_marked f v hv, e ▸ (T.edge a).notMem_marked t ht]
    rcases mem_stdTriangle_cases hw with hw | ⟨k, hk⟩ | ⟨k, rfl⟩
    · exact .inl hw
    · rcases (show ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 by decide) k with rfl | rfl | rfl
      · exact .inr (.inl hk)
      · exfalso
        have : h w ∈ (T.edge (T.side f (n + 2))).inner :=
          (T.face_side f _).mapsTo (hd₁ ▸ triangleTurn_image_side d 1 ▸ mem_image_of_mem _ hk)
        rcases hR with m | m
        exacts [(T.edge_face_disjoint _ f).notMem_of_mem_left this m,
          (T.edge_disjoint hne2).notMem_of_mem_left this m]
      · exact .inr (.inr hk)
    · refine absurd ?_ hnm
      show T.face f _ ∈ S.marked
      rw [show stdTriangleVertex k = sidePath k 0 by simp [sidePath], triangleTurn_sidePath,
        show sidePath (k + d) 0 = stdTriangleVertex (k + d) by simp [sidePath]]
      exact T.face_vertex_mem_marked _ _
  have hg : ∀ w ∈ A, 0 < w 0 + w 1 ∧ (w ∈ stdTriangleSide 0 → g w = 1) ∧
      (w ∈ stdTriangleSide 2 → g w = 0) := by
    intro w hw
    refine ⟨?_, fun h0 => ?_, fun h2 => ?_⟩
    · rcases hA w hw with h | h | h
      · linarith [h.1, h.2.1]
      all_goals
        rcases stdTriangleSide_coord h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
          linarith [h.1, h.2.1, h.2.2]
    · rcases stdTriangleSide_coord h0 with ⟨-, a, b, c⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · simp [g, c, a.ne']
      all_goals exact absurd e (by decide)
    · rcases stdTriangleSide_coord h2 with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, a, b⟩
      iterate 2 exact absurd e (by decide)
      simp [g, a]
  have hexp : ∀ v ∈ A, ∀ w ∈ A, h v = h w →
      Circle.exp (2 * Real.pi * g v) = Circle.exp (2 * Real.pi * g w) := by
    intro v hv w hw e
    have hval : ∀ u ∈ A, u ∉ stdTriangleInterior → Circle.exp (2 * Real.pi * g u) = 1 :=
      fun u hu hun => by
        rcases (hA u hu).resolve_left hun with h | h
        · rw [(hg u hu).2.1 h]; simp
        · rw [(hg u hu).2.2 h]; simp
    by_cases hvi : v ∈ stdTriangleInterior
    · have e' := (T.eq_of_face_eq_interior (triangleTurn_mem d hw.1)
        (triangleTurn_mem_interior d hvi) e.symm).2
      have := congrArg (triangleTurn (-d)) e'
      rw [triangleTurn_add, triangleTurn_add, neg_add_cancel, triangleTurn_zero,
        triangleTurn_zero] at this
      rw [this]
    by_cases hwi : w ∈ stdTriangleInterior
    · have e' := (T.eq_of_face_eq_interior (triangleTurn_mem d hv.1)
        (triangleTurn_mem_interior d hwi) e).2
      have := congrArg (triangleTurn (-d)) e'
      rw [triangleTurn_add, triangleTurn_add, neg_add_cancel, triangleTurn_zero,
        triangleTurn_zero] at this
      rw [this]
    rw [hval v hv hvi, hval w hw hwi]
  have hsurj : ∀ x ∈ R, ∃ w ∈ A, h w = x := by
    intro x hx
    suffices ∃ v ∈ stdTriangle, T.face f v = x by
      obtain ⟨v, hv, rfl⟩ := this
      have e : h (triangleTurn (-d) v) = T.face f v := by
        simp only [h]; rw [triangleTurn_add, add_neg_cancel, triangleTurn_zero]
      exact ⟨_, ⟨triangleTurn_mem _ hv, show h _ ∈ R from e ▸ hx⟩, e⟩
    rcases hx with ⟨v, hv, rfl⟩ | hx
    · exact ⟨v, stdTriangleInterior_subset hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := (T.face_side f n).surjOn (h₀.symm ▸ hx)
      exact ⟨v, stdTriangleSide_subset n hv, rfl⟩
  let P : S.carrier → Circle := fun x => Circle.exp (2 * Real.pi * g (Function.invFunOn h A x))
  have hP : ∀ w ∈ A, P (h w) = Circle.exp (2 * Real.pi * g w) := fun w hw =>
    hexp _ (Function.invFunOn_mem ⟨w, hw, rfl⟩) w hw (Function.invFunOn_eq ⟨w, hw, rfl⟩)
  have hgc : ContinuousOn g A := (PiLp.continuous_apply 2 _ 0).continuousOn.div
    ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).continuousOn
      fun w hw => (hg w hw).1.ne'
  have hPc : ContinuousOn P R := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    obtain ⟨K, hK, hKA⟩ := continuousOn_iff_isClosed.1
      ((Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hgc)) :
        ContinuousOn (fun w => Circle.exp (2 * Real.pi * g w)) A) C hC
    refine ⟨h '' (stdTriangle ∩ K), ((isCompact_stdTriangle.inter_right hK).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hxR⟩
      obtain ⟨w, hw, rfl⟩ := hsurj x hxR
      rw [mem_preimage, hP w hw] at hx
      exact ⟨⟨w, ⟨hw.1, (hKA.subset ⟨hx, hw⟩).1⟩, rfl⟩, hxR⟩
    · rintro ⟨⟨w, ⟨hw, hwK⟩, rfl⟩, hxR⟩
      refine ⟨?_, hxR⟩
      rw [mem_preimage, hP w ⟨hw, hxR⟩]
      exact (hKA.symm.subset ⟨hwK, hw, hxR⟩).1
  -- lift the angle over the plane domain
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := T.openFace_nonempty f
    obtain ⟨y, hy, -⟩ : x ∈ H '' D := himg.symm ▸ Or.inl hx
    exact ⟨y, hy⟩
  have : ContractibleSpace D := hDc.contractibleSpace hDne
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨y₀, hy₀⟩ := hDne
  let F : C(D, Circle) := ⟨fun y => P (H y), hPc.comp_continuous hH.domRestrict
    fun y => himg.subset ⟨y, y.2, rfl⟩⟩
  obtain ⟨r₀, hr₀⟩ := Circle.exp_surjective (F ⟨y₀, hy₀⟩)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ⟨y₀, hy₀⟩ r₀ hr₀
  let back : A → D := fun w => ⟨Function.invFunOn H D (h w),
    Function.invFunOn_mem (himg.symm.subset w.2.2 : h w ∈ H '' D)⟩
  have hback : ∀ w : A, H (back w) = h w := fun w =>
    Function.invFunOn_eq (himg.symm.subset w.2.2 : h w ∈ H '' D)
  have hbc : Continuous back := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    rw [ContinuousAt, tendsto_nhds]
    intro W hW hwW
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have hop : IsOpen (H '' (D ∩ W')) := isOpen_image_of_plane_injOn (hD.inter hW')
      (hH.mono inter_subset_left) (hi.mono inter_subset_left)
    filter_upwards [(hc.domRestrict.comp (continuous_inclusion fun v (hv : v ∈ A) => hv.1)
      ).continuousAt.preimage_mem_nhds
      (hop.mem_nhds ⟨back w, ⟨(back w).2, hwW⟩, hback w⟩)] with v hv
    obtain ⟨y, hy, hye⟩ := hv
    have e : (back v : EuclideanPlane) = y := hi (back v).2 hy.1 ((hback v).trans hye.symm)
    show (back v : EuclideanPlane) ∈ W'
    exact e ▸ hy.2
  let u : A → ℝ := fun w => L (back w) - 2 * Real.pi * g w
  have huc : Continuous u := (L.continuous.comp hbc).sub (continuous_const.mul hgc.domRestrict)
  have huz : ∀ w, Circle.exp (u w) = 1 := fun w => by
    have e := congrFun hL (back w)
    simp only [Function.comp_apply] at e
    simp only [u, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, e, F, ContinuousMap.coe_mk,
      hback, hP w w.2, mul_inv_cancel]
  have hApre : IsPreconnected A := by
    have hint : IsPreconnected stdTriangleInterior :=
      interior_stdTriangle ▸ convex_stdTriangle.interior.isPreconnected
    refine hint.subset_closure (fun w hw => ⟨stdTriangleInterior_subset hw, .inl
      ⟨_, triangleTurn_mem_interior d hw, rfl⟩⟩) fun w hw => ?_
    rw [← interior_stdTriangle, convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
      ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
        rw [interior_stdTriangle]; norm_num [stdTriangleInterior]⟩]
    exact subset_closure hw.1
  have : PreconnectedSpace A := Subtype.preconnectedSpace hApre
  obtain ⟨w₀, hw₀, hw₀e⟩ : ∃ w₀ ∈ A, w₀ ∈ stdTriangleSide 2 := by
    obtain ⟨x, hx⟩ := (T.edge a).inner_nonempty
    obtain ⟨v, hv, rfl⟩ := (T.face_side f n).surjOn (h₀.symm ▸ hx)
    rw [← hd₂, ← triangleTurn_image_side] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨stdTriangleSide_subset 2 hw, Or.inr hx⟩, hw⟩
  obtain ⟨w₁, hw₁, hw₁e, hw₁h⟩ : ∃ w₁ ∈ A, w₁ ∈ stdTriangleSide 0 ∧ h w₁ = h w₀ := by
    have hx : h w₀ ∈ (T.edge a).inner := h₀ ▸ (T.face_side f n).mapsTo
      (hd₂ ▸ triangleTurn_image_side d 2 ▸ mem_image_of_mem _ hw₀e)
    obtain ⟨v, hv, hve⟩ := (T.face_side f (n + 1)).surjOn (h₁.symm ▸ hx)
    rw [← hd₀, ← triangleTurn_image_side] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, ⟨stdTriangleSide_subset 0 hw, ?_⟩, hw, hve⟩
    show h w ∈ R
    rw [show h w = h w₀ from hve]
    exact .inr hx
  have hconst : u ⟨w₀, hw₀⟩ = u ⟨w₁, hw₁⟩ := by
    exact isPreconnected_univ.constant_of_mapsTo (T := Circle.exp ⁻¹' {1})
      (isDiscrete_iff_discreteTopology.2 (Circle.isCoveringMap_exp 1).1) huc.continuousOn
      (fun w _ => huz w) (mem_univ _) (mem_univ _)
  have hb : back ⟨w₀, hw₀⟩ = back ⟨w₁, hw₁⟩ := Subtype.ext (by simp [back, hw₁h])
  simp only [u, hb, (hg w₀ hw₀).2.2 hw₀e, (hg w₁ hw₁).2.1 hw₁e] at hconst
  linarith [Real.pi_pos]

end IdealTriangulation

end Canon

end
