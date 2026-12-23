/-
Ideal triangulations of compact oriented surfaces with enough marked points.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Existence
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherNotions.LocallyPlanar.EdgeEnds
import Canon.Lemmas.Surface.Barycentric
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.IdealTriangulation.PuncturedBordered
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.PuncturedBoundaryFinite
import Canon.Lemmas.Surface.TypeBoundary

/-!
# Ideal triangulations of compact oriented surfaces after marking more points

Every compact oriented surface, connected or not, with or without boundary, has an ideal
triangulation once enough points are marked, and any finite set of points may be among the
marked ones.  A connected surface with boundary is triangulated as a bordered surface, a closed
one through the classification, and the components are put together.

## Main results

* `Surface.exists_idealTriangulation_compl_of_connected`: one component.
* `Surface.exists_idealTriangulation_compl_superset`: the general case.
* `Surface.exists_puncturedIdealTriangulation_superset`: the same by closed triangles.
* `Surface.PuncturedIdealTriangulation.closure_edgeSet_inter`: the ends of an edge.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

universe u

namespace Surface

/-- The empty set has the ideal triangulation without faces. -/
theorem nonempty_idealTriangulation_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    Nonempty (IdealTriangulation X Empty Empty) := by
  have : IsEmpty (IdealRealization (fun f : Empty => f.elim : Empty → Fin 3 → Empty)) :=
    ⟨fun z => by
      obtain ⟨f, -⟩ := IdealRealization.exists_rep z
      exact f.elim⟩
  exact ⟨⟨fun f => f.elim, inferInstance, fun e => e.elim, fun p => p.1.elim, Homeomorph.empty⟩⟩

section Component

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- **One component.**  A compact connected oriented surface has an ideal triangulation once
finitely many points are marked, and these may include any given finite set. -/
theorem exists_idealTriangulation_compl_of_connected (oK : Manifold.Orientation (𝓡∂ 2) K)
    {M : Set K} (hM : M.Finite) :
    ∃ P : Set K, P.Finite ∧ M ⊆ P ∧
      ∃ (F E : Type), Nonempty (IdealTriangulation ↥Pᶜ F E) := by
  classical
  rcases ((𝓡∂ 2).boundary K).eq_empty_or_nonempty with hbd | hbd
  · -- a closed surface: at least three marked points
    obtain ⟨y⟩ := (inferInstance : Nonempty K)
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hbd y
    have hg' : IsOfType K g 0 0 := hg.of_homeomorph
      ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ y)).trans (Homeomorph.Set.univ K))
    have : Infinite K := infinite_univ_iff.1
      (((𝓡∂ 2).infinite_interior (M := K)).mono (subset_univ _))
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq K 3
    have hcard : 3 ≤ (hM.toFinset ∪ t).card := ht ▸ Finset.card_le_card Finset.subset_union_right
    obtain ⟨F, E, T, -⟩ := GarsideBaxter.DonaldsonThomas.exists_idealTriangulation_injective_side
      hg' (hM.toFinset ∪ t) (Finset.card_pos.1 (by omega))
      (fun x hx => absurd hx (hg'.topManifold_boundary_eq_empty_iff.2 rfl ▸ notMem_empty x))
      (Or.inl (by omega)) fun _ => by omega
    refine ⟨(↑(hM.toFinset ∪ t) : Set K), Finset.finite_toSet _, ?_, F, E, ⟨T⟩⟩
    rw [Finset.coe_union, Finite.coe_toFinset]
    exact subset_union_left
  · -- a bordered surface: a point on every circle and one in the interior
    have hfin := finite_image_connectedComponentIn_boundary (S := K) (K := K) finite_empty
      Topology.IsOpenEmbedding.id (by simp)
    obtain ⟨y₀, hy₀⟩ := hbd
    let pick : Set K → K := fun c => if h : c.Nonempty then h.some else y₀
    let R := pick '' (connectedComponentIn ((𝓡∂ 2).boundary K) '' (𝓡∂ 2).boundary K)
    have hR : R.Finite := hfin.image pick
    obtain ⟨z, hz⟩ := ((𝓡∂ 2).dense_interior (M := K)).nonempty
    have hP : (M ∪ R ∪ {z}).Finite := (hM.union hR).union (finite_singleton z)
    have hPb : ∀ y ∈ (𝓡∂ 2).boundary K,
        (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ (M ∪ R ∪ {z})).Nonempty := fun y hy => by
      have hne : (connectedComponentIn ((𝓡∂ 2).boundary K) y).Nonempty :=
        ⟨y, mem_connectedComponentIn hy⟩
      refine ⟨pick (connectedComponentIn ((𝓡∂ 2).boundary K) y), ?_,
        Or.inl (Or.inr (mem_image_of_mem pick (mem_image_of_mem _ hy)))⟩
      simp only [pick, dif_pos hne, hne.some_mem]
    obtain ⟨F, E, lam, -⟩ := exists_idealTriangulation_isSmooth_compl_of_connected oK hP ⟨y₀, hy₀⟩
      hPb ⟨z, Or.inr rfl, hz⟩ ⟨(M ∪ R ∪ {z})ᶜ, hP.isClosed.isOpen_compl⟩ rfl
    exact ⟨M ∪ R ∪ {z}, hP, subset_union_left.trans subset_union_left, F, E, ⟨lam⟩⟩

end Component

section Sum

variable {S : Type*} [TopologicalSpace S] [T1Space S]

/-- Ideal triangulations of two disjoint open pieces give one of their union. -/
theorem exists_idealTriangulation_union {U C : Set S} (hU : IsOpen U) (hC : IsOpen C)
    (hd : Disjoint C U) {P Q : Set S} (hP : P.Finite) (hQ : Q.Finite) (hPC : P ⊆ C)
    (hQU : Q ⊆ U) {F₁ E₁ F₂ E₂ : Type} (T₁ : IdealTriangulation ↥(C \ P) F₁ E₁)
    (T₂ : IdealTriangulation ↥(U \ Q) F₂ E₂) :
    Nonempty (IdealTriangulation ↥((C ∪ U) \ (P ∪ Q)) (F₁ ⊕ F₂) (E₁ ⊕ E₂)) := by
  have h₁ : C \ P ⊆ (C ∪ U) \ (P ∪ Q) := fun x hx =>
    ⟨Or.inl hx.1, fun h => h.elim hx.2 fun h' => disjoint_left.1 hd hx.1 (hQU h')⟩
  have h₂ : U \ Q ⊆ (C ∪ U) \ (P ∪ Q) := fun x hx =>
    ⟨Or.inr hx.1, fun h => h.elim (fun h' => disjoint_left.1 hd (hPC h') hx.1) hx.2⟩
  have hW : IsOpen ((C ∪ U) \ (P ∪ Q)) := (hC.union hU).sdiff (hP.union hQ).isClosed
  have he₁ : Topology.IsOpenEmbedding (Set.inclusion h₁) :=
    Topology.IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal
      (hC.sdiff hP.isClosed).isOpenEmbedding_subtypeVal
  have he₂ : Topology.IsOpenEmbedding (Set.inclusion h₂) :=
    Topology.IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal
      (hU.sdiff hQ.isClosed).isOpenEmbedding_subtypeVal
  have hinj : Function.Injective (Sum.elim (Set.inclusion h₁) (Set.inclusion h₂)) := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (he₁.injective hxy)
    · have h : (x : S) = y := congrArg Subtype.val hxy
      exact (disjoint_left.1 hd x.2.1 (h ▸ y.2.1)).elim
    · have h : (x : S) = y := congrArg Subtype.val hxy
      exact (disjoint_left.1 hd y.2.1 (h ▸ x.2.1)).elim
    · exact congrArg Sum.inr (he₂.injective hxy)
  have hsurj : Function.Surjective (Sum.elim (Set.inclusion h₁) (Set.inclusion h₂)) := by
    rintro ⟨x, hx | hx, hxn⟩
    · exact ⟨Sum.inl ⟨x, hx, fun h => hxn (Or.inl h)⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx, fun h => hxn (Or.inr h)⟩, rfl⟩
  exact ⟨(T₁.sum T₂).congr
    ((he₁.sumElim he₂ hinj).isEmbedding.toHomeomorphOfSurjective hsurj)⟩

end Sum

section General

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A piece of the surface that is open, closed and connected has an ideal triangulation once
finitely many of its points are marked. -/
theorem exists_idealTriangulation_piece (o : Manifold.Orientation (𝓡∂ 2) S) {C : Set S}
    (hC : IsClopen C) (hconn : IsConnected C) {M : Set S} (hM : M.Finite) :
    ∃ P ⊆ C, P.Finite ∧ M ∩ C ⊆ P ∧
      ∃ (F E : Type), Nonempty (IdealTriangulation ↥(C \ P) F E) := by
  let X : Opens S := ⟨C, hC.isOpen⟩
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have : CompactSpace X := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  obtain ⟨P, hP, hMP, F, E, ⟨T⟩⟩ := exists_idealTriangulation_compl_of_connected
    (o.restrictOpens X) (hM.preimage Subtype.val_injective.injOn : (Subtype.val ⁻¹' M : Set X).Finite)
  refine ⟨Subtype.val '' P, ?_, hP.image _, fun x hx => ⟨⟨x, hx.2⟩, hMP hx.1, rfl⟩, F, E, ⟨?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine T.congr
    { toFun := fun z => ⟨z.1.1, z.1.2, fun ⟨w, hw, hwz⟩ => z.2 (Subtype.ext hwz ▸ hw)⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 ⟨_, h, rfl⟩⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- **Ideal triangulations exist.**  A compact oriented surface has an ideal triangulation once
finitely many points are marked, and these may include any given finite set. -/
theorem exists_idealTriangulation_compl_superset (o : Manifold.Orientation (𝓡∂ 2) S) {M : Set S}
    (hM : M.Finite) :
    ∃ P : Set S, P.Finite ∧ M ⊆ P ∧
      ∃ (F E : Type), Nonempty (IdealTriangulation ↥Pᶜ F E) := by
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : (range (connectedComponent : S → Set S)).Finite := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => connectedComponent x)
      (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (t.finite_toSet.image fun x : S => connectedComponent x).subset ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨x, hx, connectedComponent_eq hy⟩
  suffices h : ∀ D : Set (Set S), D.Finite → D ⊆ range (connectedComponent : S → Set S) →
      ∃ P ⊆ ⋃₀ D, P.Finite ∧ M ∩ ⋃₀ D ⊆ P ∧
        ∃ (F E : Type), Nonempty (IdealTriangulation ↥(⋃₀ D \ P) F E) by
    obtain ⟨P, -, hP, hMP, F, E, ⟨T⟩⟩ := h _ hfin subset_rfl
    have huniv : ⋃₀ range (connectedComponent : S → Set S) = univ :=
      eq_univ_of_forall fun x => ⟨_, ⟨x, rfl⟩, mem_connectedComponent⟩
    refine ⟨P, hP, fun x hx => hMP ⟨hx, huniv ▸ mem_univ x⟩, F, E,
      ⟨T.congr (Homeomorph.setCongr ?_)⟩⟩
    rw [huniv, compl_eq_univ_sdiff]
  intro D hD
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    intro _
    have : IsEmpty ↥(⋃₀ (∅ : Set (Set S)) \ ∅) := ⟨fun x => by simpa using x.2⟩
    exact ⟨∅, empty_subset _, finite_empty, by simp, Empty, Empty,
      nonempty_idealTriangulation_of_isEmpty _⟩
  | @insert C D hCD hDfin ih =>
    intro hsub
    obtain ⟨Q, hQU, hQ, hMQ, F₂, E₂, ⟨T₂⟩⟩ := ih fun x hx => hsub (mem_insert_of_mem C hx)
    obtain ⟨y, rfl⟩ := hsub (mem_insert C D)
    obtain ⟨P, hPC, hP, hMP, F₁, E₁, ⟨T₁⟩⟩ := exists_idealTriangulation_piece o
      (C := connectedComponent y) (isClopen_connectedComponent y) isConnected_connectedComponent hM
    have hU : IsOpen (⋃₀ D) := isOpen_sUnion fun A hA => by
      obtain ⟨x, rfl⟩ := hsub (mem_insert_of_mem _ hA)
      exact isOpen_connectedComponent
    have hd : Disjoint (connectedComponent y) (⋃₀ D) := by
      rw [disjoint_sUnion_right]
      intro A hA
      obtain ⟨x, rfl⟩ := hsub (mem_insert_of_mem _ hA)
      exact connectedComponent_disjoint fun h => hCD (h.symm ▸ hA)
    rw [sUnion_insert]
    refine ⟨P ∪ Q, union_subset_union hPC hQU, hP.union hQ, ?_, _, _,
      exists_idealTriangulation_union hU isOpen_connectedComponent hd hP hQ hPC hQU T₁ T₂⟩
    rw [inter_union_distrib_left]
    exact union_subset_union hMP hMQ

/-- **Triangulations by closed triangles exist**, with any given finite set among the
vertices. -/
theorem exists_puncturedIdealTriangulation_superset (o : Manifold.Orientation (𝓡∂ 2) S)
    {M : Set S} (hM : M.Finite) :
    ∃ P : Set S, M ⊆ P ∧ ∃ (F E : Type), Nonempty (PuncturedIdealTriangulation S P F E) := by
  obtain ⟨P, hP, hMP, F, E, ⟨T⟩⟩ := exists_idealTriangulation_compl_superset o hM
  have := T.finite_faces
  let j : IdealRealization T.side → S := fun z => (T.toHomeomorph z : S)
  have hj : Topology.IsOpenEmbedding j :=
    hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding
  have hr : range j = Pᶜ := by
    change range (Subtype.val ∘ T.toHomeomorph) = Pᶜ
    rw [range_comp, T.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨T', -, -⟩ := IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding
    T.side_le_two T.side_surjective hP hj hr (by rw [hr]; exact dense_compl_of_finite hP)
    (IdealRealization.ncard_eq_card_quot_cornerGlued T.side_le_two hP hj hr).ge
  exact ⟨P, hMP, F, E, ⟨T'⟩⟩

end General

namespace PuncturedIdealTriangulation

variable {F E : Type*} {Sbar : Type*} [TopologicalSpace Sbar] [T2Space Sbar] {V : Set Sbar}

/-- **The ends of an edge.**  The closure of an edge holds two vertices, the two ends of any of
its sides. -/
theorem closure_edgeSet_inter (T : PuncturedIdealTriangulation Sbar V F E) (q : F) (l : Fin 3) :
    closure (Subtype.val '' T.toIdealTriangulation.edgeSet (T.side q l)) ∩ V =
      {T.faceMap q (triangleCorner l), T.faceMap q (triangleCorner (l + 1))} := by
  have hr : (range (Subtype.val : ↥Vᶜ → Sbar))ᶜ = V := by rw [Subtype.range_coe, compl_compl]
  have h := FurtherNotions.LocallyPlanar.closure_edgeSet_inter (ι := Subtype.val)
    T.toIdealTriangulation T.continuous_faceMap (fun _ _ => rfl) (fun f k => by
      rw [← mem_compl_iff, hr, T.faceMap_mem_iff]
      exact ⟨k, Pi.single_eq_same k 1⟩) q l
  rwa [hr] at h

end PuncturedIdealTriangulation

end Surface
