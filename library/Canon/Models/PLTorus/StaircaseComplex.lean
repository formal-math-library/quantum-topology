import Canon.Models.PLTorus.Header


open Geometry Geometry.SimplicialComplex

noncomputable section

namespace PLTorusModel


theorem faceTable_nonempty : ∀ u ∈ faceTable, u.Nonempty := by
  decide +kernel

theorem faceTable_card_two : ∀ u ∈ faceTable, u.card = 2 → u ∈ edges := by
  decide +kernel

theorem faceTable_card_three : ∀ u ∈ faceTable, u.card = 3 → u ∈ triangles := by
  decide +kernel

def cycleFaces : Finset (Finset (Fin 6)) :=
  Finset.univ.image (fun k => {k}) ∪ Finset.univ.image (fun k => {k, k + 1})

theorem cycleFaces_image (v : Vtx) :
    cycleFaces.image (fun s => s.image (hexagon v)) = linkTable v := by
  revert v; decide +kernel

theorem pair_mem_cycleFaces :
    ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j → ({i, j} : Finset (Fin 6)) ∈ cycleFaces := by
  decide

theorem cycleGraph_adj_succ : ∀ k : Fin 6, (SimpleGraph.cycleGraph 6).Adj k (k + 1) := by
  decide

theorem edges_subset_faceTable : edges ⊆ faceTable :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem triangles_subset_faceTable : triangles ⊆ faceTable :=
  fun _ h => Finset.mem_union_right _ h

theorem ofSimpleGraph_cycleGraph_faces :
    (AbstractSimplicialComplex.ofSimpleGraph (SimpleGraph.cycleGraph 6)).faces =
      (cycleFaces : Set (Finset (Fin 6))) := by
  ext s
  constructor
  · rintro (⟨k, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    · revert he
      refine Sym2.ind (fun i j hij => ?_) e
      rw [Sym2.toFinset_mk_eq]
      exact pair_mem_cycleFaces i j ((SimpleGraph.mem_edgeSet _).1 hij)
  · intro hs
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨k, rfl⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨s(k, k + 1), (SimpleGraph.mem_edgeSet _).2 (cycleGraph_adj_succ k),
        Sym2.toFinset_mk_eq⟩


theorem vtx_eq_basisFun (v : Vtx) :
    vtx v = (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis (finProdFinEquiv v) := by
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

theorem vtx_injective : Function.Injective vtx := fun a b h =>
  finProdFinEquiv.injective ((EuclideanSpace.basisFun (Fin 9) ℝ).toBasis.injective
    (by rw [← vtx_eq_basisFun, ← vtx_eq_basisFun, h]))

theorem affineIndependent_of_subset_range {S : Set E9} (hS : S ⊆ Set.range vtx) :
    AffineIndependent ℝ (Subtype.val : S → E9) :=
  (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis.linearIndependent.affineIndependent.range.mono
    (hS.trans (by rintro _ ⟨v, rfl⟩; exact ⟨_, (vtx_eq_basisFun v).symm⟩))

theorem card_image_vtx (u : Finset Vtx) : (u.image vtx).card = u.card :=
  Finset.card_image_of_injective u vtx_injective

theorem singleton_union_image_vtx (a : Vtx) (u : Finset Vtx) :
    {vtx a} ∪ u.image vtx = (insert a u).image vtx := by
  rw [Finset.image_insert, Finset.insert_eq]


theorem isRelLowerSet_staircaseFaces : IsRelLowerSet staircaseFaces Finset.Nonempty := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(faceTable_nonempty u hu).image vtx, fun t ht htne => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.subset_image_iff.1 ht
  exact ⟨w, faceTable_down u hu w (Finset.mem_powerset.2 hw) (Finset.image_nonempty.1 htne), rfl⟩

theorem iUnion_staircaseFaces_subset :
    (⋃ s ∈ staircaseFaces, (s : Set E9)) ⊆ Set.range vtx :=
  Set.iUnion₂_subset fun s hs x hx => by
    obtain ⟨u, -, rfl⟩ := hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨a, rfl⟩

def staircase : SimplicialComplex ℝ E9 :=
  ofAffineIndependent ⟨staircaseFaces, isRelLowerSet_staircaseFaces⟩
    (affineIndependent_of_subset_range iUnion_staircaseFaces_subset)

theorem staircaseComplexGoal : StaircaseComplexGoal :=
  ⟨staircase, rfl⟩


section Faces

variable {K : SimplicialComplex ℝ E9} (hK : K.faces = staircaseFaces)
include hK

theorem mem_faces_iff {s : Finset E9} : s ∈ K.faces ↔ ∃ u ∈ faceTable, u.image vtx = s := by
  rw [hK]
  exact Iff.rfl

theorem image_mem_faces {u : Finset Vtx} (hu : u ∈ faceTable) : u.image vtx ∈ K.faces :=
  (mem_faces_iff hK).2 ⟨u, hu, rfl⟩

theorem tableGoal_of_faces :
    (∀ p q : E9, (∃ s ∈ K.faces, s.card = 2 ∧ p ∈ s ∧ q ∈ s ∧ p ≠ q) ↔
      ∃ u w : Vtx, ({u, w} : Finset Vtx) ∈ edges ∧ u ≠ w ∧ p = vtx u ∧ q = vtx w) ∧
    ∀ t t' : Finset E9,
      (t ∈ K.faces ∧ t' ∈ K.faces ∧ t.card = 3 ∧ t'.card = 3 ∧ (t ∩ t').card = 2) ↔
      ∃ u ∈ triangles, ∃ u' ∈ triangles, (u ∩ u').card = 2 ∧ t = u.image vtx ∧
        t' = u'.image vtx := by
  refine ⟨fun p q => ⟨?_, ?_⟩, fun t t' => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, hcard, hp, hq, hpq⟩
    obtain ⟨x, hx, rfl⟩ := (mem_faces_iff hK).1 hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
    rw [card_image_vtx] at hcard
    have huw : u ≠ w := fun h => hpq (congrArg vtx h)
    have hx2 : ({u, w} : Finset Vtx) = x :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.2 ⟨hu, Finset.singleton_subset_iff.2 hw⟩)
        (by rw [hcard, Finset.card_pair huw])
    refine ⟨u, w, ?_, huw, rfl, rfl⟩
    rw [hx2]
    exact faceTable_card_two x hx hcard
  · rintro ⟨u, w, he, huw, rfl, rfl⟩
    refine ⟨({u, w} : Finset Vtx).image vtx, image_mem_faces hK (edges_subset_faceTable he), ?_,
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      fun h => huw (vtx_injective h)⟩
    rw [card_image_vtx, Finset.card_pair huw]
  · rintro ⟨ht, ht', h3, h3', h2⟩
    obtain ⟨u, hu, rfl⟩ := (mem_faces_iff hK).1 ht
    obtain ⟨u', hu', rfl⟩ := (mem_faces_iff hK).1 ht'
    rw [card_image_vtx] at h3 h3'
    rw [← Finset.image_inter _ _ vtx_injective, card_image_vtx] at h2
    exact ⟨u, faceTable_card_three u hu h3, u', faceTable_card_three u' hu' h3', h2, rfl, rfl⟩
  · rintro ⟨u, hu, u', hu', h2, rfl, rfl⟩
    refine ⟨image_mem_faces hK (triangles_subset_faceTable hu),
      image_mem_faces hK (triangles_subset_faceTable hu'), ?_, ?_, ?_⟩
    · rw [card_image_vtx]
      exact card_faces.1 u hu
    · rw [card_image_vtx]
      exact card_faces.1 u' hu'
    · rw [← Finset.image_inter _ _ vtx_injective, card_image_vtx, h2]

theorem boundary_faces_eq_empty : (K.boundary 2).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun t ⟨_, s, hs, _, hs2, w, _, huniq⟩ => ?_
  obtain ⟨x, hx, rfl⟩ := (mem_faces_iff hK).1 hs
  rw [card_image_vtx] at hs2
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1
    (by rw [edge_two_triangles x (faceTable_card_two x hx hs2)]; norm_num)
  rw [Finset.mem_filter] at hy₁ hy₂
  have key : ∀ y, y ∈ triangles ∧ x ⊆ y → y.image vtx = w := fun y hy =>
    huniq _ ⟨image_mem_faces hK (triangles_subset_faceTable hy.1), Finset.image_subset_image hy.2,
      by rw [card_image_vtx]; exact card_faces.1 y hy.1⟩
  exact hne (Finset.image_injective vtx_injective ((key y₁ hy₁).trans (key y₂ hy₂).symm))

theorem link_faces (a : Vtx) :
    (K.link {vtx a}).faces = (fun u => u.image vtx) '' (linkTable a : Set (Finset Vtx)) := by
  ext t
  constructor
  · rintro ⟨ht, hdisj, hun⟩
    obtain ⟨u, hu, rfl⟩ := (mem_faces_iff hK).1 ht
    obtain ⟨u', hu', he⟩ := (mem_faces_iff hK).1 hun
    refine ⟨u, Finset.mem_filter.2 ⟨hu, fun ha => ?_, ?_⟩, rfl⟩
    · exact Finset.disjoint_singleton_left.1 hdisj (Finset.mem_image_of_mem _ ha)
    · rwa [← Finset.image_injective vtx_injective (he.trans (singleton_union_image_vtx a u))]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, ha, hau⟩ := Finset.mem_filter.1 hu
    refine ⟨image_mem_faces hK hu,
      Finset.disjoint_singleton_left.2 fun h => ha (vtx_injective.mem_finset_image.1 h), ?_⟩
    rw [singleton_union_image_vtx]
    exact image_mem_faces hK hau

end Faces

theorem tableGoal : TableGoal :=
  fun _ hK => tableGoal_of_faces hK


abbrev hexagonPre (a : Vtx) : PreAbstractSimplicialComplex E9 :=
  (AbstractSimplicialComplex.ofSimpleGraph
    (SimpleGraph.cycleGraph 6)).toPreAbstractSimplicialComplex.map (fun k => vtx (hexagon a k))

theorem iUnion_hexagon_subset (a : Vtx) :
    (⋃ s ∈ (hexagonPre a).faces, (s : Set E9)) ⊆ Set.range vtx :=
  Set.iUnion₂_subset fun s hs x hx => by
    obtain ⟨s', -, rfl⟩ := hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, rfl⟩

theorem hexagon_faces (a : Vtx) :
    (ofAffineIndependent (hexagonPre a)
      (affineIndependent_of_subset_range (iUnion_hexagon_subset a))).faces =
      (fun u => u.image vtx) '' (linkTable a : Set (Finset Vtx)) := by
  change (fun s : Finset (Fin 6) => s.image (fun k => vtx (hexagon a k))) ''
    (AbstractSimplicialComplex.ofSimpleGraph (SimpleGraph.cycleGraph 6)).faces = _
  rw [ofSimpleGraph_cycleGraph_faces, ← cycleFaces_image a, Finset.coe_image, Set.image_image]
  refine Set.image_congr fun s _ => ?_
  rw [Finset.image_image]
  rfl

theorem manifoldArm : ManifoldArm := by
  intro hP K hK
  refine ⟨⟨?_, fun v hv => ?_⟩, boundary_faces_eq_empty hK⟩
  · rw [hK]
    exact faceTable.finite_toSet.image _
  · obtain ⟨x, -, hxv⟩ := (mem_faces_iff hK).1 hv
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (by rw [← card_image_vtx, hxv, Finset.card_singleton] : x.card = 1)
    rw [Finset.image_singleton] at hxv
    obtain rfl := Finset.singleton_injective hxv
    have heq : K.link {vtx a} =
        ofAffineIndependent (hexagonPre a)
          (affineIndependent_of_subset_range (iUnion_hexagon_subset a)) :=
      SimplicialComplex.ext (by rw [link_faces hK, hexagon_faces])
    show (K.link {vtx a}).IsCombinatorialSphere 1
    rw [heq]
    exact hP 9 _ (vtx_injective.comp (hexagon_injective a)) _

end PLTorusModel
