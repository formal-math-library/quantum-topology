import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.CycleRank
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelConnected
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SubdivisionTube
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.JoinProduct

/-!
# The dual thickened graphs of a triangulated three-manifold

In a closed triangulated three-manifold the vertices and edges, and the triangles and tetrahedra,
of the complex are the nodes of two dual thickened graphs. Their middle level is connected and
each has as many more edges than nodes as there are tetrahedra.

## Main definitions and results

* `Canon.lowerThickening`, `Canon.upperThickening`
* `Canon.upperThickening_height`
* `Canon.lowerThickening_edgeCount`, `Canon.upperThickening_edgeCount`
* `Canon.isPathConnected_middleLevel`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A thickened graph any two of whose nodes are joined by edges has a path connected level. -/
theorem GraphThickening.isPathConnected_height_preimage {X : Type*} [TopologicalSpace X]
    (T : GraphThickening X) (hT : T.graph.Connected) :
    IsPathConnected (T.height ⁻¹' {1 / 2}) := by
  have hsub : ∀ v, T.star v ∩ T.height ⁻¹' {1 / 2} ⊆ T.height ⁻¹' {1 / 2} :=
    fun _ ↦ inter_subset_right
  have hjoin : ∀ {v w}, T.graph.Reachable v w → ∀ x ∈ T.star v ∩ T.height ⁻¹' {1 / 2},
      ∀ y ∈ T.star w ∩ T.height ⁻¹' {1 / 2}, JoinedIn (T.height ⁻¹' {1 / 2}) x y := by
    intro v w hvw
    obtain ⟨p⟩ := hvw
    induction p with
    | nil => exact fun x hx y hy ↦ ((T.isPathConnected_level _).joinedIn x hx y hy).mono (hsub _)
    | cons hadj _ ih =>
      intro x hx y hy
      obtain ⟨i, hi⟩ := hadj
      have hm := T.target_subset_star i (T.midPoint_mem i)
      have hmv : ∀ a ∈ ({T.src i, T.tgt i} : Set (Fin T.nodeCount)),
          T.midPoint i ∈ T.star a ∩ T.height ⁻¹' {1 / 2} := by
        rintro a (rfl | rfl)
        exacts [⟨hm.1, T.height_midPoint i⟩, ⟨hm.2, T.height_midPoint i⟩]
      rw [hi] at hmv
      exact (((T.isPathConnected_level _).joinedIn x hx _ (hmv _ (mem_insert _ _))).mono
        (hsub _)).trans (ih _ (hmv _ (mem_insert_of_mem _ rfl)) y hy)
  obtain ⟨v⟩ := hT.nonempty
  obtain ⟨x₀, hx₀⟩ := (T.isPathConnected_level v).nonempty
  refine ⟨x₀, hx₀.2, fun {x} hx ↦ ?_⟩
  obtain ⟨w, hw⟩ := T.exists_mem_star (x := x) (by rw [hx]; norm_num)
  exact hjoin (hT v w) x₀ hx₀ x ⟨hw, hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hM : IsClosedTopologicalManifold 3 K.space)

/-- The thickened one-skeleton. -/
def lowerThickening : GraphThickening K.space :=
  sideThickening hK 1 (exists_topFace_superset_of_closed hK hM)
    (fun _ hs ↦ isPathConnected_faceStar_level hK hM.isTopologicalManifoldWithBoundary
      (Or.inl rfl) hs)
    fun _ hq ↦ exists_sideTube hK hM (Or.inl rfl) hq

/-- The thickened dual one-skeleton. -/
def upperThickening : GraphThickening K.space :=
  sideThickening hK 3 (exists_topFace_superset_of_closed hK hM)
    (fun _ hs ↦ isPathConnected_faceStar_level hK hM.isTopologicalManifoldWithBoundary
      (Or.inr rfl) hs)
    fun _ hq ↦ exists_sideTube hK hM (Or.inr rfl) hq

/-- The two heights add up to one. -/
theorem upperThickening_height (x : K.space) :
    (upperThickening hK hM).height x = 1 - (lowerThickening hK hM).height x :=
  sideHeight_three hK (exists_topFace_superset_of_closed hK hM) x

omit [FiniteDimensional ℝ E] hM in
/-- Each face of `k + 1` vertices ends `k + 1` edges of its side. -/
theorem card_sideEdges {k : ℕ} (hk : 1 ≤ k) :
    (sideEdges hK k).card = (k + 1) * (topFaces hK k).card := by
  classical
  have : sideEdges hK k = (topFaces hK k).biUnion fun t ↦
      (t.powersetCard k).image fun s ↦ (s, t) := by
    ext ⟨s, t⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, mem_topFaces,
      Prod.mk.injEq, mem_sideEdges, mem_sideFaces]
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := card_of_mem_sideEdges hK (q := (s, t))
        ((mem_sideEdges hK).2 (by simpa [mem_sideFaces] using h))
      exact ⟨t, ⟨h.2.1.1, h₂⟩, s, ⟨h.2.2.subset, h₁⟩, rfl, rfl⟩
    · rintro ⟨t, ⟨ht, htc⟩, s, ⟨hst, hsc⟩, rfl, rfl⟩
      exact ⟨⟨K.down_closed ht hst (Finset.card_pos.1 (by omega)), Or.inl hsc⟩,
        ⟨ht, Or.inr htc⟩, Finset.ssubset_iff_subset_ne.2 ⟨hst, fun h ↦ by rw [h] at hsc; omega⟩⟩
  rw [this, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.card_image_of_injective _ fun a b h ↦ congrArg Prod.fst h,
        Finset.card_powersetCard, ((mem_topFaces hK).1 ht).2, Nat.choose_succ_self_right]]
    simp [mul_comm]
  · intro a _ b _ hab
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
    exact hab (congrArg Prod.snd h).symm

omit [FiniteDimensional ℝ E] [DecidableEq E] hM in
theorem card_sideFaces {k : ℕ} (hk : 1 ≤ k) :
    (sideFaces hK k).card = (topFaces hK (k - 1)).card + (topFaces hK k).card := by
  classical
  have : sideFaces hK k = topFaces hK (k - 1) ∪ topFaces hK k := by
    ext s
    simp only [mem_sideFaces, Finset.mem_union, mem_topFaces]
    rw [show k - 1 + 1 = k by omega]
    tauto
  rw [this, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun s h₁ h₂ ↦ ?_)]
  have h₁ := ((mem_topFaces hK).1 h₁).2
  have h₂ := ((mem_topFaces hK).1 h₂).2
  omega

/-- The one-skeleton has as many more edges than nodes as there are tetrahedra. -/
theorem lowerThickening_edgeCount :
    (lowerThickening hK hM).edgeCount =
      (lowerThickening hK hM).nodeCount + (topFaces hK 3).card := by
  change (sideEdges hK 1).card = (sideFaces hK 1).card + _
  rw [card_sideEdges hK le_rfl, card_sideFaces hK le_rfl, Nat.sub_self]
  have := card_edges_eq_card_vertices_add_card_tetrahedra hK hM
  omega

/-- The dual one-skeleton has as many more edges than nodes as there are tetrahedra. -/
theorem upperThickening_edgeCount :
    (upperThickening hK hM).edgeCount =
      (upperThickening hK hM).nodeCount + (topFaces hK 3).card := by
  change (sideEdges hK 3).card = (sideFaces hK 3).card + _
  rw [card_sideEdges hK (by norm_num), card_sideFaces hK (by norm_num), show 3 - 1 = 2 from rfl]
  have := card_triangles_eq_two_mul_card_tetrahedra hK hM
  omega

/-- In a connected manifold the graph of the triangles and tetrahedra is connected. -/
theorem upperThickening_graph_connected [ConnectedSpace K.space] :
    (upperThickening hK hM).graph.Connected := by
  have hMb := hM.isTopologicalManifoldWithBoundary
  set T := upperThickening hK hM
  have hpure := exists_topFace_superset_of_closed hK hM
  let node : sideFaces hK 3 → Fin T.nodeCount := (sideFaces hK 3).equivFin
  have hedge : ∀ s t : sideFaces hK 3, s.1 ⊆ t.1 → T.graph.Reachable (node s) (node t) := by
    intro s t hst
    rcases eq_or_ne s.1 t.1 with h | h
    · rw [Subtype.ext h]
    refine SimpleGraph.Adj.reachable ⟨(sideEdges hK 3).equivFin ⟨(s.1, t.1),
      (mem_sideEdges hK).2 ⟨s.2, t.2, hst.ssubset_of_ne h⟩⟩, ?_⟩
    simp [T, node, upperThickening, sideThickening]
  have hside : ∀ {t}, t ∈ K.faces → 3 ≤ t.card → t ∈ sideFaces hK 3 := fun {t} ht h ↦ by
    obtain ⟨q, hq, htq⟩ := hpure t ht
    have := (Finset.card_le_card htq).trans_eq ((mem_topFaces hK).1 hq).2
    exact (mem_sideFaces hK).2 ⟨ht, by omega⟩
  have htop : ∀ t ∈ topFaces hK 3, t ∈ sideFaces hK 3 := fun t ht ↦
    hside ((mem_topFaces hK).1 ht).1 (by have := ((mem_topFaces hK).1 ht).2; omega)
  obtain ⟨a, ha⟩ := topFaces_three_nonempty hK hMb
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨node ⟨a, htop a ha⟩, fun w ↦ ?_⟩
  obtain ⟨⟨r, hr⟩, rfl⟩ : ∃ s, node s = w := (sideFaces hK 3).equivFin.surjective w
  obtain ⟨b, hb, hrb⟩ := hpure r ((mem_sideFaces hK).1 hr).1
  refine SimpleGraph.Reachable.trans (v := node ⟨b, htop b hb⟩) ?_
    (hedge ⟨r, hr⟩ ⟨b, htop b hb⟩ hrb).symm
  suffices ∀ c, Relation.ReflTransGen (AdjAround K 3 ∅) a c → ∀ hc : c ∈ sideFaces hK 3,
      T.graph.Reachable (node ⟨a, htop a ha⟩) (node ⟨c, hc⟩) from
    this b (reflTransGen_adjAround_empty hK hMb ha hb) _
  intro c h
  induction h with
  | refl => exact fun _ ↦ .refl _
  | @tail p q _ hpq ih =>
    intro hq
    obtain ⟨⟨hp, -, hpc⟩, ⟨-, -, -⟩, hc⟩ := hpq
    have hi : p ∩ q ∈ sideFaces hK 3 := hside
      (K.down_closed hp Finset.inter_subset_left (Finset.card_pos.1 (by omega))) hc.ge
    exact (ih (hside hp (by omega))).trans
      ((hedge ⟨_, hi⟩ ⟨p, _⟩ Finset.inter_subset_left).symm.trans
        (hedge ⟨_, hi⟩ ⟨q, hq⟩ Finset.inter_subset_right))

/-- The middle level of a connected manifold is path connected. -/
theorem isPathConnected_middleLevel [ConnectedSpace K.space] :
    IsPathConnected ((lowerThickening hK hM).height ⁻¹' {1 / 2}) := by
  have : (lowerThickening hK hM).height ⁻¹' {1 / 2} =
      (upperThickening hK hM).height ⁻¹' {1 / 2} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, upperThickening_height hK hM x]
    constructor <;> intro h <;> linarith
  rw [this]
  exact (upperThickening hK hM).isPathConnected_height_preimage
    (upperThickening_graph_connected hK hM)

/-- There is a point of height one on either graph in every closed face. -/
theorem exists_height_eq_one {t : Finset E} (ht : t ∈ topFaces hK 3) :
    (∃ y : K.space, (y : E) ∈ convexHull ℝ (t : Set E) ∧
      (lowerThickening hK hM).height y = 1) ∧
    ∃ y : K.space, (y : E) ∈ convexHull ℝ (t : Set E) ∧
      (upperThickening hK hM).height y = 1 := by
  have hpure := exists_topFace_superset_of_closed hK hM
  obtain ⟨htK, htc⟩ := (mem_topFaces hK).1 ht
  have key : ∀ r, r ⊆ t → r ∈ K.faces → ∃ y : K.space, (y : E) ∈ convexHull ℝ (t : Set E) ∧
      ∀ s ∈ K.faces, faceWeight hK s y = if s = r then 1 else 0 := by
    intro r hrt hr
    obtain ⟨hy, hw⟩ := faceWeight_combination hK hpure (l := fun s ↦ if s = r then (1 : ℝ) else 0)
      (fun s _ ↦ by positivity) (by simp [hr]) fun s _ t _ hs ht ↦ by
        have h₁ : s = r := by by_contra h; simp [h] at hs
        have h₂ : t = r := by by_contra h; simp [h] at ht
        exact Or.inl (h₁ ▸ h₂ ▸ subset_rfl)
    refine ⟨⟨_, hy⟩, ?_, hw⟩
    have hc : ∑ s ∈ hK.toFinset, (if s = r then (1 : ℝ) else 0) • faceCentre s = faceCentre r := by
      simp [hr]
    change ∑ s ∈ hK.toFinset, (if s = r then (1 : ℝ) else 0) • faceCentre s ∈ _
    rw [hc, faceCentre, Finset.smul_sum]
    refine convexHull_mono (Finset.coe_subset.2 hrt) (Finset.mem_convexHull'.2
      ⟨fun _ ↦ (r.card : ℝ)⁻¹, fun _ _ ↦ by positivity, ?_, rfl⟩)
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (K.nonempty_of_mem_faces hr).card_pos.ne'
  have hone : ∀ (k : ℕ) (r : Finset E) (y : K.space), r ∉ sideFaces hK k →
      (∀ s ∈ K.faces, faceWeight hK s y = if s = r then 1 else 0) → sideHeight hK k y = 1 := by
    intro k r y hr hy
    rw [sideHeight_apply, Finset.sum_eq_zero fun s hs ↦ by
      rw [hy s ((mem_sideFaces hK).1 hs).1, if_neg (ne_of_mem_of_not_mem hs hr)]]
    norm_num
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces htK
  obtain ⟨y₁, hy₁, hw₁⟩ := key t subset_rfl htK
  obtain ⟨y₂, hy₂, hw₂⟩ := key {v} (Finset.singleton_subset_iff.2 hv)
    (K.down_closed htK (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
  refine ⟨⟨y₁, hy₁, hone 1 t y₁ (fun h ↦ ?_) hw₁⟩, y₂, hy₂, hone 3 {v} y₂ (fun h ↦ ?_) hw₂⟩
  · have := ((mem_sideFaces hK).1 h).2
    omega
  · have := ((mem_sideFaces hK).1 h).2
    simp at this

end Canon
