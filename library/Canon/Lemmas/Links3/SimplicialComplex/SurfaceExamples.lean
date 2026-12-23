/-
Two disjoint triangles, and a triangle with a further edge, as simplicial complexes.
-/
import Canon.Lemmas.SimplicialComplex.SquareCircle
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Two disjoint triangles, and a triangle with a further edge

Complexes with few triangles, realised on the coordinate vectors of `Fin n → ℝ`.  Two disjoint
triangles form a surface with boundary that is not connected.  A triangle with an edge attached to
one of its vertices is connected, and it is not a surface.

* `Published3.Polyhedral.onPi`: the realisation of an abstract complex.
* `Published3.Polyhedral.twoTriangles`, `Published3.Polyhedral.triangleWithEdge`
-/

noncomputable section

namespace Published3.Polyhedral

open Geometry Geometry.SimplicialComplex

/-! ### Realisations on coordinate vectors -/

/-- The realisation of an abstract complex on `Fin n`, whose vertices are the coordinate vectors. -/
def onPi {n : ℕ} (T : PreAbstractSimplicialComplex (Fin n)) : SimplicialComplex ℝ (Fin n → ℝ) :=
  (onFinsupp T).imageOfInjOn (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).injective.injOn

variable {n : ℕ} {T : PreAbstractSimplicialComplex (Fin n)}

/-- The coordinate vectors. -/
def coordinate (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- Different coordinates have different vectors. -/
theorem coordinate_injective : Function.Injective (coordinate (n := n)) := fun i j h => by
  by_contra hij
  have := congrFun h i
  simp [coordinate, Pi.single_eq_of_ne hij] at this

/-- The faces of the realisation. -/
theorem mem_faces_onPi {t : Finset (Fin n → ℝ)} :
    t ∈ (onPi T).faces ↔ ∃ u ∈ T.faces, u.image coordinate = t := by
  have h (u : Finset (Fin n)) : (u.image fun i => Finsupp.single i (1 : ℝ)).image
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).toLinearMap = u.image coordinate := by
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => Finsupp.linearEquivFunOnFinite_single ℝ ℝ (Fin n) i 1
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (h u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, h u⟩

/-- An edge of the complex in exactly one triangle gives an edge of the boundary. -/
theorem image_coordinate_mem_boundary_onPi {u : Finset (Fin n)} (hu : u ∈ T.faces)
    (hc : u.card = 2) (h : ∃! w, w ∈ T.faces ∧ u ⊆ w ∧ w.card = 3) :
    u.image coordinate ∈ ((onPi T).boundary 2).faces := by
  have hcard (w : Finset (Fin n)) : (w.image coordinate).card = w.card :=
    Finset.card_image_of_injective w coordinate_injective
  have hmem := mem_faces_onPi.2 ⟨u, hu, rfl⟩
  obtain ⟨w, ⟨hw, huw, hwc⟩, hun⟩ := h
  refine ⟨hmem, _, hmem, subset_rfl, (hcard u).trans hc, w.image coordinate,
    ⟨mem_faces_onPi.2 ⟨w, hw, rfl⟩, Finset.image_subset_image huw, (hcard w).trans hwc⟩, ?_⟩
  rintro _ ⟨hv, huv, hvc⟩
  obtain ⟨v, hvT, rfl⟩ := mem_faces_onPi.1 hv
  rw [hun v ⟨hvT, (Finset.image_subset_image_iff coordinate_injective).1 huv,
    (hcard v).symm.trans hvc⟩]

/-! ### A triangle with a further edge -/

/-- In a surface with boundary the link of a vertex has more than one point. -/
theorem nontrivial_space_link {E : Type*} [AddCommGroup E]
    [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary 2) {v : E} (hv : v ∈ K.vertices) :
    (K.link {v}).space.Nontrivial := by
  have key {n : ℕ} {L : SimplicialComplex ℝ (Fin (n + 1) →₀ ℝ)} (e : PLEquiv (K.link {v}) L)
      {i j : Fin (n + 1)} (hij : i ≠ j) (hi : Finsupp.single i 1 ∈ L.vertices)
      (hj : Finsupp.single j 1 ∈ L.vertices) : (K.link {v}).space.Nontrivial :=
    ⟨_, (e.invFun ⟨_, L.vertices_subset_space hi⟩).2, _,
      (e.invFun ⟨_, L.vertices_subset_space hj⟩).2, fun h => hij (single_one_injective
        (congrArg Subtype.val (e.toEquiv.symm.injective (Subtype.ext h))))⟩
  rcases hK.2 v hv with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact key e zero_ne_one
      ((single_mem_vertices_onFinsupp _ _).2 ⟨Finset.singleton_nonempty _, by decide⟩)
      ((single_mem_vertices_onFinsupp _ _).2 ⟨Finset.singleton_nonempty _, by decide⟩)
  · exact key e zero_ne_one ((single_mem_vertices_onFinsupp _ _).2 (Finset.singleton_nonempty _))
      ((single_mem_vertices_onFinsupp _ _).2 (Finset.singleton_nonempty _))

/-- A complex in which some vertex lies on a single edge, and on no other face, is not a surface. -/
theorem not_isCombinatorialManifoldWithBoundary_two_of_end {E : Type*} [AddCommGroup E]
    [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E} {v w : E} (hv : v ∈ K.vertices)
    (h : ∀ s ∈ K.faces, v ∈ s → s ⊆ {v, w}) : ¬ K.IsCombinatorialManifoldWithBoundary 2 := by
  intro hK
  have key : ∀ z ∈ (K.link {v}).space, z = w := by
    intro z hz
    obtain ⟨s, ⟨-, hd, hu⟩, hzs⟩ := mem_space_iff.1 hz
    have hs : (s : Set E) ⊆ {w} := fun y hy => by
      rcases Finset.mem_insert.1 (h _ hu (by simp) (Finset.mem_union_right _ hy)) with rfl | hyw
      exacts [(Finset.disjoint_singleton_left.1 hd hy).elim, Finset.mem_singleton.1 hyw]
    simpa using convexHull_mono hs hzs
  obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_space_link hK hv
  exact hxy ((key x hx).trans (key y hy).symm)

/-- The complex of a triangle with the vertices `0`, `1`, `2` and a further edge from `2` to `3`. -/
def triangleWithEdge : PreAbstractSimplicialComplex (Fin 4) where
  faces := {u | u.Nonempty ∧ (u ⊆ {0, 1, 2} ∨ u ⊆ {2, 3})}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- It is not a surface. -/
theorem not_isCombinatorialManifoldWithBoundary_triangleWithEdge :
    ¬ (onPi triangleWithEdge).IsCombinatorialManifoldWithBoundary 2 := by
  refine not_isCombinatorialManifoldWithBoundary_two_of_end (v := coordinate 3) (w := coordinate 2)
    (mem_faces_onPi.2 ⟨{3}, ⟨Finset.singleton_nonempty _, Or.inr (by decide)⟩,
      Finset.image_singleton _ _⟩) fun s hs h3 => ?_
  obtain ⟨u, hu, rfl⟩ := mem_faces_onPi.1 hs
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 h3
  obtain rfl := coordinate_injective h
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  rcases hu.2 with hu | hu
  · exact absurd (hu hi) (by decide)
  · rcases Finset.mem_insert.1 (hu hj) with rfl | hj
    · simp
    · simp [Finset.mem_singleton.1 hj]

/-- It is connected. -/
theorem isConnected_space_triangleWithEdge : IsConnected (onPi triangleWithEdge).space := by
  have h : (onPi triangleWithEdge).space =
      convexHull ℝ (({0, 1, 2} : Finset (Fin 4)).image coordinate : Set (Fin 4 → ℝ)) ∪
        convexHull ℝ (({2, 3} : Finset (Fin 4)).image coordinate : Set (Fin 4 → ℝ)) := by
    refine subset_antisymm (fun x hx => ?_) (Set.union_subset ?_ ?_)
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      obtain ⟨u, hu, rfl⟩ := mem_faces_onPi.1 hs
      exact hu.2.imp
        (fun h => convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image h)) hxs)
        fun h => convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image h)) hxs
    · exact (onPi triangleWithEdge).convexHull_subset_space
        (mem_faces_onPi.2 ⟨_, ⟨⟨0, by decide⟩, Or.inl subset_rfl⟩, rfl⟩)
    · exact (onPi triangleWithEdge).convexHull_subset_space
        (mem_faces_onPi.2 ⟨_, ⟨⟨2, by decide⟩, Or.inr subset_rfl⟩, rfl⟩)
  have h2 (u : Finset (Fin 4)) (hu : 2 ∈ u) :
      coordinate 2 ∈ convexHull ℝ (u.image coordinate : Set (Fin 4 → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))
  rw [h]
  exact IsConnected.union ⟨_, h2 _ (by decide), h2 _ (by decide)⟩
    ((convex_convexHull ℝ _).isConnected ⟨_, h2 _ (by decide)⟩)
    ((convex_convexHull ℝ _).isConnected ⟨_, h2 _ (by decide)⟩)

/-- Its triangle has a boundary. -/
theorem nonempty_boundary_triangleWithEdge :
    ((onPi triangleWithEdge).boundary 2).space.Nonempty := by
  have h := image_coordinate_mem_boundary_onPi (T := triangleWithEdge) (u := {0, 1})
    ⟨⟨0, by decide⟩, Or.inl (by decide)⟩ (by decide)
    ⟨{0, 1, 2}, ⟨⟨⟨0, by decide⟩, Or.inl subset_rfl⟩, by decide, by decide⟩, fun w hw =>
      (by decide : ∀ w : Finset (Fin 4), (w ⊆ {0, 1, 2} ∨ w ⊆ {2, 3}) → {0, 1} ⊆ w ∧ w.card = 3 →
        w = {0, 1, 2}) w hw.1.2 hw.2⟩
  exact ⟨_, convexHull_subset_space h (subset_convexHull ℝ _
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_insert_self 0 _))))⟩

/-! ### Two disjoint triangles -/

/-- The complex of two disjoint triangles, with the vertices `0`, `1`, `2` and `3`, `4`, `5`. -/
def twoTriangles : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | u.Nonempty ∧ (u ⊆ {0, 1, 2} ∨ u ⊆ {3, 4, 5})}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- The two other vertices of the triangle of a vertex. -/
def otherTwo : Fin 6 → Fin 2 → Fin 6 :=
  ![![1, 2], ![0, 2], ![0, 1], ![4, 5], ![3, 5], ![3, 4]]

/-- Decided by enumeration: the link of a vertex is the opposite edge of its triangle. -/
theorem link_twoTriangles_aux : ∀ (k : Fin 6) (u : Finset (Fin 6)),
    (∃ w : Finset (Fin 2), w.Nonempty ∧ w.image (otherTwo k) = u) ↔
      (u.Nonempty ∧ (u ⊆ {0, 1, 2} ∨ u ⊆ {3, 4, 5})) ∧ Disjoint {k} u ∧
        ({k} ∪ u).Nonempty ∧ ({k} ∪ u ⊆ {0, 1, 2} ∨ {k} ∪ u ⊆ {3, 4, 5}) := by
  decide

/-- It is a surface with boundary. -/
theorem isCombinatorialManifoldWithBoundary_twoTriangles :
    (onPi twoTriangles).IsCombinatorialManifoldWithBoundary 2 := by
  refine IsCombinatorialManifoldWithBoundary.imageOfInjOn
    ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩ _
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 6)).injective
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [link_single_onFinsupp twoTriangles
    ((⊤ : PreAbstractSimplicialComplex (Fin 2)).map (otherTwo k)) k (link_twoTriangles_aux k)]
  exact Or.inr (nonempty_plEquiv_onFinsupp_map ⊤
    ((by decide : ∀ k, Function.Injective (otherTwo k)) k))

/-- The sum of the first three coordinates. -/
def firstThree : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ {0, 1, 2}, LinearMap.proj i

/-- The values of the sum at the coordinate vectors. -/
theorem firstThree_coordinate (i : Fin 6) :
    firstThree (coordinate i) = if i ∈ ({0, 1, 2} : Finset (Fin 6)) then 1 else 0 := by
  simp only [firstThree, LinearMap.sum_apply, LinearMap.proj_apply, coordinate, Pi.single_apply,
    Finset.sum_ite_eq']

/-- It is not connected. -/
theorem not_isPreconnected_space_twoTriangles : ¬ IsPreconnected (onPi twoTriangles).space := by
  intro h
  have hvertex (i : Fin 6) : coordinate i ∈ (onPi twoTriangles).space :=
    vertices_subset_space (mem_faces_onPi.2 ⟨{i}, ⟨Finset.singleton_nonempty i,
      (by decide : ∀ i : Fin 6, ({i} : Finset (Fin 6)) ⊆ {0, 1, 2} ∨
        ({i} : Finset (Fin 6)) ⊆ {3, 4, 5}) i⟩,
      Finset.image_singleton _ _⟩)
  have hcont : Continuous firstThree := firstThree.continuous_of_finiteDimensional
  obtain ⟨x, hx, hx'⟩ := (h.image _ hcont.continuousOn).ordConnected.out
    ⟨_, hvertex 3, rfl⟩ ⟨_, hvertex 0, rfl⟩
    (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by
      rw [firstThree_coordinate, firstThree_coordinate, if_neg (by decide), if_pos (by decide)]
      norm_num)
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨u, ⟨-, hu⟩, rfl⟩ := mem_faces_onPi.1 hs
  have key (a : ℝ) (ha : ∀ i ∈ u, firstThree (coordinate i) = a) : firstThree x = a :=
    convexHull_min (t := firstThree ⁻¹' {a}) (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ha i hi) ((convex_singleton a).linear_preimage firstThree) hxs
  rcases hu with hu | hu
  · have := key 1 fun i hi => by rw [firstThree_coordinate, if_pos (hu hi)]
    norm_num [hx'] at this
  · have := key 0 fun i hi => by
      rw [firstThree_coordinate, if_neg ((by decide : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
        i ∉ ({0, 1, 2} : Finset (Fin 6))) i (hu hi))]
    norm_num [hx'] at this

/-- Its triangles have a boundary. -/
theorem nonempty_boundary_twoTriangles : ((onPi twoTriangles).boundary 2).space.Nonempty := by
  have h := image_coordinate_mem_boundary_onPi (T := twoTriangles) (u := {0, 1})
    ⟨⟨0, by decide⟩, Or.inl (by decide)⟩ (by decide)
    ⟨{0, 1, 2}, ⟨⟨⟨0, by decide⟩, Or.inl subset_rfl⟩, by decide, by decide⟩, fun w hw =>
      (by decide : ∀ w : Finset (Fin 6), (w ⊆ {0, 1, 2} ∨ w ⊆ {3, 4, 5}) →
        {0, 1} ⊆ w ∧ w.card = 3 → w = {0, 1, 2}) w hw.1.2 hw.2⟩
  exact ⟨_, convexHull_subset_space h (subset_convexHull ℝ _
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_insert_self 0 _))))⟩

end Published3.Polyhedral

end
