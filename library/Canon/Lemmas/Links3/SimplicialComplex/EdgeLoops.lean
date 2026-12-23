/-
The edge-path group of a finite simplicial complex is its fundamental group.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Links3.SimplicialComplex.EdgePathGroup
import Canon.Published3.SimplicialComplex.EdgeLoops
import Mathlib.Analysis.Convex.Topology

/-!
# The edge-path group and the fundamental group

A finite simplicial complex is covered by the open stars of its vertices.  The transport of a path
is the element of the presented group given by the vertices through the stars of which it runs; it
is a left inverse of the map to the fundamental group when the chosen paths run in the tree.

## Main results

* `Published3.SimplicialComplex.edgeTransport`: the transport.
* `Published3.SimplicialComplex.bijective_toFundamentalGroup`: the edge-path group of a finite
  complex is its fundamental group.
-/

open FundamentalGroup Geometry Set Topology Filter unitInterval Published2.SimplicialPath
open scoped Convex

noncomputable section

namespace Published3.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {T : SimpleGraph E}

section Stars

/-- The open star of a vertex: the points that lie in no simplex without it. -/
def openStar (K : SimplicialComplex ℝ E) (v : E) : Set K.space :=
  {x | ∀ s ∈ K.faces, x.1 ∈ convexHull ℝ (s : Set E) → v ∈ s}

/-- Every point lies in the open star of a vertex. -/
theorem exists_mem_openStar (x : K.space) : ∃ v, x ∈ openStar K v := by
  classical
  obtain ⟨s₀, hs₀, hx₀⟩ := K.mem_space_iff.1 x.2
  obtain ⟨s, ⟨hs, hx⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Finset E))
    {s | s ∈ K.faces ∧ x.1 ∈ convexHull ℝ (s : Set E)} ⟨s₀, hs₀, hx₀⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨v, fun t ht hxt => by_contra fun hvt => hmin (s ∩ t) ?_
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => hvt
      (Finset.mem_inter.1 (h.symm ▸ hv)).2⟩)⟩
  have hst : x.1 ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨hx, hxt⟩
  exact ⟨K.down_closed hs Finset.inter_subset_left
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hst⟩)), hst⟩

variable (K) in
/-- A vertex in the open star of which the point lies. -/
def starVertex (x : K.space) : E := (exists_mem_openStar x).choose

theorem mem_openStar_starVertex (x : K.space) : x ∈ openStar K (starVertex K x) :=
  (exists_mem_openStar x).choose_spec

/-- A vertex lies in no open star but its own. -/
theorem starVertex_inclusion (v : K.vertices) :
    starVertex K (inclusion K.vertices_subset_space v) = v :=
  Finset.mem_singleton.1 (mem_openStar_starVertex (inclusion K.vertices_subset_space v) {v.1} v.2
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self v.1))))

/-- The star vertex of a point is a vertex. -/
theorem starVertex_mem_vertices (x : K.space) : starVertex K x ∈ K.vertices := by
  obtain ⟨s, hs, hx⟩ := K.mem_space_iff.1 x.2
  exact K.down_closed hs (Finset.singleton_subset_iff.2 (mem_openStar_starVertex x s hs hx))
    (Finset.singleton_nonempty _)

/-- A point can be joined straight to its star vertex. -/
theorem segment_starVertex_subset (x : K.space) : [starVertex K x -[ℝ] x.1] ⊆ K.space := by
  obtain ⟨s, hs, hx⟩ := K.mem_space_iff.1 x.2
  exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
    (mem_openStar_starVertex x s hs hx)) hx).trans (K.convexHull_subset_space hs)

/-- A point in the open star of `v` has a simplex with `v` and its star vertex. -/
theorem exists_mem_starVertex {v : E} {x : K.space} (hx : x ∈ openStar K v) :
    ∃ s ∈ K.faces, starVertex K x ∈ s ∧ v ∈ s :=
  let ⟨s, hs, h⟩ := K.mem_space_iff.1 x.2
  ⟨s, hs, mem_openStar_starVertex x s hs h, hx s hs h⟩

/-- A point in the open star of `v` has a simplex with its star vertex and `v`. -/
theorem exists_mem_starVertex' {v : E} {x : K.space} (hx : x ∈ openStar K v) :
    ∃ s ∈ K.faces, v ∈ s ∧ starVertex K x ∈ s :=
  (exists_mem_starVertex hx).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩

/-- The closed star of a vertex. -/
def closedStar (K : SimplicialComplex ℝ E) (v : E) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E)

theorem starConvex_closedStar (v : E) : StarConvex ℝ v (closedStar K v) :=
  starConvex_iUnion fun _ => starConvex_iUnion fun hs =>
    (convex_convexHull ℝ _).starConvex (subset_convexHull ℝ _ hs.2)

theorem closedStar_subset (v : E) : closedStar K v ⊆ K.space :=
  iUnion₂_subset fun _ hs => K.convexHull_subset_space hs.1

theorem convexHull_subset_closedStar {v : E} {s : Finset E} (hs : s ∈ K.faces) (hv : v ∈ s) :
    convexHull ℝ (s : Set E) ⊆ closedStar K v :=
  subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) ⟨hs, hv⟩

end Stars

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {x₀ : K.space}
  {c : ∀ v : K.vertices, Path x₀ (inclusion K.vertices_subset_space v)}

section Loops

/-- The transport that closes up the paths to loops at the base point by chosen paths. -/
def loopTransport {X : Type*} [TopologicalSpace X] {x₀ : X} (b : ∀ x, Path x₀ x) :
    PathTransport X (Concat X x₀) where
  toFun {x y} γ := .mk ((b x).trans (γ.trans (b y).symm))
  map_trans {x y z} γ γ' := by
    rw [Concat.mk_mul_mk]
    refine congrArg MulOpposite.op ?_
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc _ (.mk (b y)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  map_homotopic h := congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2
    ((Path.Homotopic.refl _).hcomp (h.hcomp (.refl _))))

variable (c) in
/-- The path to a point through its star vertex. -/
def pointPath (x : K.space) : Path x₀ x :=
  (c ⟨_, starVertex_mem_vertices x⟩).trans (linePath (segment_starVertex_subset x))

theorem loopTransport_pointPath {v : E} {x y : K.space} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ openStar K v) (hx : x ∈ openStar K v) (hy : y ∈ openStar K v) :
    (loopTransport (pointPath c)).toFun γ =
      edgeLoop c ⟨starVertex K x, v, exists_mem_starVertex hx⟩ *
        edgeLoop c ⟨v, starVertex K y, exists_mem_starVertex' hy⟩ := by
  have hv {x : K.space} (hx : x ∈ openStar K v) :
      ∃ s ∈ K.faces, x.1 ∈ convexHull ℝ (s : Set E) ∧ v ∈ s ∧ starVertex K x ∈ s := by
    obtain ⟨s, hs, h⟩ := K.mem_space_iff.1 x.2
    exact ⟨s, hs, h, hx s hs h, mem_openStar_starVertex x s hs h⟩
  have hline {x : K.space} (hx : x ∈ openStar K v) (t) :
      (linePath (x := inclusion K.vertices_subset_space ⟨_, starVertex_mem_vertices x⟩)
        (segment_starVertex_subset x) t).1 ∈ closedStar K v := by
    obtain ⟨s, hs, h, hvs, hσ⟩ := hv hx
    exact convexHull_subset_closedStar hs hvs ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hσ) h (Path.range_segment _ x.1 ▸ mem_range_self t))
  obtain ⟨s, hs, -, hvs, hσs⟩ := hv hx
  obtain ⟨s', hs', -, hvs', hσs'⟩ := hv hy
  have hxv : ∃ s ∈ K.faces, starVertex K x ∈ s ∧ v ∈ s := ⟨s, hs, hσs, hvs⟩
  have hvy : ∃ s ∈ K.faces, v ∈ s ∧ starVertex K y ∈ s := ⟨s', hs', hvs', hσs'⟩
  have hvK : v ∈ K.vertices := mem_vertices_of_mem hs hvs
  have hedge {s : Finset E} (hs : s ∈ K.faces) (hvs : v ∈ s) {u w : K.vertices} (hu : u.1 ∈ s)
      (hw : w.1 ∈ s) (h) (t) : (linePath (x := inclusion K.vertices_subset_space u)
        (y := inclusion K.vertices_subset_space w) h t).1 ∈ closedStar K v :=
    convexHull_subset_closedStar hs hvs ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hw)
      (Path.range_segment u.1 w.1 ▸ mem_range_self t))
  have key := Path.Homotopic.Quotient.eq.2 ((starConvex_closedStar v).homotopic_of_mem
    (closedStar_subset v)
    (p := (linePath (x := inclusion K.vertices_subset_space ⟨_, starVertex_mem_vertices x⟩)
      (segment_starVertex_subset x)).trans (γ.trans (linePath (x := inclusion
        K.vertices_subset_space ⟨_, starVertex_mem_vertices y⟩)
          (segment_starVertex_subset y)).symm))
    (q := (linePath (y := inclusion K.vertices_subset_space ⟨v, hvK⟩)
      (segment_subset_of_mem hxv)).trans (linePath (segment_subset_of_mem hvy)))
    (fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hline hx _
      · rw [Path.trans_apply]
        split_ifs
        · obtain ⟨s, hs, h, hvs, -⟩ := hv (hγ _)
          exact convexHull_subset_closedStar hs hvs h
        · exact hline hy _)
    fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hedge hs hvs (u := ⟨_, starVertex_mem_vertices x⟩) (w := ⟨v, hvK⟩)
          hσs hvs _ _
      · exact hedge hs' hvs' (u := ⟨v, hvK⟩) (w := ⟨_, starVertex_mem_vertices y⟩)
          hvs' hσs' _ _)
  change Concat.mk _ = Concat.mk ((c ⟨_, starVertex_mem_vertices x⟩).trans
      ((linePath (segment_subset_of_mem hxv)).trans (c ⟨v, hvK⟩).symm)) *
    .mk ((c ⟨v, hvK⟩).trans ((linePath (segment_subset_of_mem hvy)).trans
      (c ⟨_, starVertex_mem_vertices y⟩).symm))
  rw [Concat.mk_mul_mk]
  refine congrArg MulOpposite.op ?_
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at key
  have hr := congrArg (fun q => Path.Homotopic.Quotient.trans
    (.mk (c ⟨_, starVertex_mem_vertices x⟩)) (q.trans
      (Path.Homotopic.Quotient.symm (.mk (c ⟨_, starVertex_mem_vertices y⟩))))) key
  simp only [Path.Homotopic.Quotient.trans_assoc] at hr
  simp only [pointPath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]
  rw [hr, ← Path.Homotopic.Quotient.trans_assoc _ (.mk (c ⟨v, _⟩)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Loops

variable (hT : ∀ v w : K.vertices, T.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s)
  (hT' : (T.induce K.vertices).IsTree) (v₀ : K.vertices)

/-- The homomorphism at the ends of an edge. -/
theorem toFundamentalGroup_edgeValue (e : OrientedEdge K.toPreAbstractSimplicialComplex) :
    toFundamentalGroup hT hT' v₀ (edgeValue _ T e.source e.target) =
      edgeLoop (treePath hT hT' v₀) e := by
  rw [← of_eq_edgeValue]
  exact PresentedGroup.toGroup.of _

variable [T2Space E]

theorem isOpen_openStar (hK : K.faces.Finite) (v : E) : IsOpen (openStar K v) := by
  have h : (openStar K v)ᶜ = ⋃ s ∈ {s ∈ K.faces | v ∉ s}, {x : K.space | x.1 ∈ convexHull ℝ s} := by
    ext x
    simp only [openStar, mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop, not_forall]
    exact exists_congr fun s => ⟨fun ⟨hs, hx, hv⟩ => ⟨⟨hs, hv⟩, hx⟩, fun ⟨⟨hs, hv⟩, hx⟩ =>
      ⟨hs, hx, hv⟩⟩
  rw [← isClosed_compl_iff, h]
  exact (hK.subset (sep_subset _ _)).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val

variable (K T) in
/-- The element of the presented group for the star vertices of two points. -/
def edgeCocycle (x y : K.space) : PresentedGroup (relators K.toPreAbstractSimplicialComplex T) :=
  edgeValue _ T (starVertex K x) (starVertex K y)

theorem isLocalCocycle (hK : K.faces.Finite) : IsLocalCocycle (edgeCocycle K T) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact edgeValue_self _
  · filter_upwards [(isOpen_openStar hK _).mem_nhds (mem_openStar_starVertex x)] with y hy
    filter_upwards [(isOpen_openStar hK _).mem_nhds hy,
      (isOpen_openStar hK _).mem_nhds (mem_openStar_starVertex y)] with z hzx hzy
    obtain ⟨s, hs, hz⟩ := K.mem_space_iff.1 z.2
    exact (edgeValue_mul hs (hzx s hs hz) (hzy s hs hz) (mem_openStar_starVertex z s hs hz)).symm

variable (T) in
/-- The transport of paths into the presented group. -/
def edgeTransport (hK : K.faces.Finite) :
    PathTransport K.space (PresentedGroup (relators K.toPreAbstractSimplicialComplex T)) where
  toFun {x y} γ :=
    ((isLocalCocycle hK).isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value
  map_trans {x y z} γ γ' := by
    rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]
    generalize hp : (isLocalCocycle hK).isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = y := hq
    exact (isLocalCocycle hK).monodromy_mul_left _ g
  map_homotopic h := by rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The transport of a path inside the open star of `v`. -/
theorem edgeTransport_of_mem_openStar (hK : K.faces.Finite) {v : E} {x y : K.space} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ openStar K v) : (edgeTransport T hK).toFun γ =
      edgeValue _ T (starVertex K x) v * edgeValue _ T v (starVertex K y) := by
  have h := (isLocalCocycle (T := T) hK).monodromy_mk γ (fun t =>
    edgeValue _ T (starVertex K x) v * edgeValue _ T v (starVertex K (γ t))) fun t => by
      filter_upwards [γ.continuous.continuousAt ((isOpen_openStar hK _).mem_nhds
        (mem_openStar_starVertex (γ t)))] with u hu
      obtain ⟨s, hs, hs'⟩ := K.mem_space_iff.1 (γ u).2
      rw [mul_assoc, edgeCocycle, edgeValue_mul hs (hγ u s hs hs') (hu s hs hs')
        (mem_openStar_starVertex _ s hs hs')]
  have h1 : edgeValue K.toPreAbstractSimplicialComplex T (starVertex K x) v *
      edgeValue _ T v (starVertex K (γ 0)) = 1 := by
    rw [γ.source, edgeValue_swap v, inv_mul_cancel]
  simp only [h1, γ.target] at h
  exact congrArg IsLocalCocycle.Total.value h

/-- The transport of a path inside a simplex. -/
theorem edgeTransport_of_mem_convexHull (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    {x y : K.space} (γ : Path x y) (hγ : ∀ t, (γ t).1 ∈ convexHull ℝ (s : Set E)) :
    (edgeTransport T hK).toFun γ = edgeValue _ T (starVertex K x) (starVertex K y) := by
  have hmem t : starVertex K (γ t) ∈ s := mem_openStar_starVertex _ s hs (hγ t)
  have hx : starVertex K x ∈ s := γ.source ▸ hmem 0
  have h := (isLocalCocycle (T := T) hK).monodromy_mk γ
    (fun t => edgeValue _ T (starVertex K x) (starVertex K (γ t))) fun t =>
      Eventually.of_forall fun u => (edgeValue_mul hs hx (hmem t) (hmem u)).symm
  simp only [γ.source, γ.target, edgeValue_self] at h
  exact congrArg IsLocalCocycle.Total.value h

/-- The transport of the straight path between two vertices. -/
theorem edgeTransport_linePath (hK : K.faces.Finite) {v w : K.vertices}
    (h : ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s) :
    (edgeTransport T hK).toFun (linePath (x := inclusion K.vertices_subset_space v)
      (y := inclusion K.vertices_subset_space w) (segment_subset_of_mem h)) =
      edgeValue _ T v.1 w.1 := by
  obtain ⟨s, hs, hv, hw⟩ := h
  rw [edgeTransport_of_mem_convexHull hK hs, starVertex_inclusion, starVertex_inclusion]
  exact fun t => (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hv)
    (subset_convexHull ℝ _ hw) (Path.range_segment v.1 w.1 ▸ mem_range_self t)

/-- The transport of a path in the tree is trivial. -/
theorem edgeTransport_walkPath (hK : K.faces.Finite) {v w : K.vertices}
    (p : (T.induce K.vertices).Walk v w) : (edgeTransport T hK).toFun (walkPath hT p) = 1 := by
  induction p with
  | nil => exact PathTransport.map_refl _ _
  | cons h p ih =>
    refine ((edgeTransport T hK).map_trans _ _).trans ?_
    rw [ih, mul_one]
    exact (edgeTransport_linePath hK (hT _ _ h)).trans (edgeValue_of_adj h)

/-- The transport of loops undoes the map to the fundamental group. -/
theorem loopHom_toFundamentalGroup (hK : K.faces.Finite)
    (g : PresentedGroup (relators K.toPreAbstractSimplicialComplex T)) :
    (edgeTransport T hK).loopHom _ (toFundamentalGroup hT hT' v₀ g) = g := by
  refine DFunLike.congr_fun (f := ((edgeTransport T hK).loopHom _).comp
    (toFundamentalGroup hT hT' v₀)) (g := MonoidHom.id _) (PresentedGroup.ext fun e => ?_) g
  rw [MonoidHom.comp_apply, toFundamentalGroup, PresentedGroup.toGroup.of, edgeLoop,
    MonoidHom.id_apply]
  refine ((edgeTransport T hK).loopHom_apply _).trans ?_
  have h v : (edgeTransport T hK).toFun (treePath hT hT' v₀ v) = 1 :=
    edgeTransport_walkPath hT hK _
  have hw := h (edgeTarget e)
  rw [PathTransport.map_trans, PathTransport.map_trans, h, one_mul, PathTransport.toFun_symm, hw,
    inv_one, mul_one, of_eq_edgeValue]
  exact edgeTransport_linePath hK (v := edgeSource e) (w := edgeTarget e) e.exists_mem

/-- The loops along the edges generate the fundamental group. -/
theorem surjective_toFundamentalGroup (hK : K.faces.Finite) :
    Function.Surjective (toFundamentalGroup hT hT' v₀) := fun g => by
  have key {x y : K.space} (γ : Path x y) :
      (loopTransport (pointPath (treePath hT hT' v₀))).toFun γ =
        toFundamentalGroup hT hT' v₀ ((edgeTransport T hK).toFun γ) := by
    refine PathTransport.eq_of_forall_nhds _
      ((edgeTransport T hK).map (toFundamentalGroup hT hT' v₀))
      (fun z => ⟨_, (isOpen_openStar hK _).mem_nhds (mem_openStar_starVertex z),
        fun a b δ hδ => ?_⟩) γ
    have ha : a ∈ openStar K (starVertex K z) := δ.source ▸ hδ 0
    have hb : b ∈ openStar K (starVertex K z) := δ.target ▸ hδ 1
    refine (loopTransport_pointPath δ hδ ha hb).trans (Eq.symm ?_)
    show toFundamentalGroup hT hT' v₀ ((edgeTransport T hK).toFun δ) = _
    rw [edgeTransport_of_mem_openStar hK δ hδ, map_mul]
    exact congrArg₂ _ (toFundamentalGroup_edgeValue hT hT' v₀ ⟨_, _, exists_mem_starVertex ha⟩)
      (toFundamentalGroup_edgeValue hT hT' v₀ ⟨_, _, exists_mem_starVertex' hb⟩)
  let β : Concat K.space (inclusion K.vertices_subset_space v₀) :=
    .mk (pointPath (treePath hT hT' v₀) _)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (β⁻¹ * g * β).unop)
  have hγ' : Concat.mk γ = β⁻¹ * g * β := congrArg MulOpposite.op hγ
  refine ⟨(edgeTransport T hK).toFun γ, ?_⟩
  rw [← key]
  calc (loopTransport (pointPath (treePath hT hT' v₀))).toFun γ = β * (Concat.mk γ * β⁻¹) := rfl
    _ = g := by rw [hγ']; group

/-- **The edge-path group of a finite simplicial complex is its fundamental group.** -/
theorem bijective_toFundamentalGroup (hK : K.faces.Finite) :
    Function.Bijective (toFundamentalGroup hT hT' v₀) :=
  ⟨Function.LeftInverse.injective (loopHom_toFundamentalGroup hT hT' v₀ hK),
    surjective_toFundamentalGroup hT hT' v₀ hK⟩

end Published3.SimplicialComplex
