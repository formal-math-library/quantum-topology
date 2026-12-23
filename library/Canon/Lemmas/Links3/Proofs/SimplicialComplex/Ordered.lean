import Canon.Bridge.Proofs.StateSum.SingularManifold
import Canon.Topology.PiecewiseLinear.Pachner
import Canon.Topology.PiecewiseLinear.SimplicialManifold
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT

/-!
# Ordered simplicial complexes in two definitions

`Canon.OrderedSimplicialComplex V` is an ordered complex in which every element of `V` is a vertex.
The ordered complexes of `OrderedSimplicialComplex V` may leave out elements of `V`.  An ordered
triangulation of a space is a complex of the first kind on the numbers of its vertices.

## Main results

* `orderedComplexEquiv`: the ordered complexes `Canon.OrderedSimplicialComplex V` are those of
  `OrderedSimplicialComplex V` with all elements of `V` as vertices.
* `triangulationSimplexEquiv`: the increasing simplices of an ordered triangulation are those of its
  ordered complex, and `triangulationSimplexEquiv_restrict` says that the subsimplices on given
  positions are the same.
* `isSingularManifold_iff`: the two definitions of a singular 3-manifold agree.
* `exists_isSingularManifold_not_isPseudoThreeManifold`: the pseudo 3-manifolds of
  `IsPseudoThreeManifold` are another notion, with a condition at the vertices.
-/

universe u

namespace Published3.Links.OrderedComplex

section Complex

variable {V : Type u} [DecidableEq V]

/-- The ordered complexes `Canon.OrderedSimplicialComplex V` are the ordered complexes of
`OrderedSimplicialComplex V` in which every element of `V` is a vertex: the simplices are the same,
and so is the relation that orders the vertices of each simplex. -/
def orderedComplexEquiv :
    Canon.OrderedSimplicialComplex V ≃
      {K : OrderedSimplicialComplex V // ∀ v : V, {v} ∈ K.faces} where
  toFun K := ⟨{
    toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex
    lt := K.rel
    exists_mem_of_lt := fun {v w} h => ⟨{v, w}, K.mem_of_rel h, by simp, by simp⟩
    irrefl := K.rel_irrefl
    trans := fun _ hs => K.rel_trans hs
    total := fun _ hs => K.rel_or_rel hs }, K.singleton_mem⟩
  invFun K := {
    toPreAbstractSimplicialComplex := K.1.toPreAbstractSimplicialComplex
    singleton_mem := K.2
    rel := K.1.lt
    mem_of_rel := fun {v w} h => by
      obtain ⟨s, hs, hv, hw⟩ := K.1.exists_mem_of_lt h
      exact (K.1.isRelLowerSet_faces hs).2
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)
    rel_irrefl := K.1.irrefl
    rel_trans := fun {s} hs => K.1.trans s hs
    rel_or_rel := fun {s} hs => K.1.total s hs }
  left_inv _ := rfl
  right_inv _ := rfl

end Complex

section Triangulation

variable {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)

/-- The ordered complex of an ordered triangulation, on the numbers of its vertices: a set of
numbers is a simplex when the vertices with these numbers span one, and the vertices of a simplex
are ordered by their numbers. -/
def triangulationComplex : Canon.OrderedSimplicialComplex (Fin T.card) where
  faces := {s | s.map T.vertex ∈ T.complex.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.map_nonempty.1 (T.complex.nonempty_of_mem_faces hs),
    fun _ ht hne => T.complex.down_closed hs (Finset.map_subset_map.2 ht) hne.map⟩
  singleton_mem v := by
    show Finset.map T.vertex {v} ∈ T.complex.faces
    rw [Finset.map_singleton]
    exact (@monoEquivOfFin T.complex.vertices _ T.vertexOrder T.card rfl v).2
  rel v w := v < w ∧ Finset.map T.vertex {v, w} ∈ T.complex.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw huv hvw := ⟨huv.1.trans hvw.1,
    T.complex.down_closed hs (Finset.map_subset_map.2
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)))
        (Finset.insert_nonempty _ _).map⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, T.complex.down_closed hs (Finset.map_subset_map.2
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)))
        (Finset.insert_nonempty _ _).map⟩)
    fun h => ⟨h, T.complex.down_closed hs (Finset.map_subset_map.2
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)))
        (Finset.insert_nonempty _ _).map⟩

/-- The simplices of an ordered triangulation, increasing lists of numbers of vertices, are the
simplices of its ordered complex. -/
def triangulationSimplexEquiv (k : ℕ) : (triangulationComplex T).Simplex k ≃ T.Simplex k where
  toFun σ := ⟨σ.1, fun _ _ h => (σ.2.1 _ _ h).1, σ.2.2⟩
  invFun σ := ⟨σ.1, fun i j h => ⟨σ.2.1 h, T.complex.down_closed σ.2.2 (Finset.map_subset_map.2
    (Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
        (Finset.insert_nonempty _ _).map⟩, σ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On an ordered triangulation the subsimplex `Canon.OrderedSimplicialComplex.Simplex.restrict` of
a simplex `σ` on the positions `g` is the subsimplex `OrderedTriangulation.Simplex.sub` of `σ` with
the vertices `σ (g i)`. -/
theorem triangulationSimplexEquiv_restrict {j k : ℕ} (σ : (triangulationComplex T).Simplex k)
    (g : Fin (j + 1) → Fin (k + 1)) (hg : StrictMono g) :
    triangulationSimplexEquiv T j (σ.restrict g hg) =
      (triangulationSimplexEquiv T k σ).sub (σ.1 ∘ g) g hg fun _ => rfl :=
  rfl

/-- The subsimplices `OrderedTriangulation.Simplex.sub` of a simplex `σ` of an ordered
triangulation are exactly the restrictions `Canon.OrderedSimplicialComplex.Simplex.restrict` of
`σ`. -/
theorem sub_eq_restrict {j k : ℕ} (σ : T.Simplex k) (s : Fin (j + 1) → Fin T.card)
    (g : Fin (j + 1) → Fin (k + 1)) (hg : StrictMono g) (hs : ∀ i, σ.1 (g i) = s i) :
    σ.sub s g hg hs =
      triangulationSimplexEquiv T j (((triangulationSimplexEquiv T k).symm σ).restrict g hg) :=
  Subtype.ext (funext fun i => (hs i).symm)

end Triangulation

section Singular

variable {V : Type u} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)

/-- A complex with finitely many vertices is a singular 3-manifold in the sense of
`Canon.SimplicialComplex.IsSingularManifold`, with conditions on the graphs of the links, exactly
when it is one in the sense of `PreAbstractSimplicialComplex.IsSingularManifold`, where the links of
edges are circles and those of triangles pairs of points. -/
theorem isSingularManifold_iff :
    Canon.SimplicialComplex.IsSingularManifold K ↔
      K.toPreAbstractSimplicialComplex.IsSingularManifold :=
  K.isSingularManifold_iff_other.symm

/-- No space with exactly one point is a pseudo 3-manifold. -/
theorem not_isPseudoThreeManifold_of_subsingleton {M : Type u} [TopologicalSpace M]
    [Subsingleton M] [Nonempty M] : ¬IsPseudoThreeManifold M := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨S, _, _, -, -, -, U, hU, e, x, -⟩ := h p
  have h1 : (Quot.mk _ (x, 0) : ClosedCone S) = Quot.mk _ (x, 1) :=
    e.symm.injective (Subsingleton.elim _ _)
  have h2 := congrArg
    (Quot.lift (fun a : S × unitInterval => a.2) fun _ _ h => h.1.trans h.2.symm) h1
  exact zero_ne_one h2

/-- A singular 3-manifold `Canon.SimplicialComplex.IsSingularManifold` need not be a pseudo
3-manifold `IsPseudoThreeManifold`: the second notion asks that a point has a connected closed
surface around it, and the first asks nothing at the vertices, so that a single vertex is a singular
3-manifold. -/
theorem exists_isSingularManifold_not_isPseudoThreeManifold :
    ∃ K : AbstractSimplicialComplex (Fin 1), Canon.SimplicialComplex.IsSingularManifold K ∧
      ¬IsPseudoThreeManifold (Canon.geometricRealization K) := by
  let K : AbstractSimplicialComplex (Fin 1) := ⊤
  have hc : ∀ s : Finset (Fin 1), s.card ≤ 1 := fun s => (Finset.card_le_univ s).trans (by simp)
  refine ⟨K, ⟨fun s _ => (hc s).trans (by norm_num), fun s _ h => ?_, fun s _ h => ?_,
    fun s _ h => ?_⟩, ?_⟩
  · exact absurd (hc s) (by omega)
  · exact absurd (hc s) (by omega)
  · exact absurd (hc s) (by omega)
  · have hone : ∀ x ∈ Canon.geometricRealization K, x = fun _ => 1 := fun x hx => by
      obtain ⟨s, -, hx⟩ := Set.mem_iUnion₂.1 hx
      funext i
      simpa [Subsingleton.elim i 0] using hx.1.2
    have : Subsingleton (Canon.geometricRealization K) :=
      ⟨fun x y => Subtype.ext ((hone x x.2).trans (hone y y.2).symm)⟩
    have : Nonempty (Canon.geometricRealization K) :=
      ⟨⟨Pi.single 0 1, Set.mem_iUnion₂.2 ⟨{0}, K.singleton_mem 0, single_mem_stdSimplex ℝ 0,
        fun v hv => absurd (Finset.mem_singleton.2 (Subsingleton.elim v 0)) hv⟩⟩⟩
    exact not_isPseudoThreeManifold_of_subsingleton

end Singular

end Published3.Links.OrderedComplex
