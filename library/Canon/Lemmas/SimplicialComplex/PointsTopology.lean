/-
Topology of the complex of dimension zero on a set of points.
-/
import Canon.Lemmas.SimplicialComplex.Points
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Lemmas

/-!
# Local finiteness of a complex of points

The closed simplices of the complex `Geometry.SimplicialComplex.ofPoints S` of the points of a
subset `S` of a topological vector space are the points of `S`.  They form a locally finite
family in the polyhedron `S` exactly when `S` is discrete.  The integers form a discrete subset
of the real line; the points `1 / (k + 1)` together with their limit `0` form a totally
disconnected subset which is not discrete.

The file does not use any definition of a locally finite complex or of a homology manifold.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (S : Set E)

/-- The polyhedron of the complex of the points of `S` is discrete exactly when `S` is. -/
theorem discreteTopology_space_ofPoints_iff :
    DiscreteTopology (ofPoints S).space ↔ DiscreteTopology S := by
  rw [space_ofPoints]

/-- The polyhedron of the complex of the points of `S` is totally disconnected exactly when `S`
is. -/
theorem totallyDisconnectedSpace_space_ofPoints_iff :
    TotallyDisconnectedSpace (ofPoints S).space ↔ TotallyDisconnectedSpace S := by
  rw [space_ofPoints]

/-- The closed simplices of the complex of the points of `S` form a locally finite family in its
polyhedron exactly when `S` is discrete. -/
theorem locallyFinite_ofPoints_iff [T1Space E] :
    LocallyFinite (fun s : (ofPoints S).faces =>
        {p : (ofPoints S).space | (p : E) ∈ convexHull ℝ (s.1 : Set E)}) ↔
      DiscreteTopology S := by
  rw [← discreteTopology_space_ofPoints_iff]
  constructor
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun p => ?_
    obtain ⟨t, ht, hfin⟩ := h p
    refine isOpen_singleton_of_finite_mem_nhds p ht ?_
    have hq : ∀ q : (ofPoints S).space, ({(q : E)} : Finset E) ∈ (ofPoints S).faces := fun q =>
      mem_faces_ofPoints.2 ⟨q, (Set.ext_iff.1 (space_ofPoints S) q).1 q.2, rfl⟩
    refine Set.Finite.of_finite_image (f := fun q : (ofPoints S).space =>
      (⟨{(q : E)}, hq q⟩ : (ofPoints S).faces)) (hfin.subset ?_) ?_
    · rintro _ ⟨q, hqt, rfl⟩
      refine ⟨q, ?_, hqt⟩
      change (q : E) ∈ convexHull ℝ ((({(q : E)} : Finset E)) : Set E)
      rw [Finset.coe_singleton, convexHull_singleton]
      exact Set.mem_singleton _
    · intro q _ q' _ hqq'
      exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val hqq'))
  · intro h p
    refine ⟨{p}, (isOpen_discrete _).mem_nhds (Set.mem_singleton p), ?_⟩
    have hp : ({(p : E)} : Finset E) ∈ (ofPoints S).faces :=
      mem_faces_ofPoints.2 ⟨p, (Set.ext_iff.1 (space_ofPoints S) p).1 p.2, rfl⟩
    refine (Set.finite_singleton (⟨{(p : E)}, hp⟩ : (ofPoints S).faces)).subset ?_
    rintro ⟨s, hs⟩ ⟨q, hqs, hqp⟩
    obtain rfl : q = p := hqp
    obtain ⟨x, -, rfl⟩ := mem_faces_ofPoints.1 hs
    have hqx : (q : E) ∈ convexHull ℝ ((({x} : Finset E)) : Set E) := hqs
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hqx
    exact Subtype.ext (congrArg (fun y : E => ({y} : Finset E)) hqx.symm)

/-- The integers form a discrete subset of the real line. -/
instance discreteTopology_range_intCast : DiscreteTopology (Set.range ((↑) : ℤ → ℝ)) :=
  (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology_iff).1 inferInstance

/-- The points `1 / (k + 1)` of the real line together with their limit `0`. -/
def harmonicPoints : Set ℝ :=
  insert 0 (Set.range fun k : ℕ => 1 / ((k : ℝ) + 1))

/-- The set of the points `1 / (k + 1)` and `0` is totally disconnected: it is countable. -/
instance totallyDisconnectedSpace_harmonicPoints : TotallyDisconnectedSpace harmonicPoints :=
  totallyDisconnectedSpace_subtype_iff.2
    ((Set.countable_range _).insert 0).isTotallyDisconnected

/-- The set of the points `1 / (k + 1)` and `0` is not discrete: the points `1 / (k + 1)` tend
to `0`. -/
theorem not_discreteTopology_harmonicPoints : ¬ DiscreteTopology harmonicPoints := by
  intro h
  have h0 : (0 : ℝ) ∈ harmonicPoints := Set.mem_insert _ _
  have hopen : IsOpen ({⟨0, h0⟩} : Set harmonicPoints) := isOpen_discrete _
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
  have h0U : (0 : ℝ) ∈ U := by
    have : (⟨0, h0⟩ : harmonicPoints) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact Set.mem_singleton _
    exact this
  have hlim : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (hlim.eventually (hU.mem_nhds h0U)).exists
  have hmem : (1 / ((k : ℝ) + 1)) ∈ harmonicPoints := Set.mem_insert_of_mem _ ⟨k, rfl⟩
  have : (⟨1 / ((k : ℝ) + 1), hmem⟩ : harmonicPoints) ∈ Subtype.val ⁻¹' U := hk
  rw [hUeq, Set.mem_singleton_iff, Subtype.ext_iff] at this
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact hpos.ne' this

end Geometry.SimplicialComplex
