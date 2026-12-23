/-
The topology coinduced by the simplices on the underlying space of a simplicial complex.
-/
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# The topology coinduced by the simplices of a simplicial complex

On the underlying space of a simplicial complex `K` of a real normed space, the simplices
coinduce a topology: a set is open when its trace on every simplex is open in the simplex.

* `Geometry.SimplicialComplex.iSup_coinduced_le`: it is finer than the topology of a subset of
  the ambient space.
* `Geometry.SimplicialComplex.iSup_coinduced_eq_of_finite`: the two agree when `K` has finitely
  many simplices.
* `Geometry.SimplicialComplex.coinducedHomeomorph`: for such complexes a homeomorphism of the
  underlying subsets is a homeomorphism for the coinduced topologies.
* `Geometry.SimplicialComplex.realPoints S`: the complex in `ℝ` whose simplices are the points
  of `S`; the topology coinduced by its simplices is discrete.
-/

namespace Geometry.SimplicialComplex

open Set TopologicalSpace

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The topology coinduced by the simplices on the underlying space of a simplicial complex is
finer than the topology of a subset of the ambient space. -/
theorem iSup_coinduced_le (K : SimplicialComplex ℝ E) :
    (⨆ s : K.faces, coinduced (fun x : convexHull ℝ (s.1 : Set E) =>
      (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) inferInstance) ≤
        instTopologicalSpaceSubtype :=
  iSup_le fun _ => continuous_iff_coinduced_le.1 (continuous_subtype_val.subtype_mk _)

/-- On the underlying space of a simplicial complex with finitely many simplices, the topology
coinduced by the simplices is the topology of a subset of the ambient space. -/
theorem iSup_coinduced_eq_of_finite {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    (⨆ s : K.faces, coinduced (fun x : convexHull ℝ (s.1 : Set E) =>
      (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) inferInstance) =
        instTopologicalSpaceSubtype := by
  refine le_antisymm (iSup_coinduced_le K) fun U hU => ?_
  have hfin : Finite K.faces := hK.to_subtype
  have hcl : ∀ s : K.faces, IsClosed ((fun x : convexHull ℝ (s.1 : Set E) =>
      (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) ''
        ((fun x : convexHull ℝ (s.1 : Set E) =>
          (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) ⁻¹' Uᶜ)) := fun s => by
    have hc : CompactSpace (convexHull ℝ (s.1 : Set E)) :=
      isCompact_iff_compactSpace.1 (s.1.finite_toSet.isCompact_convexHull ℝ)
    exact (continuous_subtype_val.subtype_mk _).isClosedMap _
      (isClosed_compl_iff.2 (isOpen_coinduced.1 (isOpen_iSup_iff.1 hU s)))
  have hUc : Uᶜ = ⋃ s : K.faces, (fun x : convexHull ℝ (s.1 : Set E) =>
      (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) ''
        ((fun x : convexHull ℝ (s.1 : Set E) =>
          (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) ⁻¹' Uᶜ) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun s => image_preimage_subset _ _)
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 x.2
    exact mem_iUnion.2 ⟨⟨s, hs⟩, ⟨x.1, hxs⟩, hx, rfl⟩
  refine isClosed_compl_iff.1 ?_
  rw [hUc]
  exact isClosed_iUnion_of_finite hcl

/-- A homeomorphism stays one when the two topologies are replaced by equal ones. -/
def _root_.Homeomorph.ofTopologyEq {X Y : Type*} {tX tX' : TopologicalSpace X}
    {tY tY' : TopologicalSpace Y} (e : @Homeomorph X Y tX tY) (hX : tX' = tX) (hY : tY' = tY) :
    @Homeomorph X Y tX' tY' := by
  subst hX hY
  exact e

theorem _root_.Homeomorph.ofTopologyEq_apply {X Y : Type*} {tX tX' : TopologicalSpace X}
    {tY tY' : TopologicalSpace Y} (e : @Homeomorph X Y tX tY) (hX : tX' = tX) (hY : tY' = tY)
    (x : X) : @DFunLike.coe (@Homeomorph X Y tX' tY') X (fun _ => Y) _ (e.ofTopologyEq hX hY) x =
      @DFunLike.coe (@Homeomorph X Y tX tY) X (fun _ => Y) _ e x := by
  subst hX hY
  rfl

/-- For simplicial complexes with finitely many simplices, a homeomorphism of the underlying
subsets is a homeomorphism for the topologies coinduced by the simplices. -/
def coinducedHomeomorph {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'}
    (hK' : K'.faces.Finite) (hK : K.faces.Finite) (e : K'.space ≃ₜ K.space) :
    @Homeomorph K'.space K.space
      (⨆ s : K'.faces, coinduced (fun x : convexHull ℝ (s.1 : Set E') =>
        (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K'.space)) inferInstance)
      (⨆ s : K.faces, coinduced (fun x : convexHull ℝ (s.1 : Set E) =>
        (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) inferInstance) :=
  e.ofTopologyEq (iSup_coinduced_eq_of_finite hK') (iSup_coinduced_eq_of_finite hK)

theorem coinducedHomeomorph_apply {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'}
    (hK' : K'.faces.Finite) (hK : K.faces.Finite) (e : K'.space ≃ₜ K.space) (x : K'.space) :
    coinducedHomeomorph hK' hK e x = e x :=
  Homeomorph.ofTopologyEq_apply e _ _ x

/-- The complex `realSegment a b` has finitely many simplices. -/
theorem finite_faces_realSegment {a b : ℝ} (hab : a < b) : (realSegment a b hab).faces.Finite :=
  (Finset.finite_toSet ({a, b} : Finset ℝ).powerset).subset fun _ hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2)

/-- The complex `realBrokenSegment a b c` has finitely many simplices. -/
theorem finite_faces_realBrokenSegment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (realBrokenSegment a b c hab hbc).faces.Finite :=
  (Finset.finite_toSet (({a, b} : Finset ℝ).powerset ∪ ({b, c} : Finset ℝ).powerset)).subset
    fun _ hs => Finset.mem_coe.2 (Finset.mem_union.2
      (hs.2.imp Finset.mem_powerset.2 Finset.mem_powerset.2))

/-- The simplicial complex in `ℝ` whose simplices are the points of the set `S`. -/
def realPoints (S : Set ℝ) : SimplicialComplex ℝ ℝ where
  faces := {s | ∃ x ∈ S, s = {x}}
  isRelLowerSet_faces := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Finset.singleton_nonempty x, fun t hts ht =>
      ⟨x, hx, (Finset.Nonempty.subset_singleton_iff ht).1 hts⟩⟩
  indep := by
    rintro _ ⟨x, -, rfl⟩
    have : Subsingleton ({x} : Finset ℝ) :=
      ⟨fun p q => Subtype.ext
        ((Finset.mem_singleton.1 p.2).trans (Finset.mem_singleton.1 q.2).symm)⟩
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩ z ⟨hzx, hzy⟩
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzx hzy
    subst hzx
    subst hzy
    rw [Finset.coe_singleton, inter_self, convexHull_singleton]
    rfl

theorem mem_faces_realPoints {S : Set ℝ} {s : Finset ℝ} :
    s ∈ (realPoints S).faces ↔ ∃ x ∈ S, s = {x} :=
  Iff.rfl

/-- The underlying space of `realPoints S` is `S`. -/
theorem space_realPoints (S : Set ℝ) : (realPoints S).space = S := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨_, ⟨y, hy, rfl⟩, hxs⟩ := mem_space_iff.1 hx
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
    exact hxs ▸ hy
  · exact mem_space_iff.2
      ⟨{x}, ⟨x, hx, rfl⟩, subset_convexHull ℝ _ (Finset.mem_singleton_self x)⟩

/-- The topology coinduced by the simplices of `realPoints S` is discrete. -/
theorem iSup_coinduced_realPoints (S : Set ℝ) :
    (⨆ s : (realPoints S).faces, coinduced (fun x : convexHull ℝ (s.1 : Set ℝ) =>
      (⟨x.1, convexHull_subset_space s.2 x.2⟩ : (realPoints S).space)) inferInstance) =
        ⊥ := by
  refine eq_bot_iff.2 fun U _ => isOpen_iSup_iff.2 fun s => isOpen_coinduced.2 ?_
  obtain ⟨_, x, -, rfl⟩ := s
  have : Subsingleton (convexHull ℝ ((({x} : Finset ℝ) : Set ℝ))) := by
    rw [Finset.coe_singleton, convexHull_singleton]
    infer_instance
  exact isOpen_discrete _

end Geometry.SimplicialComplex
