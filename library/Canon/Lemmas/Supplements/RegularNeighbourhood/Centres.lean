/-
Moving the centres of a derived subdivision of an infinite complex.
-/
import Canon.Lemmas.RegularNeighbourhood.Superlevel
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Moving the centres of a derived subdivision

The map which moves the centres of the simplices of a complex, affine on the simplices of the
derived subdivision, maps each simplex of the complex to itself and is continuous there.  So it is a
homeomorphism of the polyhedron also when the complex is infinite.

## Main results

* `Supplements.RegularNeighbourhood.isSubdivisionOf_derivedSubdivision`
* `Supplements.RegularNeighbourhood.moveCentres_mem_convexHull`
* `Supplements.RegularNeighbourhood.continuousOn_moveCentres`
-/

noncomputable section

open ComparisonTheorems.RegularNeighbourhood Geometry Geometry.SimplicialComplex
open Published2.DerivedSubdivision Set Topology

namespace Supplements.RegularNeighbourhood

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {c : Finset E → E}

/-- The simplices of a derived subdivision lie in simplices of the complex. -/
theorem exists_convexHull_subset (hc : IsCentreMap K c) {s : Finset E}
    (hs : s ∈ (derivedSubdivision K c hc).faces) :
    ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨C, hne, hC, hch, hCs⟩ := hs
  obtain ⟨t, ht, hle⟩ := exists_top hne hch
  refine ⟨t, hC ht, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  rw [hCs]
  rintro _ ⟨r, hr, rfl⟩
  exact (centre_mem_convexHull_iff hc (hC hr) (hC ht)).2 (hle r hr)

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {c d : Finset E → E} {s : Finset E} {x : E}

/-- A derived subdivision is a subdivision. -/
theorem isSubdivisionOf_derivedSubdivision (hc : IsCentreMap K c) :
    (derivedSubdivision K c hc).IsSubdivisionOf K := by
  classical
  refine ⟨space_derivedSubdivision hc, fun s hs => exists_convexHull_subset hc hs, fun t ht =>
    (t.powerset.image c).powerset.finite_toSet.subset ?_⟩
  rintro s ⟨⟨C, -, hC, -, hCs⟩, hst⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun p hp => ?_)
  obtain ⟨r, hr, rfl⟩ := hCs.subset hp
  exact Finset.mem_image_of_mem c (Finset.mem_powerset.2
    ((centre_mem_convexHull_iff hc (hC hr) ht).1 (hst (subset_convexHull ℝ _ hp))))

/-- The centres near a point of a simplex belong to faces of this simplex. -/
theorem centre_mem_convexHull (hc : IsCentreMap K c) (hs : s ∈ K.faces)
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∀ p ∈ (coord (derivedSubdivision K c hc) x).support, p ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨⟨C, hne, hC, hch, hCx⟩, h1, h2⟩ := coord_spec (K := derivedSubdivision K c hc)
    ((space_derivedSubdivision hc).superset (K.convexHull_subset_space hs hx))
  obtain ⟨t, ht, hle⟩ := exists_top hne hch
  have h := (coord_weightedSum_of_forall_mem (hC ht)
    (coord_nonneg (derivedSubdivision K c hc) x) h1 fun p hp => by
      obtain ⟨r, hr, rfl⟩ := hCx.subset hp
      exact (centre_mem_convexHull_iff hc (hC hr) (hC ht)).2 (hle r hr)).2
  rw [h2] at h
  intro p hp
  obtain ⟨r, hr, rfl⟩ := hCx.subset hp
  refine (centre_mem_convexHull_iff hc (hC hr) hs).2 fun v hv => support_coord_subset hs hx ?_
  have hrv : coord K (c r) v ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, ((mem_simplexInterior_iff (hC hr)).1 (hc r (hC hr))).2]
  rw [Finsupp.mem_support_iff, h, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun q _ => ?_) ⟨c r, hp, ?_⟩).ne'
  · exact mul_nonneg (coord_nonneg _ _ _) (coord_nonneg _ _ _)
  · exact mul_pos ((coord_nonneg _ _ _).lt_of_ne' (Finsupp.mem_support_iff.1 hp))
      ((coord_nonneg _ _ _).lt_of_ne' hrv)

/-- Moving the centres maps each simplex of the complex to itself. -/
theorem moveCentres_mem_convexHull (hc : IsCentreMap K c) (hd : IsCentreMap K d)
    (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) :
    moveCentres hc d x ∈ convexHull ℝ (s : Set E) := by
  have hxK := (space_derivedSubdivision hc).superset (K.convexHull_subset_space hs hx)
  obtain ⟨⟨C, -, hC, -, hCx⟩, h1, -⟩ := coord_spec hxK
  rw [moveCentres, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (convex_convexHull ℝ _).sum_mem (fun p _ => coord_nonneg _ _ _) ?_ fun p hp => ?_
  · rw [← h1, coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv]
  · have hps := centre_mem_convexHull hc hs hx p hp
    obtain ⟨r, hr, rfl⟩ := hCx.subset hp
    rw [centreMap_apply hc (hC hr)]
    exact (centre_mem_convexHull_iff hd (hC hr) hs).2
      ((centre_mem_convexHull_iff hc (hC hr) hs).1 hps)

/-- Moving the centres is continuous on each simplex of the complex. -/
theorem continuousOn_moveCentres (hc : IsCentreMap K c) (hs : s ∈ K.faces) :
    ContinuousOn (moveCentres hc d) (convexHull ℝ (s : Set E)) := by
  set R := {r ∈ (derivedSubdivision K c hc).faces |
    convexHull ℝ (r : Set E) ⊆ convexHull ℝ (s : Set E)}
  have : Finite R := ((isSubdivisionOf_derivedSubdivision hc).2.2 s hs).to_subtype
  refine ((locallyFinite_of_finite fun r : R => convexHull ℝ (r.1 : Set E)).continuousOn_iUnion
    (fun r => r.1.finite_toSet.isClosed_convexHull ℝ) fun r => ?_).mono fun x hx => ?_
  · obtain ⟨a, ha⟩ := exists_affineMap_coord r.2.1
    exact (((Finsupp.linearCombination ℝ (centreMap K c d)).toAffineMap.comp
      a).continuousOn_convexHull_finset r.1).congr fun x hx => congrArg _ (ha x hx).1
  · have hx' := (space_derivedSubdivision hc).superset (K.convexHull_subset_space hs hx)
    exact mem_iUnion.2 ⟨⟨_, (coord_spec hx').1, convexHull_min
      (fun p hp => centre_mem_convexHull hc hs hx p hp) (convex_convexHull ℝ _)⟩,
      mem_convexHull_support_coord hx'⟩

end Supplements.RegularNeighbourhood
