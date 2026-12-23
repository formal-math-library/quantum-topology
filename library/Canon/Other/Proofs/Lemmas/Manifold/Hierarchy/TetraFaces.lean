import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The faces of a tetrahedron

The boundary of a tetrahedron consists of its four faces.

## Main results

* `Canon.mem_frontier_convexHull_iff`
-/

open Set

namespace Canon

variable {T : Finset (EuclideanSpace ℝ (Fin 3))}

/-- Four independent points form an affine basis of space. -/
private lemma exists_basis (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)))
    (h4 : T.card = 4) : ∃ b : AffineBasis T ℝ (EuclideanSpace ℝ (Fin 3)),
      range b = (T : Set _) ∧ ∀ i, b i = i.1 := by
  refine ⟨⟨Subtype.val, hT, ?_⟩, Subtype.range_coe, fun _ => rfl⟩
  rw [hT.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp [h4]

/-- A point of the tetrahedron lies in the hull of the vertices with non-zero coordinate. -/
private lemma mem_hull_of_coord_zero {b : AffineBasis T ℝ (EuclideanSpace ℝ (Fin 3))}
    (hb : ∀ i, b i = i.1) {z : EuclideanSpace ℝ (Fin 3)} (hz : ∀ i, 0 ≤ b.coord i z)
    {U : Finset (EuclideanSpace ℝ (Fin 3))} (hU : ∀ i : T, i.1 ∉ U → b.coord i z = 0) :
    z ∈ convexHull ℝ (U : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : T => i.1 ∈ U), b.coord i z = 1 := by
    rw [Finset.sum_filter_of_ne fun i _ hne => by_contra fun h => hne (hU i h)]
    exact b.sum_coord_apply_eq_one z
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : T => i.1 ∈ U), b.coord i z • b i = z := by
    rw [Finset.sum_filter_of_ne fun i _ hne => by_contra fun h =>
      hne (by rw [hU i h, zero_smul])]
    exact b.linear_combination_coord_eq_self z
  rw [← h2]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hz i) h1 fun i hi =>
    subset_convexHull ℝ _ (by rw [hb]; exact (Finset.mem_filter.1 hi).2)

/-- On a face the coordinate of the opposite vertex vanishes. -/
private lemma coord_eq_zero {b : AffineBasis T ℝ (EuclideanSpace ℝ (Fin 3))}
    (hb : ∀ i, b i = i.1) {i : T}
    {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ convexHull ℝ (↑(T.erase i.1) : Set (EuclideanSpace ℝ (Fin 3)))) :
    b.coord i z = 0 := by
  refine convexHull_min (fun v hv => ?_) ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i)) hz
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hv)
  have h := b.coord_apply_ne (i := i) (j := ⟨v, hmem⟩) fun e => hne (congrArg Subtype.val e).symm
  rwa [hb] at h

/-- The boundary of a tetrahedron is made of its four faces. -/
theorem mem_frontier_convexHull_iff
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3))) (h4 : T.card = 4)
    {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) ↔
      ∃ v ∈ T, z ∈ convexHull ℝ ((T : Set (EuclideanSpace ℝ (Fin 3))) \ {v}) := by
  obtain ⟨b, hbr, hb⟩ := exists_basis hT h4
  rw [(T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.frontier_eq, ← hbr,
    b.interior_convexHull, b.convexHull_eq_nonneg_coord]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [mem_ofPred_eq, not_forall, not_lt] at h2
    obtain ⟨i, hi⟩ := h2
    refine ⟨i.1, i.2, ?_⟩
    rw [hbr, ← Finset.coe_erase]
    refine mem_hull_of_coord_zero hb h1 fun j hj => ?_
    obtain rfl : j = i := Subtype.ext (by_contra fun hne => hj (Finset.mem_erase.2 ⟨hne, j.2⟩))
    exact le_antisymm hi (h1 j)
  · rintro ⟨v, hv, hz⟩
    rw [hbr, ← Finset.coe_erase] at hz
    refine ⟨?_, fun h => (h ⟨v, hv⟩).ne' (coord_eq_zero hb hz)⟩
    have h := convexHull_mono (Finset.coe_subset.2 (T.erase_subset v)) hz
    rwa [← hbr, b.convexHull_eq_nonneg_coord] at h

end Canon
