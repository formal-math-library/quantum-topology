/-
Simplices and full subcomplexes.
-/
import Canon.Lemmas.Port.Manifold.PL.Face
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffCochain

/-!
# Simplices and full subcomplexes

A simplex meets a full subcomplex in the simplex of its vertices there, and what is left of it is
convex.

## Main results

* `SimplicialCochain.IsFullIn.mem_convexHull_inter`, `SimplicialCochain.IsFullIn.convex_sdiff`,
  `SimplicialCochain.IsFullIn.notMem_combination`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Port

namespace SimplicialCochain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {S : Set E} {t : Finset E} {x : E}

omit [DecidableEq E] in
/-- A point of a full set in a simplex is in the hull of the vertices there. -/
theorem IsFullIn.mem_convexHull_inter (hS : IsFullIn K S) (ht : t ∈ K.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) (hxS : x ∈ S) : x ∈ convexHull ℝ (↑t ∩ S) := by
  obtain ⟨s, hst, hs, hxs⟩ := exists_mem_openFace hx
  exact convexHull_mono (subset_inter (Finset.coe_subset.2 hst)
    ((hS s (K.down_closed ht hst hs) x hxs).1 hxS)) (openFace_subset_convexHull s hxs)

/-- An inner point of a segment in a simplex is off a full subcomplex with either end. -/
theorem IsFullIn.notMem_combination (hS : IsFullIn K S) (ht : t ∈ K.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) (hxS : x ∉ S) {y : E}
    (hy : y ∈ convexHull ℝ (t : Set E)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∉ S := fun hzS => hxS <| by
  obtain ⟨s, hst, hs, w, hw, hw1, hwx⟩ := exists_mem_openFace hx
  obtain ⟨s', hst', -, w', hw', hw1', hwy⟩ := exists_mem_openFace hy
  have hz : IsInnerPoint (s ∪ s') (a • x + b • y) := by
    refine ⟨fun v => a * (if v ∈ s then w v else 0) + b * (if v ∈ s' then w' v else 0),
      fun v hv => ?_, ?_, ?_⟩
    · dsimp only
      by_cases h : v ∈ s
      · have := mul_pos ha (hw v h)
        by_cases h' : v ∈ s'
        · have := mul_pos hb (hw' v h'); simp [h, h']; linarith
        · simp [h, h']; linarith
      · have h' : v ∈ s' := (Finset.mem_union.1 hv).resolve_left h
        have := mul_pos hb (hw' v h'); simp [h, h']; linarith
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, hw1, hw1', hab]
    · simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
        Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
        hwx, hwy]
  have hss : ↑(s ∪ s') ⊆ S := (hS _ (K.down_closed ht (Finset.union_subset hst hst')
    (hs.mono Finset.subset_union_left)) _ hz).1 hzS
  exact (hS s (K.down_closed ht hst hs) x ⟨w, hw, hw1, hwx⟩).2
    ((Finset.coe_subset.2 Finset.subset_union_left).trans hss)

/-- A simplex without a full subcomplex is convex. -/
theorem IsFullIn.convex_sdiff (hS : IsFullIn K S) (ht : t ∈ K.faces) :
    Convex ℝ (convexHull ℝ (t : Set E) \ S) :=
  convex_iff_forall_pos.2 fun _ hx _ hy _ _ ha hb hab =>
    ⟨convex_convexHull ℝ _ hx.1 hy.1 ha.le hb.le hab,
      hS.notMem_combination ht hx.1 hx.2 hy.1 ha hb hab⟩

end SimplicialCochain
