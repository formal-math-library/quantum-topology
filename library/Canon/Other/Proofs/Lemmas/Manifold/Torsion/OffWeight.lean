import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BarycentreRegions
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift

/-!
# The weight off a subcomplex of a subdivision along flags

For a subdivision along flags the weight of the vertices whose flags leave a set of vertices
bounds the coordinates off that set, and is zero exactly on the subcomplex the set spans.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.le_offWeight`
* `Canon.SmoothTriangulation.IsFlagSubdivision.offWeight_pos_iff`
* `Canon.SmoothTriangulation.IsFlagSubdivision.offWeight_eq_zero_iff`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

theorem offWeight_nonneg (D : Finset (Fin T'.numVertices)) (q : M) : 0 ≤ T'.offWeight D q := by
  obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  exact Finset.sum_nonneg fun v _ => hy.1.1 v

/-- Some coordinate is at least the reciprocal of the number of vertices. -/
theorem exists_inv_numVertices_le (T : SmoothTriangulation n M) (q : M) :
    ∃ i, (1 : ℝ) / T.numVertices ≤ (T.homeo.symm q).1 i := by
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T.homeo.symm q).2
  obtain ⟨i, -⟩ := (T.complex.isRelLowerSet_faces ht).1
  by_contra! h
  have h' : ∑ j, (T.homeo.symm q).1 j < ∑ _j : Fin T.numVertices, (1 : ℝ) / T.numVertices :=
    Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ => h j
  rw [hy.1.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.2 (Fin.pos i).ne')] at h'
  exact lt_irrefl _ h'

namespace IsFlagSubdivision

variable (h : T.IsFlagSubdivision T' F) (C : Finset (Fin T.numVertices))
include h

theorem homeo_symm_apply (q : M) (i : Fin T.numVertices) :
    (T.homeo.symm q).1 i = ∑ v, (T'.homeo.symm q).1 v * simplexBarycentre (F v) i := by
  obtain ⟨y, hy, hq⟩ := h.exists_linear (T'.homeo.symm q)
  rw [T'.homeo.apply_symm_apply] at hq
  rw [show T.homeo.symm q = y from T.homeo.injective (by simpa using hq), hy]
  simp

/-- The weight of the flags leaving `C` bounds each coordinate off `C`. -/
theorem le_offWeight (q : M) {i : Fin T.numVertices} (hi : i ∉ C) :
    (T.homeo.symm q).1 i ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q := by
  obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  rw [h.homeo_symm_apply, offWeight, Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : i ∈ F v
  · rw [if_pos fun hC => hi (hC hv)]
    refine mul_le_of_le_one_right (hy.1.1 v) ?_
    have := (simplexBarycentre_mem_closedSimplex (h.nonempty v)).1
    exact this.2 ▸ Finset.single_le_sum (fun j _ => this.1 j) (Finset.mem_univ i)
  · rw [(simplexBarycentre_mem_closedSimplex (h.nonempty v)).2 i hv, mul_zero]
    split_ifs
    exacts [le_rfl, hy.1.1 v]

/-- The weight is positive exactly off the subcomplex that `C` spans. -/
theorem offWeight_pos_iff (q : M) :
    0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q ↔
      ∃ i ∉ C, (T.homeo.symm q).1 i ≠ 0 := by
  obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  constructor
  · intro hpos
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨i, hiv, hiC⟩ := Finset.not_subset.1 (Finset.mem_filter.1 hv).2
    refine ⟨i, hiC, ne_of_gt ?_⟩
    rw [h.homeo_symm_apply]
    refine Finset.sum_pos' (fun w _ => mul_nonneg (hy.1.1 w)
      ((simplexBarycentre_mem_closedSimplex (h.nonempty w)).1.1 i)) ⟨v, Finset.mem_univ v,
      mul_pos ((hy.1.1 v).lt_of_ne' hne) ?_⟩
    simp [simplexBarycentre, hiv, h.nonempty v]
  · rintro ⟨i, hiC, hne⟩
    obtain ⟨t', -, hy'⟩ := mem_iUnion₂.1 (T.homeo.symm q).2
    exact ((hy'.1.1 i).lt_of_ne' hne).trans_le (h.le_offWeight C q hiC)

/-- The weight is zero exactly on the subcomplex that `C` spans. -/
theorem offWeight_eq_zero_iff (q : M) :
    T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 ↔ q ∈ T.simplex C := by
  have hneg := not_congr (h.offWeight_pos_iff C q)
  rw [(offWeight_nonneg _ q).lt_iff_ne', not_not] at hneg
  rw [hneg]
  constructor
  · intro hC
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T.homeo.symm q).2
    exact ⟨T.homeo.symm q, ⟨hy.1, fun i hi => by_contra fun hne => hC ⟨i, hi, hne⟩⟩,
      T.homeo.apply_symm_apply q⟩
  · rintro ⟨x, hx, rfl⟩ ⟨i, hi, hne⟩
    exact hne (by simpa using hx.2 i hi)

end IsFlagSubdivision

end Canon.SmoothTriangulation

end
