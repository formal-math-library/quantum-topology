/-
The weights at the centres of faces are coordinates in the barycentric subdivision.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SecondWeights
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate

/-!
# The weights of the barycentric subdivision

For a point of the simplex `S`, the weight at the centre of a face `c` compares the least weight on
`c` with the largest one on `S \ c`, or with zero.  This is the barycentric coordinate
`Published2.BarycentricSubdivision.coordinate` of the point at the barycentre of `c`, in the
barycentric subdivision of any complex that contains the point.

## Main results

* `Published3.Links.SubdivisionCoordinate.secondWeight_eq_coordinate`: the two agree.
* `Published3.Links.SubdivisionCoordinate.secondWeight_eq_of_subset`: the same for weights that are
  given on `S` only.
* `Published3.Links.SubdivisionCoordinate.secondWeight_const_mul`: multiples of weights, which need
  not have the sum one in the proofs.
-/

namespace Published3.Links.SubdivisionCoordinate

open LowDimensionalTopology.Tower Geometry.SimplicialComplex Published2.BarycentricSubdivision

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {S : Finset V}

/-- **The weight at the centre of a face is the coordinate in the barycentric subdivision**, for
every point `y` of the polyhedron of a complex and every finite set `S` with the vertices at which
`y` has a coordinate that is not zero. -/
theorem secondWeight_eq_coordinate {y : V →₀ ℝ} (hy : y ∈ K.realization.space)
    (hS : y.support ⊆ S) (c : Finset V) : secondWeight S y c = coordinate K y c := by
  obtain ⟨d, hd⟩ := exists_isCoordinates_iff.2 hy
  rw [secondWeight]
  split_ifs with h
  · have h0 := hd.apply_nonneg
    have hle (v : {v // v ∉ c}) : y v ≤ outerBound S y c := by
      by_cases hv : v.1 ∈ S
      · exact le_outerBound hv v.2
      · exact (Finsupp.notMem_support_iff.1 fun h => hv (hS h)).trans_le outerBound_nonneg
    have : Nonempty c := h.to_subtype
    have hinf : c.inf' h y = ⨅ v : c, y v :=
      le_antisymm (le_ciInf fun v => Finset.inf'_le y v.2) ((Finset.le_inf'_iff h y).2 fun b hb =>
        ciInf_le (f := fun v : c => y v) ⟨0, Set.forall_mem_range.2 fun v => h0 v⟩ ⟨b, hb⟩)
    have hsup : outerBound S y c = ⨆ v : {v // v ∉ c}, y v := by
      refine le_antisymm ((Finset.fold_max_le _).2 ⟨Real.iSup_nonneg fun v => h0 v, fun b hb => ?_⟩)
        (Real.iSup_le hle outerBound_nonneg)
      exact le_ciSup (f := fun v : {v // v ∉ c} => y v) ⟨_, Set.forall_mem_range.2 hle⟩
        ⟨b, (Finset.mem_sdiff.1 hb).2⟩
    rw [coordinate_eq_iInf_sub_iSup hy h, hinf, hsup]
  · rw [Finset.not_nonempty_iff_eq_empty.1 h, hd.coordinate_eq, hd.weight_empty]

/-- The weights at the centres of faces are multiplied by the same factor as the weights of the
vertices. -/
theorem secondWeight_const_mul {t : ℝ} (ht : 0 ≤ t) (w : V → ℝ) (c : Finset V) :
    secondWeight S (fun v => t * w v) c = t * secondWeight S w c := by
  rw [secondWeight, secondWeight]
  split_ifs with h
  · have h1 : c.inf' h (fun v => t * w v) = t * c.inf' h w :=
      (Finset.apply_inf'_eq_inf'_comp h (t * ·) fun a b => mul_min_of_nonneg a b ht).symm
    have h2 : outerBound S (fun v => t * w v) c = t * outerBound S w c := by
      have := Finset.fold_hom (op := max) (b := 0) (f := w) (s := S \ c) (m := (t * ·))
        fun a b => mul_max_of_nonneg a b ht
      rwa [mul_zero] at this
    rw [h1, h2, ← mul_sub, mul_left_comm, mul_max_of_nonneg _ _ ht, mul_zero]
  · rw [mul_zero]

/-- For weights `w` that are given on a simplex `S` of a complex only, nonnegative and with sum one,
the weight at the centre of a face is the coordinate of the point with these weights. -/
theorem secondWeight_eq_of_subset {w : V → ℝ} (hw : ∀ v ∈ S, 0 ≤ w v) (h1 : ∑ v ∈ S, w v = 1)
    (hS : S ∈ K.faces) {c : Finset V} (hc : c ⊆ S) :
    secondWeight S w c = coordinate K (∑ v ∈ S, Finsupp.single v (w v)) c := by
  have hy (v : V) : (∑ u ∈ S, Finsupp.single u (w u) : V →₀ ℝ) v = if v ∈ S then w v else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [← secondWeight_eq_coordinate (S := S)]
  · exact secondWeight_congr hc fun v hv => by rw [hy, if_pos hv]
  · refine (mem_space_onFinsupp K _).2 ⟨S, hS, fun v => ?_, ?_, fun v hv => ?_⟩
    · rw [hy]
      split_ifs with hv
      exacts [hw v hv, le_rfl]
    · rw [← h1]
      exact Finset.sum_congr rfl fun v hv => by rw [hy, if_pos hv]
    · rw [hy, if_neg hv]
  · intro v hv
    by_contra h
    exact Finsupp.mem_support_iff.1 hv (by rw [hy, if_neg h])

end Published3.Links.SubdivisionCoordinate
