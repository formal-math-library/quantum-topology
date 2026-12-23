/-
The boundary of a proper submanifold is its part on the boundary of the ambient manifold.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# The boundary of a proper submanifold

Let `S` be a proper `k`-dimensional submanifold of an `n`-manifold `M`, in the sense of
`TopManifold.IsProperSubmanifold`. A submanifold chart of `M` adapted to `S` restricts to a chart
of the subspace `S`: a chart of type (α) gives a chart of `S` with values in `ℝᵏ`
(`HasFlatChartAt.exists_chart_subtype`), and a chart of type (β) gives a chart of `S` with values
in the closed half-space of `ℝᵏ` that sends the point to the bounding hyperplane
(`HasBoundaryChartAt.exists_chart_subtype`). Hence the boundary of `S`, as a manifold of its own,
is the part of `S` on the boundary of `M` (`IsProperSubmanifold.boundary_subtype`): for a
properly embedded surface of a 3-manifold, `∂S = S ∩ ∂M`.
-/

open Set

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- Padding the first `k` coordinates with zeros gives a point of the model plane. -/
theorem coordProj_mem_coordPlane (n k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    coordProj k n v ∈ coordPlane n k := by
  intro j hj
  change (if h : (j : ℕ) < k then v ⟨j, h⟩ else 0) = 0
  rw [dif_neg (not_lt.2 hj)]

/-- Padding with zeros and then taking the first `k` coordinates gives back the vector. -/
theorem coordProj_coordProj_of_le {n k : ℕ} (hk : k ≤ n) (v : EuclideanSpace ℝ (Fin k)) :
    coordProj n k (coordProj k n v) = v := by
  ext i
  have hi : (i : ℕ) < n := lt_of_lt_of_le i.2 hk
  change (if h : (i : ℕ) < n then (coordProj k n v) ⟨i, h⟩ else 0) = v i
  rw [dif_pos hi]
  change (if h : (i : ℕ) < k then v ⟨i, h⟩ else 0) = v i
  rw [dif_pos i.2]

/-- A point of the model plane is recovered from its first `k` coordinates by padding with
zeros. -/
theorem coordProj_coordProj_of_mem {n k : ℕ} (hk : k ≤ n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ coordPlane n k) : coordProj k n (coordProj n k y) = y :=
  injOn_coordProj n k (coordProj_mem_coordPlane n k _) hy (coordProj_coordProj_of_le hk _)

/-- A submanifold chart of type (α) at a point of `S` restricts to a chart of the subspace `S`
with values in `ℝᵏ`: near such a point `S` is locally Euclidean of dimension `k`. -/
theorem HasFlatChartAt.exists_chart_subtype {n k : ℕ} (hk : k ≤ n) {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (hx : x ∈ S) :
    ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin k)), (⟨x, hx⟩ : S) ∈ ψ.source := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  have hplane : ∀ z ∈ S, z ∈ Φ.source → Φ z ∈ coordPlane n k := fun z hz hzs =>
    (mem_iff_of_image_source_inter_eq Φ hΦ hzs).1 hz
  have hV : IsOpen (coordProj k n ⁻¹' Φ.target) :=
    Φ.open_target.preimage (continuous_coordProj k n)
  have hback : ∀ v ∈ coordProj k n ⁻¹' Φ.target,
      Φ.symm (coordProj k n v) ∈ S ∧ Φ.symm (coordProj k n v) ∈ Φ.source := by
    intro v hv
    have hv' : coordProj k n v ∈ Φ.target := hv
    refine ⟨?_, Φ.map_target hv'⟩
    rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hv'), Φ.right_inv hv']
    exact coordProj_mem_coordPlane n k v
  refine ⟨subtypeChartTo (p := fun z : M => z ∈ S) (fun z => coordProj n k (Φ z))
    (fun v => Φ.symm (coordProj k n v)) Φ.source (coordProj k n ⁻¹' Φ.target) ⟨x, hx⟩
    Φ.open_source hV ?_ hback ?_ ?_ ?_ ?_, hxs⟩
  · intro z hz hzs
    change coordProj k n (coordProj n k (Φ z)) ∈ Φ.target
    rw [coordProj_coordProj_of_mem hk (hplane z hz hzs)]
    exact Φ.map_source hzs
  · intro z hz hzs
    rw [coordProj_coordProj_of_mem hk (hplane z hz hzs), Φ.left_inv hzs]
  · intro v hv
    have hv' : coordProj k n v ∈ Φ.target := hv
    change coordProj n k (Φ (Φ.symm (coordProj k n v))) = v
    rw [Φ.right_inv hv', coordProj_coordProj_of_le hk]
  · exact (continuous_coordProj n k).comp_continuousOn (Φ.continuousOn.mono inter_subset_right)
  · exact Φ.continuousOn_symm.comp (continuous_coordProj k n).continuousOn fun v hv => hv

/-- A submanifold chart of type (β) at a point of `S` restricts to a chart of the subspace `S`
with values in the closed half-space of `ℝᵏ` that sends the point to the bounding hyperplane. -/
theorem HasBoundaryChartAt.exists_chart_subtype {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n)
    {S : Set M} {x : M} (h : HasBoundaryChartAt n k S x) (hx : x ∈ S) :
    ∃ ψ : OpenPartialHomeomorph S (EuclideanHalfSpace k),
      (⟨x, hx⟩ : S) ∈ ψ.source ∧ (ψ ⟨x, hx⟩).1 0 = 0 := by
  obtain ⟨-, Φ, hxs, hx0, hΦ⟩ := h
  have hplane : ∀ z ∈ S, z ∈ Φ.source → (Φ z).1 ∈ coordPlane n k := fun z hz hzs =>
    (mem_iff_of_image_source_inter_eq Φ hΦ hzs).1 hz
  -- the point of the half-space of `ℝⁿ` over a point of `ℝᵏ`
  let lift : EuclideanSpace ℝ (Fin k) → EuclideanHalfSpace n := fun v =>
    (modelWithCornersEuclideanHalfSpace n).symm (coordProj k n v)
  have hlift : Continuous lift :=
    (modelWithCornersEuclideanHalfSpace n).continuous_symm.comp (continuous_coordProj k n)
  have hlift_val : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 → (lift v).1 = coordProj k n v := by
    intro v hv
    have hr : coordProj k n v ∈ range (modelWithCornersEuclideanHalfSpace n) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ coordProj k n v 0
      rw [coordProj_zero]
      exact hv
    exact (modelWithCornersEuclideanHalfSpace n).right_inv hr
  have hlift_proj : ∀ y : EuclideanHalfSpace n, y.1 ∈ coordPlane n k →
      lift (coordProj n k y.1) = y := by
    intro y hy
    change (modelWithCornersEuclideanHalfSpace n).symm (coordProj k n (coordProj n k y.1)) = y
    rw [coordProj_coordProj_of_mem hk hy]
    exact (modelWithCornersEuclideanHalfSpace n).left_inv y
  have hV : IsOpen (lift ⁻¹' Φ.target) := Φ.open_target.preimage hlift
  have hback : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 → v ∈ lift ⁻¹' Φ.target →
      Φ.symm (lift v) ∈ S ∧ Φ.symm (lift v) ∈ Φ.source := by
    intro v hv0 hv
    have hv' : lift v ∈ Φ.target := hv
    refine ⟨?_, Φ.map_target hv'⟩
    rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hv'), Φ.right_inv hv']
    change (lift v).1 ∈ coordPlane n k
    rw [hlift_val v hv0]
    exact coordProj_mem_coordPlane n k v
  have hfwd : ∀ z, z ∈ S → z ∈ Φ.source →
      0 ≤ coordProj n k (Φ z).1 0 ∧ coordProj n k (Φ z).1 ∈ lift ⁻¹' Φ.target := by
    intro z hz hzs
    refine ⟨?_, ?_⟩
    · rw [coordProj_zero]
      exact (Φ z).2
    · change lift (coordProj n k (Φ z).1) ∈ Φ.target
      rw [hlift_proj _ (hplane z hz hzs)]
      exact Φ.map_source hzs
  have hgf : ∀ z, z ∈ S → z ∈ Φ.source → Φ.symm (lift (coordProj n k (Φ z).1)) = z := by
    intro z hz hzs
    rw [hlift_proj _ (hplane z hz hzs), Φ.left_inv hzs]
  have hfg : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 → v ∈ lift ⁻¹' Φ.target →
      coordProj n k (Φ (Φ.symm (lift v))).1 = v := by
    intro v hv0 hv
    have hv' : lift v ∈ Φ.target := hv
    rw [Φ.right_inv hv', hlift_val v hv0, coordProj_coordProj_of_le hk]
  have hfc : ContinuousOn (fun z => coordProj n k (Φ z).1) ({z | z ∈ S} ∩ Φ.source) :=
    (continuous_coordProj n k).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (Φ.continuousOn.mono inter_subset_right))
  have hgc : ContinuousOn (fun v => Φ.symm (lift v))
      ({v : EuclideanSpace ℝ (Fin k) | 0 ≤ v 0} ∩ lift ⁻¹' Φ.target) :=
    Φ.continuousOn_symm.comp hlift.continuousOn fun v hv => hv.2
  refine ⟨subtypeChart (p := fun z : M => z ∈ S)
    (q := fun v : EuclideanSpace ℝ (Fin k) => 0 ≤ v 0) (fun z => coordProj n k (Φ z).1)
    (fun v => Φ.symm (lift v)) Φ.source (lift ⁻¹' Φ.target) ⟨x, hx⟩ ⟨0, by simp⟩
    Φ.open_source hV hfwd hback hgf hfg hfc hgc, hxs, ?_⟩
  rw [subtypeChart_apply hxs, coordProj_zero]
  exact hx0

/-- **The boundary of a proper submanifold is its part on the boundary of the ambient
manifold**: for a proper `k`-dimensional submanifold `S` of `M`, a point of `S` is a boundary
point of the space `S`, of dimension `k`, exactly when it is a boundary point of `M`. -/
theorem IsProperSubmanifold.mem_boundary_subtype_iff {n k : ℕ} [NeZero n] [NeZero k] {S : Set M}
    (h : IsProperSubmanifold n k S) (x : S) :
    x ∈ boundary k S ↔ (x : M) ∈ boundary n M := by
  constructor
  · intro hx
    by_contra hb
    obtain ⟨ψ, hψ⟩ := ((h.hasFlatChartAt_iff_notMem_boundary x.2).2 hb).exists_chart_subtype
      h.1 x.2
    exact notMem_boundary_of_mem_source ψ hψ hx
  · intro hb
    obtain ⟨ψ, hψ, h0⟩ := ((h.hasBoundaryChartAt_iff_mem_boundary x.2).2 hb).exists_chart_subtype
      h.1 x.2
    exact ⟨ψ, hψ, h0⟩

/-- The boundary of a proper submanifold, as a space of its own, is the part of it on the
boundary of the ambient manifold. -/
theorem IsProperSubmanifold.boundary_subtype {n k : ℕ} [NeZero n] [NeZero k] {S : Set M}
    (h : IsProperSubmanifold n k S) :
    boundary k S = Subtype.val ⁻¹' boundary n M :=
  Set.ext fun x => h.mem_boundary_subtype_iff x

end TopManifold
