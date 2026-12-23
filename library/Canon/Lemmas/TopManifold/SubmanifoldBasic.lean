/-
First properties and standard examples of submanifolds of topological manifolds.
-/
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.FlatModels

/-!
# Submanifolds: first properties and the standard examples

Lemmas on the notions of `Canon/TopManifold/Submanifold.lean`:

* invariance of submanifolds and proper submanifolds under homeomorphisms of the ambient space,
  as equivalences (the implications are in `Canon/Lemmas/TopManifold/FlatChart.lean`);
* the model planes, `ℝⁿ`, the closed half-space and the closed unit ball as proper submanifolds;
* the flat `k`-disc in the closed unit ball of `ℝⁿ` and the great `k`-sphere in the unit sphere of
  `ℝⁿ⁺¹` are proper `k`-dimensional submanifolds;
* locally flat knots `f : S¹ → Y` and their images: a set is the image of a knot exactly when it
  is a proper `1`-dimensional submanifold homeomorphic to the circle
  (`isKnotImage_iff_exists_isLocallyFlatKnot`); the standard unknot `greatCircleKnot` of the
  `3`-sphere, with image the great circle `x₂ = x₃ = 0`;
* closed discs and half-planes in `ℝⁿ` are submanifolds with charts of type (γ);
* a proper submanifold of codimension `0` is open and closed, so a closed half-space is not
  proper; a point is not a submanifold of positive dimension; a punctured plane is a submanifold
  that is not proper;
* by invariance of domain, charts of type (β) sit exactly at the points of the boundary
  `TopManifold.boundary n M` of the ambient space (`HasBoundaryChartAt.mem_boundary`,
  `HasFlatChartAt.notMem_boundary`, `IsProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary`),
  and the image of an open subset of `ℝⁿ` under a continuous injective map into an `n`-manifold
  is an open submanifold (`isSubmanifold_image_of_continuousOn_of_injOn`);
* a set that is locally Euclidean of dimension `k` at a point has no chart of type (β) or (γ) of
  dimension `k` there (`not_hasBoundaryChartAt_of_chart`,
  `not_hasInteriorBoundaryChartAt_of_chart`); so the images of locally flat knots only have
  charts of type (α), miss the boundary of the ambient space, and are the submanifolds of
  dimension one homeomorphic to the circle (`isKnotImage_iff_isSubmanifold`);
* if a set homeomorphic to the closed unit disc has a chart of type (α), respectively (β), of
  dimension two at a point, this point corresponds to a point of the open disc, respectively of
  the unit circle (`norm_lt_one_of_hasFlatChartAt`, `norm_eq_one_of_hasBoundaryChartAt`); so a
  closed disc in `ℝ⁴` is not a proper submanifold (`not_isProperSubmanifold_closedDisc`);
* at a point of a submanifold `S` of dimension `k` with a chart of type (α), the ambient
  `(k + m)`-manifold contains an embedded bidisc `Dᵏ × Dᵐ` centred at the point that meets `S`
  exactly in `Dᵏ × {0}` and misses the boundary (`HasFlatChartAt.exists_isEmbedding_bidisc`); at
  a point with a chart of type (β) it contains an embedded half bidisc that meets `S` in its core
  and the boundary in a face (`HasBoundaryChartAt.exists_isEmbedding_halfBidisc`).
-/

open Set Metric

namespace TopManifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-! ### The model planes -/

/-- The model `n`-plane of `ℝⁿ` is the whole space. -/
theorem coordPlane_self (n : ℕ) : coordPlane n n = univ := by
  ext y
  simp only [coordPlane, mem_ofPred_eq, mem_univ, iff_true]
  intro i hi
  exact absurd i.2 (not_lt.2 hi)

/-- The model `0`-plane of `ℝⁿ` is the origin. -/
theorem coordPlane_zero (n : ℕ) : coordPlane n 0 = {0} := by
  ext y
  simp only [coordPlane, mem_ofPred_eq, mem_singleton_iff, Nat.zero_le, forall_const]
  constructor
  · intro h
    ext i
    simpa using h i
  · rintro rfl i
    simp

/-- The model planes increase with the dimension. -/
theorem coordPlane_mono (n : ℕ) {k l : ℕ} (h : k ≤ l) : coordPlane n k ⊆ coordPlane n l :=
  fun _ hy i hi => hy i (h.trans hi)

/-- The model planes are closed. -/
theorem isClosed_coordPlane (n k : ℕ) : IsClosed (coordPlane n k) := by
  have : coordPlane n k = ⋂ i : Fin n, ⋂ (_ : k ≤ (i : ℕ)),
      {y : EuclideanSpace ℝ (Fin n) | y i = 0} := by
    ext y; simp [coordPlane]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_eq (by fun_prop) continuous_const

/-! ### Invariance under homeomorphisms of the ambient space -/

/-- Charts of type (β) are carried along homeomorphisms of the ambient space. -/
theorem HasBoundaryChartAt.image_homeomorph {n k : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) (e : M ≃ₜ M') : HasBoundaryChartAt n k (e '' S) (e x) := by
  apply HasBoundaryChartAt.of_isOpenEmbedding e.isOpenEmbedding
  rwa [e.injective.preimage_image]

/-- Charts of type (γ) are carried along homeomorphisms of the ambient space. -/
theorem HasInteriorBoundaryChartAt.image_homeomorph {n k : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt n k S x) (e : M ≃ₜ M') :
    HasInteriorBoundaryChartAt n k (e '' S) (e x) := by
  apply HasInteriorBoundaryChartAt.of_isOpenEmbedding e.isOpenEmbedding
  rwa [e.injective.preimage_image]

/-- Being a submanifold of a given dimension is invariant under homeomorphisms of the ambient
space. -/
theorem isSubmanifold_image_homeomorph (e : M ≃ₜ M') {n k : ℕ} {S : Set M} :
    IsSubmanifold n k (e '' S) ↔ IsSubmanifold n k S := by
  refine ⟨fun hS => ?_, fun hS => hS.image_homeomorph e⟩
  have := hS.image_homeomorph e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- Being a proper submanifold of a given dimension is invariant under homeomorphisms of the
ambient space. -/
theorem isProperSubmanifold_image_homeomorph (e : M ≃ₜ M') {n k : ℕ} [NeZero n] {S : Set M} :
    IsProperSubmanifold n k (e '' S) ↔ IsProperSubmanifold n k S := by
  refine ⟨fun hS => ?_, fun hS => hS.image_homeomorph e⟩
  have := hS.image_homeomorph e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- A proper submanifold is a submanifold. -/
theorem IsProperSubmanifold.isSubmanifold {n k : ℕ} [NeZero n] {S : Set M}
    (hS : IsProperSubmanifold n k S) (hM : IsTopologicalManifold n M) : IsSubmanifold n k S :=
  ⟨hM, hS.1, fun x hx => (hS.2.2 x hx).elim Or.inl (fun h => Or.inr ⟨inferInstance, Or.inl h⟩)⟩

/-- Euclidean space `ℝⁿ` is an `n`-dimensional manifold. -/
theorem isTopologicalManifold_euclideanSpace {n : ℕ} :
    IsTopologicalManifold n (EuclideanSpace ℝ (Fin n)) :=
  ⟨inferInstance, inferInstance, fun x => Or.inl ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩⟩

/-- The empty set is a proper submanifold of every dimension `k ≤ n`. -/
theorem isProperSubmanifold_empty {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k (∅ : Set M) :=
  ⟨hk, isClosed_empty, fun _ hx => absurd hx (notMem_empty _)⟩

/-! ### Model examples -/

/-- The model `k`-plane is a proper `k`-dimensional submanifold of `ℝⁿ`. -/
theorem isProperSubmanifold_coordPlane {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k (coordPlane n k) := by
  refine ⟨hk, isClosed_coordPlane n k,
    fun x _ => Or.inl ⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩⟩
  simp

/-- `ℝⁿ` is a proper `n`-dimensional submanifold of itself. -/
theorem isProperSubmanifold_univ_euclideanSpace (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  have h := isProperSubmanifold_coordPlane (le_refl n)
  rwa [coordPlane_self] at h

/-- The closed half-space is a proper `n`-dimensional submanifold of itself. -/
theorem isProperSubmanifold_univ_euclideanHalfSpace (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (EuclideanHalfSpace n)) := by
  refine ⟨le_refl n, isClosed_univ, fun x _ => ?_⟩
  by_cases hx : x.1 0 = 0
  · refine Or.inr ⟨Nat.pos_of_ne_zero (NeZero.ne n), OpenPartialHomeomorph.refl _, mem_univ _,
      hx, ?_⟩
    simp [coordPlane_self]
  · have hpos : 0 < x.1 0 := lt_of_le_of_ne x.2 (Ne.symm hx)
    refine Or.inl ⟨halfSpaceInteriorChart n, hpos, ?_⟩
    rw [coordPlane_self, inter_univ, inter_univ]
    exact (halfSpaceInteriorChart n).image_source_eq_target

/-! ### Flat discs in the closed unit ball -/

/-- The flat `k`-disc, cut out of the closed unit ball of `ℝⁿ` by the vanishing of the coordinates
of index `≥ k`, is a proper `k`-dimensional submanifold of the ball. -/
theorem isProperSubmanifold_flatDisc {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ∀ j : Fin n, k ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin n)) j = 0} := by
  refine ⟨hk, ?_, fun x hx => ?_⟩
  · have : {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
        ∀ j : Fin n, k ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin n)) j = 0} =
        ⋂ j : Fin n, ⋂ (_ : k ≤ (j : ℕ)),
          {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (x : EuclideanSpace ℝ (Fin n)) j = 0} := by
      ext y; simp
    rw [this]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · by_cases hlt : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1
    · refine Or.inl ⟨closedBallInteriorChart n, ?_, ?_⟩
      · rw [closedBallInteriorChart_source]
        exact hlt
      · exact image_source_inter_eq_of_mem_iff _ _ _ (fun y _ => Iff.rfl)
    · have h1 : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 x.2) (not_lt.1 hlt)
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exfalso
          have hx0 : (x : EuclideanSpace ℝ (Fin n)) = 0 := by
            ext j
            exact hx j (by omega)
          rw [hx0] at h1
          simp at h1
        · exact h0
      obtain ⟨Φ, hxs, hx0, hΦ⟩ := exists_closedBall_halfSpaceChart x h1
      refine Or.inr ⟨hk0, Φ, hxs, hx0, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
      refine forall₂_congr fun j hj => (hΦ y hy j ?_).symm
      intro h0
      rw [h0] at hj
      simp at hj
      omega

/-- The flat `2`-disc `x₂ = x₃ = 0` is a proper `2`-dimensional submanifold of the closed unit
ball of `ℝ⁴`. -/
theorem isProperSubmanifold_flatDisc_four_two :
    IsProperSubmanifold 4 2 {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  have h := isProperSubmanifold_flatDisc (n := 4) (k := 2) (by norm_num)
  have : {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
      {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∀ j : Fin 4, 2 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin 4)) j = 0} := by
    ext x
    simp [Fin.forall_fin_succ]
  rw [this]
  exact h

/-- The closed unit ball of `ℝⁿ` is a proper `n`-dimensional submanifold of itself. -/
theorem isProperSubmanifold_univ_closedBall (n : ℕ) [NeZero n] :
    IsProperSubmanifold n n (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have h := isProperSubmanifold_flatDisc (n := n) (k := n) (le_refl n)
  have : {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ∀ j : Fin n, n ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin n)) j = 0} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro j hj
    exact absurd j.2 (not_lt.2 hj)
  rwa [this] at h

/-! ### Submanifolds with boundary in the interior of the ambient manifold -/

/-- The closed flat `k`-disc, cut out of the closed unit ball of `ℝⁿ` by the model `k`-plane, is a
`k`-dimensional submanifold of `ℝⁿ`: its boundary points have charts of type (γ). -/
theorem isSubmanifold_closedDisc {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsSubmanifold n k {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane n k} := by
  refine ⟨isTopologicalManifold_euclideanSpace, hk, fun x hx => ?_⟩
  by_cases hlt : ‖x‖ < 1
  · refine Or.inl ⟨OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball, ?_, ?_⟩
    · simpa using hlt
    · refine image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)
      have hy' : ‖y‖ < 1 := by simpa using hy
      exact ⟨fun h => h.2, fun h => ⟨le_of_lt hy', h⟩⟩
  · have h1 : ‖x‖ = 1 := le_antisymm hx.1 (not_lt.1 hlt)
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        have hx0 : x = 0 := by
          ext j
          exact hx.2 j (by omega)
        rw [hx0] at h1
        simp at h1
      · exact h0
    obtain ⟨Φ, hxs, hx0, hΦ⟩ := exists_euclideanSpace_ballChart x h1
    refine Or.inr ⟨inferInstance, Or.inr ⟨hk0, Φ, hxs, hx0,
      image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩⟩
    have hj : ∀ j : Fin n, k ≤ (j : ℕ) → j ≠ 0 := by
      intro j hj h0
      rw [h0] at hj
      simp at hj
      omega
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨fun j hjk => ((hΦ y hy).2 j (hj j hjk)).2 (hy2 j hjk), ((hΦ y hy).1).2 hy1⟩
    · rintro ⟨hy2, hy1⟩
      exact ⟨((hΦ y hy).1).1 hy1, fun j hjk => ((hΦ y hy).2 j (hj j hjk)).1 (hy2 j hjk)⟩

/-- The model half-plane, cut out of the model `k`-plane of `ℝⁿ` by `0 ≤ y₀`, is a
`k`-dimensional submanifold of `ℝⁿ`: its edge points have charts of type (γ). -/
theorem isSubmanifold_halfPlane {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : k ≤ n) :
    IsSubmanifold n k {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0} := by
  refine ⟨isTopologicalManifold_euclideanSpace, hk, fun x hx => ?_⟩
  by_cases h0 : x 0 = 0
  · refine Or.inr ⟨inferInstance, Or.inr ⟨hk0, OpenPartialHomeomorph.refl _, mem_univ _, h0, ?_⟩⟩
    simp
  · have hpos : 0 < x 0 := lt_of_le_of_ne hx.2 (Ne.symm h0)
    refine Or.inl ⟨OpenPartialHomeomorph.ofSet {y : EuclideanSpace ℝ (Fin n) | 0 < y 0}
      (isOpen_lt continuous_const (by fun_prop)), hpos, ?_⟩
    refine image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)
    have hy' : 0 < y 0 := hy
    exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hy'⟩⟩

/-- The closed half-space `0 ≤ y₀` is an `n`-dimensional submanifold of `ℝⁿ`. -/
theorem isSubmanifold_halfSpace (n : ℕ) [NeZero n] :
    IsSubmanifold n n {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by
  have h := isSubmanifold_halfPlane (n := n) (k := n) (Nat.pos_of_ne_zero (NeZero.ne n))
    (le_refl n)
  simpa [coordPlane_self] using h

/-! ### Restriction to open subsets -/

/-- A chart of type (α) for `S` at a point of an open set `W` is a chart of type (α) for
`S ∩ W`. -/
theorem HasFlatChartAt.inter_isOpen {n k : ℕ} {S W : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (hW : IsOpen W) (hx : x ∈ W) : HasFlatChartAt n k (S ∩ W) x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine ⟨Φ.restrOpen W hW, ⟨hxs, hx⟩, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hy' : y ∈ Φ.source ∧ y ∈ W := hy
  change y ∈ S ∩ W ↔ Φ y ∈ coordPlane n k
  rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hy'.2⟩⟩

/-- A chart of type (β) for `S` at a point of an open set `W` is a chart of type (β) for
`S ∩ W`. -/
theorem HasBoundaryChartAt.inter_isOpen {n k : ℕ} [NeZero n] {S W : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) (hW : IsOpen W) (hx : x ∈ W) :
    HasBoundaryChartAt n k (S ∩ W) x := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  refine ⟨hk, Φ.restrOpen W hW, ⟨hxs, hx⟩, hx0,
    image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hy' : y ∈ Φ.source ∧ y ∈ W := hy
  change y ∈ S ∩ W ↔ Φ y ∈ {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n k}
  rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hy'.2⟩⟩

/-- A chart of type (γ) for `S` at a point of an open set `W` is a chart of type (γ) for
`S ∩ W`. -/
theorem HasInteriorBoundaryChartAt.inter_isOpen {n k : ℕ} [NeZero n] {S W : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt n k S x) (hW : IsOpen W) (hx : x ∈ W) :
    HasInteriorBoundaryChartAt n k (S ∩ W) x := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  refine ⟨hk, Φ.restrOpen W hW, ⟨hxs, hx⟩, hx0,
    image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
  have hy' : y ∈ Φ.source ∧ y ∈ W := hy
  change y ∈ S ∩ W ↔ Φ y ∈ {y : EuclideanSpace ℝ (Fin n) | y ∈ coordPlane n k ∧ 0 ≤ y 0}
  rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hy'.2⟩⟩

/-- The part of a submanifold inside an open subset of the ambient space is a submanifold. -/
theorem IsSubmanifold.inter_isOpen {n k : ℕ} {S W : Set M}
    (h : IsSubmanifold n k S) (hW : IsOpen W) : IsSubmanifold n k (S ∩ W) := by
  refine ⟨h.1, h.2.1, fun x hx => ?_⟩
  rcases h.2.2 x hx.1 with h1 | ⟨hn, h1 | h1⟩
  · exact Or.inl (h1.inter_isOpen hW hx.2)
  · exact Or.inr ⟨hn, Or.inl (h1.inter_isOpen hW hx.2)⟩
  · exact Or.inr ⟨hn, Or.inr (h1.inter_isOpen hW hx.2)⟩

/-! ### Codimension zero, points, non-closed sets -/

/-- A proper submanifold of codimension `0` is an open subset of the ambient space. -/
theorem IsProperSubmanifold.isOpen_of_codim_zero {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) : IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases h.2.2 x hx with ⟨Φ, hxs, hΦ⟩ | ⟨-, Φ, hxs, -, hΦ⟩
  · refine Filter.mem_of_superset (Φ.open_source.mem_nhds hxs) (fun y hy => ?_)
    rw [mem_iff_of_image_source_inter_eq Φ hΦ hy, coordPlane_self]
    exact mem_univ _
  · refine Filter.mem_of_superset (Φ.open_source.mem_nhds hxs) (fun y hy => ?_)
    rw [mem_iff_of_image_source_inter_eq Φ hΦ hy, coordPlane_self]
    exact mem_univ _

/-- A proper submanifold of codimension `0` is both open and closed. -/
theorem IsProperSubmanifold.isClopen_of_codim_zero {n : ℕ} [NeZero n] {S : Set M}
    (h : IsProperSubmanifold n n S) : IsClopen S :=
  ⟨h.2.1, h.isOpen_of_codim_zero⟩

/-- The closed half-space `0 ≤ y₀` is not a proper submanifold of `ℝⁿ`: its boundary points only
have charts of type (γ). -/
theorem not_isProperSubmanifold_halfSpace (n : ℕ) [NeZero n] :
    ¬ IsProperSubmanifold n n {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by
  intro h
  rcases isClopen_iff.1 h.isClopen_of_codim_zero with h0 | h1
  · have : (0 : EuclideanSpace ℝ (Fin n)) ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by simp
    rw [h0] at this
    exact this
  · have : -basisZero n ∈ {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} := by
      rw [h1]; exact mem_univ _
    have h2 : (0 : ℝ) ≤ (-basisZero n) 0 := this
    simp [basisZero] at h2
    linarith

/-- A point is not a submanifold of positive dimension. -/
theorem not_isSubmanifold_singleton {n k : ℕ} [NeZero n] (hk : 0 < k) (x : M) :
    ¬ IsSubmanifold n k ({x} : Set M) := by
  intro h
  have hplane : ∀ (y : EuclideanSpace ℝ (Fin n)) (ε : ℝ), y ∈ coordPlane n k →
      y + ε • basisZero n ∈ coordPlane n k := by
    intro y ε hy i hi
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
      omega
    simp [hy i hi, basisZero_of_ne hi0]
  have hne : ∀ (y : EuclideanSpace ℝ (Fin n)) (ε : ℝ), 0 < ε → y + ε • basisZero n ≠ y := by
    intro y ε hε h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h0
    simp [basisZero_zero] at this
    linarith
  have hnear : ∀ (O : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n)), IsOpen O →
      y ∈ O → ∃ ε : ℝ, 0 < ε ∧ y + ε • basisZero n ∈ O := by
    intro O y hO hy
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO y hy
    refine ⟨δ / 2, by positivity, hball ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_basisZero, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  rcases h.2.2 x rfl with ⟨Φ, hxs, hΦ⟩ |
    ⟨_, ⟨-, Φ, hxs, hx0, hΦ⟩ | ⟨-, Φ, hxs, hx0, hΦ⟩⟩
  · have hxP : Φ x ∈ coordPlane n k := (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 rfl
    obtain ⟨ε, hε, hz⟩ := hnear _ _ Φ.open_target (Φ.map_source hxs)
    have hw : Φ.symm (Φ x + ε • basisZero n) ∈ ({x} : Set M) := by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hz), Φ.right_inv hz]
      exact hplane _ _ hxP
    have : Φ x + ε • basisZero n = Φ x := by
      rw [← Φ.right_inv hz, mem_singleton_iff.1 hw]
    exact hne _ _ hε this
  · have hxP : (Φ x).1 ∈ coordPlane n k := (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 rfl
    obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 Φ.open_target
    have hxO : (Φ x).1 ∈ O := by
      have : Φ x ∈ Subtype.val ⁻¹' O := hOt ▸ Φ.map_source hxs
      exact this
    obtain ⟨ε, hε, hz⟩ := hnear O _ hO hxO
    have hz0 : 0 ≤ ((Φ x).1 + ε • basisZero n) 0 := by
      simp [hx0, basisZero_zero]
      exact le_of_lt hε
    have hzt : (⟨(Φ x).1 + ε • basisZero n, hz0⟩ : EuclideanHalfSpace n) ∈ Φ.target := by
      rw [← hOt]
      exact hz
    have hw : Φ.symm ⟨(Φ x).1 + ε • basisZero n, hz0⟩ ∈ ({x} : Set M) := by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hzt), Φ.right_inv hzt]
      exact hplane _ _ hxP
    have : (Φ x).1 + ε • basisZero n = (Φ x).1 := by
      have h1 := Φ.right_inv hzt
      rw [mem_singleton_iff.1 hw] at h1
      exact (congrArg Subtype.val h1).symm
    exact hne _ _ hε this
  · have hxP : Φ x ∈ coordPlane n k :=
      ((mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 rfl).1
    obtain ⟨ε, hε, hz⟩ := hnear _ _ Φ.open_target (Φ.map_source hxs)
    have hw : Φ.symm (Φ x + ε • basisZero n) ∈ ({x} : Set M) := by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hz), Φ.right_inv hz]
      refine ⟨hplane _ _ hxP, ?_⟩
      simp [hx0, basisZero_zero]
      exact le_of_lt hε
    have : Φ x + ε • basisZero n = Φ x := by
      rw [← Φ.right_inv hz, mem_singleton_iff.1 hw]
    exact hne _ _ hε this

/-- The punctured model plane is a submanifold of `ℝⁿ`. -/
theorem isSubmanifold_coordPlane_diff_singleton {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsSubmanifold n k (coordPlane n k \ {0}) := by
  have h := ((isProperSubmanifold_coordPlane hk).isSubmanifold
    isTopologicalManifold_euclideanSpace).inter_isOpen
    (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))
  exact h

/-- The punctured model plane is not closed, hence not a proper submanifold of `ℝⁿ`. -/
theorem not_isProperSubmanifold_coordPlane_diff_singleton {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ¬ IsProperSubmanifold n k (coordPlane n k \ {0}) := by
  intro h
  have hcont : Continuous fun t : ℝ => t • basisZero n := by fun_prop
  have hpre : (fun t : ℝ => t • basisZero n) ⁻¹' (coordPlane n k \ {0}) = {0}ᶜ := by
    ext t
    simp only [mem_preimage, mem_sdiff, mem_singleton_iff, mem_compl_iff, smul_eq_zero]
    constructor
    · rintro ⟨-, h2⟩ h3
      exact h2 (Or.inl h3)
    · intro ht
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi0 : i ≠ 0 := by
          intro h0
          rw [h0] at hi
          simp at hi
          omega
        simp [basisZero_of_ne hi0]
      · rintro (h3 | h3)
        · exact ht h3
        · have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h3
          simp [basisZero_zero] at this
  have hclosed : IsClosed ({0}ᶜ : Set ℝ) := hpre ▸ h.2.1.preimage hcont
  exact not_isOpen_singleton (0 : ℝ) (by simpa using hclosed.isOpen_compl)

/-! ### Great spheres in the unit sphere -/

/-- The great `k`-sphere, cut out of the unit sphere of `ℝⁿ⁺¹` by the vanishing of the coordinates
of index `> k`, is a proper `k`-dimensional submanifold of the sphere. -/
theorem isProperSubmanifold_greatSphere {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProperSubmanifold n k {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      ∀ j : Fin (n + 1), k + 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0} := by
  refine ⟨hk, ?_, fun x _ => ?_⟩
  · have : {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        ∀ j : Fin (n + 1), k + 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0} =
        ⋂ j : Fin (n + 1), ⋂ (_ : k + 1 ≤ (j : ℕ)),
          {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
            (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0} := by
      ext y; simp
    rw [this]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · obtain ⟨Φ, hxs, hΦ⟩ := exists_sphere_euclideanChart x
    refine Or.inl ⟨Φ, hxs, image_source_inter_eq_of_mem_iff _ _ _ (fun y hy => ?_)⟩
    constructor
    · intro hyS i hi
      exact (hΦ y hy i).2 (hyS i.succ (by simpa using hi))
    · intro hyP j
      refine Fin.cases ?_ (fun i => ?_) j
      · intro h0
        simp at h0
      · intro hi
        exact (hΦ y hy i).1 (hyP i (by simpa using hi))

/-- The great circle `x₂ = x₃ = 0` is a proper `1`-dimensional submanifold of the unit sphere of
`ℝ⁴`. -/
theorem isProperSubmanifold_greatCircle :
    IsProperSubmanifold 3 1 {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  have h := isProperSubmanifold_greatSphere (n := 3) (k := 1) (by norm_num)
  have : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 |
        ∀ j : Fin (3 + 1), 1 + 1 ≤ (j : ℕ) → (x : EuclideanSpace ℝ (Fin (3 + 1))) j = 0} := by
    ext x
    simp [Fin.forall_fin_succ]
  rw [this]
  exact h

/-! ### Locally flat knots and their images -/

/-- `K` is the image of a knot of `Y`: a proper `1`-dimensional submanifold of `Y` that is
homeomorphic to the unit circle of `ℝ²`.  These are the images of the locally flat knots
`f : S¹ → Y` in the sense of `TopManifold.IsLocallyFlatKnot`
(`isKnotImage_iff_exists_isLocallyFlatKnot`). -/
def IsKnotImage {Y : Type*} [TopologicalSpace Y] (K : Set Y) : Prop :=
  IsProperSubmanifold 3 1 K ∧ Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- A locally flat knot is a continuous map. -/
theorem IsLocallyFlatKnot.continuous {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : Continuous f :=
  h.1.continuous

/-- A locally flat knot is an injective map. -/
theorem IsLocallyFlatKnot.injective {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : Function.Injective f :=
  h.1.injective

/-- The image of a locally flat knot is a proper `1`-dimensional submanifold homeomorphic to the
circle. -/
theorem IsLocallyFlatKnot.isKnotImage_range {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f) : IsKnotImage (range f) :=
  ⟨h.2, ⟨h.1.toHomeomorph.symm⟩⟩

/-- The range of the map made from a homeomorphism of the circle onto `K` is `K`. -/
theorem range_coe_homeomorph {K : Set M} (e : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ K) :
    range (fun p => (e p : M)) = K := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact (e p).2
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, by simp⟩

/-- A homeomorphism from the circle onto a proper `1`-dimensional submanifold, followed by the
inclusion, is a locally flat knot. -/
theorem isLocallyFlatKnot_of_homeomorph {K : Set M} (hK : IsProperSubmanifold 3 1 K)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ K) :
    IsLocallyFlatKnot fun p => (e p : M) := by
  refine ⟨Topology.IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
  rw [range_coe_homeomorph e]
  exact hK

/-- A set is the image of a locally flat knot if and only if it is a proper `1`-dimensional
submanifold homeomorphic to the circle. -/
theorem isKnotImage_iff_exists_isLocallyFlatKnot {K : Set M} :
    IsKnotImage K ↔
      ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M, IsLocallyFlatKnot f ∧ range f = K := by
  constructor
  · rintro ⟨hK, ⟨e⟩⟩
    exact ⟨_, isLocallyFlatKnot_of_homeomorph hK e.symm, range_coe_homeomorph e.symm⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf.isKnotImage_range

/-- A locally flat knot, reparametrized by a homeomorphism of the circle, is a locally flat
knot. -/
theorem IsLocallyFlatKnot.comp_homeomorph {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (h : IsLocallyFlatKnot f)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsLocallyFlatKnot (f ∘ φ) := by
  refine ⟨h.1.comp φ.isEmbedding, ?_⟩
  rw [range_comp, φ.surjective.range_eq, image_univ]
  exact h.2

/-- Being a locally flat knot does not depend on the parametrization of the circle. -/
theorem isLocallyFlatKnot_comp_homeomorph {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsLocallyFlatKnot (f ∘ φ) ↔ IsLocallyFlatKnot f := by
  refine ⟨fun h => ?_, fun h => h.comp_homeomorph φ⟩
  have := h.comp_homeomorph φ.symm
  rwa [Function.comp_assoc, φ.self_comp_symm, Function.comp_id] at this

/-- A locally flat knot, followed by a homeomorphism of ambient spaces, is a locally flat knot,
and conversely. -/
theorem isLocallyFlatKnot_homeomorph_comp (e : M ≃ₜ M')
    {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} :
    IsLocallyFlatKnot (e ∘ f) ↔ IsLocallyFlatKnot f := by
  unfold IsLocallyFlatKnot
  rw [range_comp, isProperSubmanifold_image_homeomorph e]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => e.isEmbedding.comp h⟩
  have := e.symm.isEmbedding.comp h
  rwa [← Function.comp_assoc, e.symm_comp_self, Function.id_comp] at this

/-- The great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴` is the image of a locally flat
knot. -/
theorem isKnotImage_greatCircle :
    IsKnotImage {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  ⟨isProperSubmanifold_greatCircle, ⟨greatCircleHomeomorph⟩⟩

/-- The standard unknot of the `3`-sphere: the map `(a, b) ↦ (a, b, 0, 0)` from the unit circle
of `ℝ²` to the unit sphere of `ℝ⁴`. -/
noncomputable def greatCircleKnot (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (greatCircleHomeomorph.symm p).1

/-- The standard unknot is `(a, b) ↦ (a, b, 0, 0)`. -/
theorem coe_greatCircleKnot (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (greatCircleKnot p : EuclideanSpace ℝ (Fin 4)) = planeIncl p :=
  rfl

/-- The standard unknot is a locally flat knot. -/
theorem isLocallyFlatKnot_greatCircleKnot : IsLocallyFlatKnot greatCircleKnot :=
  isLocallyFlatKnot_of_homeomorph isProperSubmanifold_greatCircle greatCircleHomeomorph.symm

/-- The image of the standard unknot is the great circle `x₂ = x₃ = 0`. -/
theorem range_greatCircleKnot :
    range greatCircleKnot = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  range_coe_homeomorph greatCircleHomeomorph.symm

/-- The image of a locally flat knot is a compact subset. -/
theorem IsKnotImage.isCompact {K : Set M} (h : IsKnotImage K) : IsCompact K := by
  obtain ⟨e⟩ := h.2
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace K := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The image of a locally flat knot is a closed subset. -/
theorem IsKnotImage.isClosed {K : Set M} (h : IsKnotImage K) : IsClosed K :=
  h.1.2.1

/-- The image of a locally flat knot is not empty. -/
theorem IsKnotImage.nonempty {K : Set M} (h : IsKnotImage K) : K.Nonempty := by
  obtain ⟨e⟩ := h.2
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  exact ⟨(e.symm ⟨_, hp⟩ : K), (e.symm ⟨_, hp⟩).2⟩

/-- The image of a locally flat knot under a homeomorphism of ambient spaces is a locally flat
knot. -/
theorem IsKnotImage.image_homeomorph {K : Set M} (h : IsKnotImage K) (e : M ≃ₜ M') :
    IsKnotImage (e '' K) := by
  obtain ⟨f⟩ := h.2
  exact ⟨h.1.image_homeomorph e, ⟨(e.image K).symm.trans f⟩⟩

/-- Being the image of a locally flat knot is invariant under homeomorphisms of the ambient
space. -/
theorem isKnotImage_image_homeomorph (e : M ≃ₜ M') {K : Set M} :
    IsKnotImage (e '' K) ↔ IsKnotImage K := by
  refine ⟨fun h => ?_, fun h => h.image_homeomorph e⟩
  have := h.image_homeomorph e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-- The empty set is not the image of a locally flat knot. -/
theorem not_isKnotImage_empty : ¬ IsKnotImage (∅ : Set M) :=
  fun h => h.nonempty.ne_empty rfl

/-- A model plane of positive dimension is not compact. -/
theorem not_isCompact_coordPlane {n k : ℕ} [NeZero n] (hk : 0 < k) :
    ¬ IsCompact (coordPlane n k) := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.exists_norm_le
  have hmem : (|R| + 1) • basisZero n ∈ coordPlane n k := by
    intro i hi
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
      omega
    simp [basisZero_of_ne hi0]
  have := hR _ hmem
  rw [norm_smul, norm_basisZero, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
  linarith [le_abs_self R]

/-- A straight line of `ℝ³` is not the image of a locally flat knot: it is not compact. -/
theorem not_isKnotImage_coordPlane : ¬ IsKnotImage (coordPlane 3 1) :=
  fun h => not_isCompact_coordPlane one_pos h.isCompact

/-! ### The plane `x₂ = x₃ = 0` of `ℝ⁴` -/

/-- The model plane `coordPlane 4 2` is the plane `x₂ = x₃ = 0` of `ℝ⁴`. -/
theorem mem_coordPlane_four_two_iff (y : EuclideanSpace ℝ (Fin 4)) :
    y ∈ coordPlane 4 2 ↔ y 2 = 0 ∧ y 3 = 0 := by
  change (∀ i : Fin 4, 2 ≤ (i : ℕ) → y i = 0) ↔ _
  simp [Fin.forall_fin_succ]

/-- The inclusion of `ℝ²` in `ℝ⁴` takes its values in the model plane. -/
theorem planeIncl_mem_coordPlane (w : EuclideanSpace ℝ (Fin 2)) : planeIncl w ∈ coordPlane 4 2 :=
  (mem_coordPlane_four_two_iff _).2 ⟨planeIncl_two w, planeIncl_three w⟩

/-- On the model plane the inclusion of `ℝ²` undoes the projection to `ℝ²`. -/
theorem planeIncl_planeProj_of_mem {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ coordPlane 4 2) :
    planeIncl (planeProj y) = y :=
  planeIncl_planeProj ((mem_coordPlane_four_two_iff y).1 hy).1
    ((mem_coordPlane_four_two_iff y).1 hy).2

/-- The cone on the great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴`, formed by the segments
from the origin to its points, is the flat disc `x₂ = x₃ = 0` in the closed unit ball. -/
theorem cone_greatCircle_eq :
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ q : EuclideanSpace ℝ (Fin 4),
      (‖q‖ = 1 ∧ q 2 = 0 ∧ q 3 = 0) ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
        (p : EuclideanSpace ℝ (Fin 4)) = r • q} =
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  ext p
  constructor
  · rintro ⟨q, ⟨-, h2, h3⟩, r, -, -, hp⟩
    change (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (p : EuclideanSpace ℝ (Fin 4)) 3 = 0
    rw [hp]
    simp [h2, h3]
  · rintro ⟨h2, h3⟩
    by_cases hp : (p : EuclideanSpace ℝ (Fin 4)) = 0
    · refine ⟨basisZero 4, ⟨norm_basisZero, ?_, ?_⟩, 0, le_rfl, zero_le_one, ?_⟩
      · exact basisZero_of_ne (by decide)
      · exact basisZero_of_ne (by decide)
      · rw [hp, zero_smul]
    · have hn : ‖(p : EuclideanSpace ℝ (Fin 4))‖ ≠ 0 := norm_ne_zero_iff.2 hp
      refine ⟨‖(p : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (p : EuclideanSpace ℝ (Fin 4)),
        ⟨?_, ?_, ?_⟩, ‖(p : EuclideanSpace ℝ (Fin 4))‖, norm_nonneg _,
        mem_closedBall_zero_iff.1 p.2, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · simp [h2]
      · simp [h3]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

section Boundary

variable {n : ℕ} [NeZero n]

/-! ### Submanifold charts and the boundary of the ambient manifold -/

/-- At a point in the domain of a chart into `ℝⁿ` there is no submanifold chart of type (β). -/
theorem not_hasBoundaryChartAt_of_mem_source
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {x : M} (hx : x ∈ Φ.source)
    (k : ℕ) (S : Set M) : ¬ HasBoundaryChartAt n k S x := by
  rintro ⟨-, Ψ, hxs, hx0, -⟩
  exact Brouwer.halfSpace_coord_ne_zero_of_mem_source Φ Ψ hx hxs hx0

/-- A submanifold chart of type (β) at `x` makes `x` a boundary point of the ambient space. -/
theorem HasBoundaryChartAt.mem_boundary {k : ℕ} {S : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) : x ∈ boundary n M := by
  obtain ⟨-, Ψ, hxs, hx0, -⟩ := h
  exact ⟨Ψ, hxs, hx0⟩

/-- A submanifold chart of type (α) only exists away from the boundary of the ambient space. -/
theorem HasFlatChartAt.notMem_boundary {k : ℕ} {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) : x ∉ boundary n M := by
  obtain ⟨Φ, hxs, -⟩ := h
  exact notMem_boundary_of_mem_source Φ hxs

/-- A submanifold chart of type (γ) only exists away from the boundary of the ambient space. -/
theorem HasInteriorBoundaryChartAt.notMem_boundary {k : ℕ} {S : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt n k S x) : x ∉ boundary n M := by
  obtain ⟨-, Φ, hxs, -⟩ := h
  exact notMem_boundary_of_mem_source Φ hxs

/-- A proper submanifold has its charts of type (β) exactly at its points on the boundary of the
ambient space. -/
theorem IsProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary {k : ℕ} {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    HasBoundaryChartAt n k S x ↔ x ∈ boundary n M := by
  refine ⟨fun hβ => hβ.mem_boundary, fun hb => ?_⟩
  rcases h.2.2 x hx with hα | hβ
  · exact absurd hb hα.notMem_boundary
  · exact hβ

/-- A proper submanifold has its charts of type (α) exactly at its points off the boundary of the
ambient space. -/
theorem IsProperSubmanifold.hasFlatChartAt_iff_notMem_boundary {k : ℕ} {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    HasFlatChartAt n k S x ↔ x ∉ boundary n M := by
  refine ⟨fun hα => hα.notMem_boundary, fun hb => ?_⟩
  rcases h.2.2 x hx with hα | hβ
  · exact hα
  · exact absurd hβ.mem_boundary hb

/-- A proper submanifold of a space without boundary, such as `ℝⁿ`, only has charts of type
(α). -/
theorem IsProperSubmanifold.hasFlatChartAt_of_boundary_eq_empty {k : ℕ} {S : Set M}
    (h : IsProperSubmanifold n k S) (hM : boundary n M = ∅) {x : M} (hx : x ∈ S) :
    HasFlatChartAt n k S x :=
  (h.hasFlatChartAt_iff_notMem_boundary hx).2 (by simp [hM])

/-- In the closed unit ball, submanifold charts of type (β) only exist at points of the unit
sphere. -/
theorem HasBoundaryChartAt.norm_eq_one {k : ℕ}
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (h : HasBoundaryChartAt n k S x) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  have := h.mem_boundary
  rwa [boundary_closedBall] at this

/-- In the closed unit ball, submanifold charts of type (α) only exist at points of the open unit
ball. -/
theorem HasFlatChartAt.norm_lt_one {k : ℕ}
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (h : HasFlatChartAt n k S x) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 := by
  have := h.notMem_boundary
  rw [boundary_closedBall] at this
  exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) this

/-! ### Images of open subsets of `ℝⁿ` -/

omit [NeZero n] in
/-- An open subset of `ℝⁿ` has a chart of type (α) of dimension `n` at each point: itself. -/
theorem hasFlatChartAt_univ_of_isOpen {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (u : U) : HasFlatChartAt n n (univ : Set U) u := by
  have : Nonempty U := ⟨u⟩
  refine ⟨Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ hU.isOpenEmbedding_subtypeVal,
    by simp, ?_⟩
  rw [coordPlane_self]
  simp

/-- The image of an open subset of `ℝⁿ` under a continuous injective map into a second countable
Hausdorff space that is locally homeomorphic to the closed half-space of `ℝⁿ` is open, and it is a
submanifold of dimension `n`. -/
theorem isSubmanifold_image_of_continuousOn_of_injOn [SecondCountableTopology M] [T2Space M]
    (hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanHalfSpace n), q ∈ ψ.source)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ IsSubmanifold n n (f '' U) := by
  have hg : Continuous (U.domRestrict f) := continuousOn_iff_continuous_domRestrict.1 hf
  have hgi : Function.Injective (U.domRestrict f) := injOn_iff_injective.1 hinj
  have hN : ∀ p : U, ∃ φ : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin n)),
      p ∈ φ.source := by
    intro p
    have : Nonempty U := ⟨p⟩
    exact ⟨Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ hU.isOpenEmbedding_subtypeVal,
      by simp⟩
  have hopen : IsOpenMap (U.domRestrict f) :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n)) rfl (ι := Subtype.val) continuous_subtype_val
      Subtype.val_injective hN hM hg hgi
  have hemb : Topology.IsOpenEmbedding (U.domRestrict f) :=
    .of_continuous_injective_isOpenMap hg hgi hopen
  have hrange : range (U.domRestrict f) = f '' U := range_domRestrict f U
  have hman : IsTopologicalManifold n M := by
    refine ⟨inferInstance, inferInstance, fun q => ?_⟩
    obtain ⟨ψ, hψ⟩ := hM q
    by_cases h0 : (ψ q).1 0 = 0
    · exact Or.inr ⟨inferInstance, ψ, hψ, h0⟩
    · refine Or.inl ⟨ψ.trans (EuclideanHalfSpace.expChart n).symm, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hψ, lt_of_le_of_ne (ψ q).2 (Ne.symm h0)⟩
  refine ⟨hrange ▸ hemb.isOpen_range, hman, le_rfl, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine Or.inl (HasFlatChartAt.of_isOpenEmbedding hemb (x := ⟨u, hu⟩) ?_)
  have hpre : U.domRestrict f ⁻¹' (f '' U) = univ :=
    eq_univ_of_forall fun v => ⟨v, v.2, rfl⟩
  rw [hpre]
  exact hasFlatChartAt_univ_of_isOpen hU _

end Boundary

/-! ### Submanifolds that are manifolds without boundary have no charts of type (β) or (γ) -/

/-- The first `k` coordinates of a point of `ℝⁿ`, filled up with zeros if `n < k`. -/
noncomputable def coordProj (n k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k => if h : (i : ℕ) < n then y ⟨i, h⟩ else 0

/-- Taking the first `k` coordinates is continuous. -/
theorem continuous_coordProj (n k : ℕ) : Continuous (coordProj n k) := by
  unfold coordProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < n
  · simp only [dif_pos h]
    fun_prop
  · simp only [dif_neg h]
    fun_prop

/-- Taking the first `k` coordinates keeps the coordinate of index `0`. -/
theorem coordProj_zero {n k : ℕ} [NeZero n] [NeZero k] (y : EuclideanSpace ℝ (Fin n)) :
    coordProj n k y 0 = y 0 := by
  have h : ((0 : Fin k) : ℕ) < n := by
    rw [Fin.val_zero]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  change (if h : ((0 : Fin k) : ℕ) < n then y ⟨((0 : Fin k) : ℕ), h⟩ else 0) = y 0
  rw [dif_pos h]
  exact congrArg (fun j : Fin n => y j) (Fin.ext (by simp))

/-- On the model plane `coordPlane n k` the first `k` coordinates determine the point. -/
theorem injOn_coordProj (n k : ℕ) : InjOn (coordProj n k) (coordPlane n k) := by
  intro y hy y' hy' h
  ext i
  by_cases hik : k ≤ (i : ℕ)
  · rw [hy i hik, hy' i hik]
  · have hi : (i : ℕ) < k := not_le.1 hik
    have := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v ⟨i, hi⟩) h
    change (if h : (i : ℕ) < n then y ⟨i, h⟩ else 0) = (if h : (i : ℕ) < n then y' ⟨i, h⟩ else 0)
      at this
    rwa [dif_pos i.2, dif_pos i.2] at this

/-- A set that is locally Euclidean of dimension `k` at one of its points has no chart of type
(β) of dimension `k` at this point. -/
theorem not_hasBoundaryChartAt_of_chart {n k : ℕ} [NeZero n] {S : Set M}
    (ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin k))) {x : S} (hx : x ∈ ψ.source) :
    ¬ HasBoundaryChartAt n k S (x : M) := by
  rintro ⟨hk, Φ, hxs, hx0, hΦ⟩
  have : NeZero k := ⟨by omega⟩
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) :=
    ψ.isOpen_inter_preimage_symm (Φ.open_source.preimage continuous_subtype_val)
  have hc : ContinuousOn (fun w => coordProj n k (Φ (ψ.symm w : M)).1)
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) := by
    refine (continuous_coordProj n k).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (Φ.continuousOn.comp
        (continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono inter_subset_left))
        (fun w hw => hw.2)))
  have hplane : ∀ w ∈ ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source),
      (Φ (ψ.symm w : M)).1 ∈ coordPlane n k := by
    intro w hw
    exact (mem_iff_of_image_source_inter_eq Φ hΦ hw.2).1 (ψ.symm w).2
  have hinj : InjOn (fun w => coordProj n k (Φ (ψ.symm w : M)).1)
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) := by
    intro w hw w' hw' h
    have h1 := injOn_coordProj n k (hplane w hw) (hplane w' hw') h
    have h2 := Φ.injOn hw.2 hw'.2 (Subtype.ext h1)
    exact ψ.symm.injOn hw.1 hw'.1 (Subtype.ext h2)
  have hopen := Brouwer.isOpen_image_of_injOn hO hc hinj
  have hmem : ψ x ∈ ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source) := by
    refine ⟨ψ.map_source hx, ?_⟩
    change ((ψ.symm (ψ x) : S) : M) ∈ Φ.source
    rw [ψ.left_inv hx]
    exact hxs
  have hpos := pos_of_isOpen_of_subset_halfSpace hopen (by
    rintro _ ⟨w, -, rfl⟩
    change 0 ≤ coordProj n k (Φ (ψ.symm w : M)).1 0
    rw [coordProj_zero]
    exact (Φ (ψ.symm w : M)).2) ⟨ψ x, hmem, rfl⟩
  change 0 < coordProj n k (Φ (ψ.symm (ψ x) : M)).1 0 at hpos
  rw [coordProj_zero, ψ.left_inv hx, hx0] at hpos
  exact lt_irrefl _ hpos

/-- A set that is locally Euclidean of dimension `k` at one of its points has no chart of type
(γ) of dimension `k` at this point. -/
theorem not_hasInteriorBoundaryChartAt_of_chart {n k : ℕ} [NeZero n] {S : Set M}
    (ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin k))) {x : S} (hx : x ∈ ψ.source) :
    ¬ HasInteriorBoundaryChartAt n k S (x : M) := by
  rintro ⟨hk, Φ, hxs, hx0, hΦ⟩
  have : NeZero k := ⟨by omega⟩
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) :=
    ψ.isOpen_inter_preimage_symm (Φ.open_source.preimage continuous_subtype_val)
  have hc : ContinuousOn (fun w => coordProj n k (Φ (ψ.symm w : M)))
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) := by
    refine (continuous_coordProj n k).comp_continuousOn (Φ.continuousOn.comp
        (continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono inter_subset_left))
        (fun w hw => hw.2))
  have hplane : ∀ w ∈ ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source),
      Φ (ψ.symm w : M) ∈ coordPlane n k ∧ 0 ≤ Φ (ψ.symm w : M) 0 := by
    intro w hw
    exact (mem_iff_of_image_source_inter_eq Φ hΦ hw.2).1 (ψ.symm w).2
  have hinj : InjOn (fun w => coordProj n k (Φ (ψ.symm w : M)))
      (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source)) := by
    intro w hw w' hw' h
    have h1 := injOn_coordProj n k (hplane w hw).1 (hplane w' hw').1 h
    have h2 := Φ.injOn hw.2 hw'.2 h1
    exact ψ.symm.injOn hw.1 hw'.1 (Subtype.ext h2)
  have hopen := Brouwer.isOpen_image_of_injOn hO hc hinj
  have hmem : ψ x ∈ ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' Φ.source) := by
    refine ⟨ψ.map_source hx, ?_⟩
    change ((ψ.symm (ψ x) : S) : M) ∈ Φ.source
    rw [ψ.left_inv hx]
    exact hxs
  have hpos := pos_of_isOpen_of_subset_halfSpace hopen (by
    rintro _ ⟨w, hw, rfl⟩
    change 0 ≤ coordProj n k (Φ (ψ.symm w : M)) 0
    rw [coordProj_zero]
    exact (hplane w hw).2) ⟨ψ x, hmem, rfl⟩
  change 0 < coordProj n k (Φ (ψ.symm (ψ x) : M)) 0 at hpos
  rw [coordProj_zero, ψ.left_inv hx, hx0] at hpos
  exact lt_irrefl _ hpos

/-! ### Discs: charts of type (α) and (β) tell interior points from boundary points -/

section Disc

variable {X : Type*} [TopologicalSpace X]

/-- If a set `D` homeomorphic to the closed unit disc has a chart of type (α) at a point, then
this point corresponds to a point of the open disc. -/
theorem norm_lt_one_of_hasFlatChartAt {D : Set X}
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hα : HasFlatChartAt 4 2 D ((e p : D) : X)) :
    ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
  classical
  obtain ⟨Φ, hxs, hΦ⟩ := hα
  have hUo : IsOpen (planeIncl ⁻¹' Φ.target) := Φ.open_target.preimage continuous_planeIncl
  have hmem : ∀ w ∈ planeIncl ⁻¹' Φ.target, Φ.symm (planeIncl w) ∈ D := by
    intro w hw
    have : planeIncl w ∈ Φ.target ∩ coordPlane 4 2 := ⟨hw, planeIncl_mem_coordPlane w⟩
    rw [← hΦ] at this
    obtain ⟨z, ⟨hzs, hzD⟩, hz⟩ := this
    rw [← hz, Φ.left_inv hzs]
    exact hzD
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    if hw : Φ.symm (planeIncl w) ∈ D then
      ((e.symm ⟨Φ.symm (planeIncl w), hw⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        EuclideanSpace ℝ (Fin 2))
    else 0
  have hf : ∀ w (hw : w ∈ planeIncl ⁻¹' Φ.target),
      f w = ((e.symm ⟨Φ.symm (planeIncl w), hmem w hw⟩ :
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) := by
    intro w hw
    exact dif_pos (hmem w hw)
  have hcont : ContinuousOn f (planeIncl ⁻¹' Φ.target) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun w : planeIncl ⁻¹' Φ.target =>
        (⟨Φ.symm (planeIncl w), hmem w w.2⟩ : D) := by
      refine Continuous.subtype_mk ?_ _
      exact (Φ.continuousOn_symm.comp continuous_planeIncl.continuousOn
        (fun w hw => hw)).comp_continuous continuous_subtype_val (fun w => w.2)
    have h2 : Continuous fun w : planeIncl ⁻¹' Φ.target =>
        ((e.symm ⟨Φ.symm (planeIncl w), hmem w w.2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val.comp (e.symm.continuous.comp h1)
    refine h2.congr (fun w => ?_)
    exact (hf w w.2).symm
  have hinj : InjOn f (planeIncl ⁻¹' Φ.target) := by
    intro w hw w' hw' hww'
    rw [hf w hw, hf w' hw'] at hww'
    have h1 := congrArg Subtype.val (e.symm.injective (Subtype.ext hww'))
    have h2 : planeIncl w = planeIncl w' := Φ.symm.injOn hw hw' h1
    rw [← planeProj_planeIncl w, ← planeProj_planeIncl w', h2]
  have hopen := Brouwer.isOpen_image_of_injOn hUo hcont hinj
  have hsub : f '' (planeIncl ⁻¹' Φ.target) ⊆ closedBall 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hf w hw]
    exact (e.symm _).2
  have hint : f '' (planeIncl ⁻¹' Φ.target) ⊆ ball 0 1 := by
    have := interior_maximal hsub hopen
    rwa [interior_closedBall _ one_ne_zero] at this
  have hxP : Φ ((e p : D) : X) ∈ Φ.target ∩ coordPlane 4 2 := by
    rw [← hΦ]
    exact ⟨_, ⟨hxs, (e p).2⟩, rfl⟩
  have hw0 : planeProj (Φ ((e p : D) : X)) ∈ planeIncl ⁻¹' Φ.target := by
    change planeIncl (planeProj (Φ ((e p : D) : X))) ∈ Φ.target
    rw [planeIncl_planeProj_of_mem hxP.2]
    exact hxP.1
  have hfp : f (planeProj (Φ ((e p : D) : X))) = (p : EuclideanSpace ℝ (Fin 2)) := by
    rw [hf _ hw0]
    have : (⟨Φ.symm (planeIncl (planeProj (Φ ((e p : D) : X)))), hmem _ hw0⟩ : D) = e p := by
      apply Subtype.ext
      change Φ.symm (planeIncl (planeProj (Φ ((e p : D) : X)))) = _
      rw [planeIncl_planeProj_of_mem hxP.2, Φ.left_inv hxs]
    rw [this, e.symm_apply_apply]
  have := hint ⟨_, hw0, hfp⟩
  exact mem_ball_zero_iff.1 this

/-- If a set `D` homeomorphic to the closed unit disc has a chart of type (β) at a point, then
this point corresponds to a point of the unit circle. -/
theorem norm_eq_one_of_hasBoundaryChartAt {D : Set X}
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hβ : HasBoundaryChartAt 4 2 D ((e p : D) : X)) :
    ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  by_contra hne
  have hlt : ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) hne
  refine not_hasBoundaryChartAt_of_chart
    (e.symm.transOpenPartialHomeomorph (closedBallInteriorChart 2)) (x := e p) ?_ hβ
  change e.symm (e p) ∈ (closedBallInteriorChart 2).source
  rw [e.symm_apply_apply, closedBallInteriorChart_source]
  exact hlt

/-- The closed unit disc of the plane `x₂ = x₃ = 0` of `ℝ⁴`, as a subset of `ℝ⁴`, is
homeomorphic to the closed unit disc of `ℝ²`. -/
noncomputable def closedDiscHomeomorph :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} where
  toFun p := ⟨planeIncl p, by
    rw [mem_ofPred_eq, norm_planeIncl]
    exact ⟨mem_closedBall_zero_iff.1 p.2, planeIncl_mem_coordPlane _⟩⟩
  invFun x := ⟨planeProj x.1, by
    rw [mem_closedBall_zero_iff, norm_planeProj ((mem_coordPlane_four_two_iff _).1 x.2.2).1
      ((mem_coordPlane_four_two_iff _).1 x.2.2).2]
    exact x.2.1⟩
  left_inv p := Subtype.ext (planeProj_planeIncl _)
  right_inv x := Subtype.ext (planeIncl_planeProj_of_mem x.2.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_planeIncl.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_planeProj.comp continuous_subtype_val

/-- The closed unit disc of the plane `x₂ = x₃ = 0` of `ℝ⁴` is not a proper submanifold of `ℝ⁴`:
at the points of its boundary circle it only has charts of type (γ). -/
theorem not_isProperSubmanifold_closedDisc :
    ¬ IsProperSubmanifold 4 2
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ≤ 1 ∧ x ∈ coordPlane 4 2} := by
  intro h
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp
  have hα := h.hasFlatChartAt_of_boundary_eq_empty boundary_euclideanSpace
    (closedDiscHomeomorph ⟨_, hp⟩).2
  have := norm_lt_one_of_hasFlatChartAt closedDiscHomeomorph ⟨_, hp⟩ hα
  simp at this

end Disc

/-! ### Knots only have charts of type (α) -/

/-- A set homeomorphic to the circle is locally Euclidean of dimension one. -/
theorem exists_chart_of_homeomorph_circle {K : Set M}
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (x : K) :
    ∃ ψ : OpenPartialHomeomorph K (EuclideanSpace ℝ (Fin 1)), x ∈ ψ.source := by
  obtain ⟨χ, hχ, -⟩ := exists_sphere_euclideanChart (n := 1) (e x)
  exact ⟨e.transOpenPartialHomeomorph χ, by simpa using hχ⟩

/-- The image of a locally flat knot has a chart of type (α) at each of its points. -/
theorem IsKnotImage.hasFlatChartAt {K : Set M} (h : IsKnotImage K) {x : M}
    (hx : x ∈ K) : HasFlatChartAt 3 1 K x := by
  obtain ⟨e⟩ := h.2
  obtain ⟨ψ, hψ⟩ := exists_chart_of_homeomorph_circle e ⟨x, hx⟩
  exact (h.1.2.2 x hx).resolve_right (not_hasBoundaryChartAt_of_chart ψ hψ)

/-- The image of a locally flat knot does not meet the boundary of the ambient space. -/
theorem IsKnotImage.disjoint_boundary {K : Set M} (h : IsKnotImage K) :
    Disjoint K (boundary 3 M) :=
  disjoint_left.2 fun _ hx => (h.hasFlatChartAt hx).notMem_boundary

/-- In a Hausdorff space, the image of a locally flat knot is the same as a submanifold of
dimension one that is homeomorphic to the circle: a compact set is closed, and a circle has no
end points. -/
theorem isKnotImage_iff_isSubmanifold [T2Space M] (hM : IsTopologicalManifold 3 M) {K : Set M} :
    IsKnotImage K ↔
      IsSubmanifold 3 1 K ∧ Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun h => ⟨h.1.isSubmanifold hM, h.2⟩, ?_⟩
  rintro ⟨hsub, ⟨e⟩⟩
  have hcompact : IsCompact K := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    have : CompactSpace K := e.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  refine ⟨⟨hsub.2.1, hcompact.isClosed, fun x hx => ?_⟩, ⟨e⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_chart_of_homeomorph_circle e ⟨x, hx⟩
  rcases hsub.2.2 x hx with hα | ⟨_, hβ | hγ⟩
  · exact Or.inl hα
  · exact Or.inr hβ
  · exact absurd hγ (not_hasInteriorBoundaryChartAt_of_chart ψ hψ)

/-! ### Embedded bidiscs adapted to a submanifold -/

/-- The affine inclusion of the product of the closed unit balls of `ℝᵏ` and `ℝᵐ` in `ℝᵏ⁺ᵐ` as
the product of the closed balls of radius `ε` about `a` and `0`. -/
noncomputable def bidiscIncl {k m : ℕ} (a : EuclideanSpace ℝ (Fin k)) (ε : ℝ)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    EuclideanSpace ℝ (Fin (k + m)) :=
  euclideanAppend k m (a + ε • (p.1 : EuclideanSpace ℝ (Fin k)),
    ε • (p.2 : EuclideanSpace ℝ (Fin m)))

/-- For `ε ≠ 0` the inclusion `bidiscIncl a ε` is a topological embedding. -/
theorem isEmbedding_bidiscIncl {k m : ℕ} (a : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : ε ≠ 0) :
    Topology.IsEmbedding (bidiscIncl (m := m) a ε) := by
  have h1 : Topology.IsEmbedding fun u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 =>
      a + ε • (u : EuclideanSpace ℝ (Fin k)) :=
    ((Homeomorph.smulOfNeZero ε hε).trans (Homeomorph.addLeft a)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  have h2 : Topology.IsEmbedding fun v : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      ε • (v : EuclideanSpace ℝ (Fin m)) :=
    (Homeomorph.smulOfNeZero ε hε).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  exact (euclideanAppend k m).isEmbedding.comp (h1.prodMap h2)

/-- An open subset of `ℝᵏ⁺ᵐ` that contains the concatenation of `a` and `0` contains a small
bidisc about it. -/
theorem exists_bidiscIncl_subset {k m : ℕ} (a : EuclideanSpace ℝ (Fin k))
    {O : Set (EuclideanSpace ℝ (Fin (k + m)))} (hO : IsOpen O)
    (ha : euclideanAppend k m (a, 0) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, bidiscIncl (m := m) a ε p ∈ O := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) =>
      euclideanAppend k m (a + q.1, q.2) :=
    (euclideanAppend k m).continuous.comp (by fun_prop)
  have hmem : ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin m))) ∈
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) =>
        euclideanAppend k m (a + q.1, q.2)) ⁻¹' O := by
    change euclideanAppend k m (a + 0, 0) ∈ O
    rwa [add_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hc) _ hmem
  refine ⟨δ / 2, by positivity, fun p => ?_⟩
  refine hball (?_ : ((δ / 2) • (p.1 : EuclideanSpace ℝ (Fin k)),
    (δ / 2) • (p.2 : EuclideanSpace ℝ (Fin m))) ∈ ball ((0 : EuclideanSpace ℝ (Fin k)),
      (0 : EuclideanSpace ℝ (Fin m))) δ)
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  rw [← ball_prod_same, mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)]
  constructor <;> nlinarith

/-- At a point of `S` with a chart of type (α), the ambient space contains an embedded bidisc
`Dᵏ × Dᵐ` centred at the point, away from the boundary, that meets `S` exactly in `Dᵏ × {0}`. -/
theorem HasFlatChartAt.exists_isEmbedding_bidisc {k m : ℕ} [NeZero (k + m)] {S : Set M} {x : M}
    (h : HasFlatChartAt (k + m) k S x) (hx : x ∈ S) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M,
      Topology.IsEmbedding φ ∧ (∀ p, φ p ∉ boundary (k + m) M) ∧
        (∀ p, φ p ∈ S ↔ (p.2 : EuclideanSpace ℝ (Fin m)) = 0) ∧
        φ (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  have hxP : Φ x ∈ coordPlane (k + m) k := (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx
  obtain ⟨⟨a, b⟩, hab⟩ := (euclideanAppend k m).surjective (Φ x)
  have hb : b = 0 := (euclideanAppend_mem_coordPlane a b).1 (hab ▸ hxP)
  subst hb
  obtain ⟨ε, hε, hsub⟩ := exists_bidiscIncl_subset (m := m) a Φ.open_target
    (hab ▸ Φ.map_source hxs)
  have hemb : Topology.IsEmbedding fun p => Φ.symm (bidiscIncl (m := m) a ε p) :=
    Φ.symm.isOpenEmbedding_restrict.isEmbedding.comp
      ((isEmbedding_bidiscIncl a hε.ne').codRestrict Φ.target hsub)
  refine ⟨fun p => Φ.symm (bidiscIncl (m := m) a ε p), hemb, fun p => ?_, fun p => ?_, ?_⟩
  · exact notMem_boundary_of_mem_source Φ (Φ.map_target (hsub p))
  · rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hsub p)), Φ.right_inv (hsub p)]
    change euclideanAppend k m _ ∈ coordPlane (k + m) k ↔ _
    rw [euclideanAppend_mem_coordPlane, smul_eq_zero]
    exact ⟨fun h0 => h0.resolve_left hε.ne', fun h0 => Or.inr h0⟩
  · change Φ.symm (euclideanAppend k m (a + ε • (0 : EuclideanSpace ℝ (Fin k)),
      ε • (0 : EuclideanSpace ℝ (Fin m)))) = x
    rw [smul_zero, smul_zero, add_zero, hab, Φ.left_inv hxs]

/-- At a point of `S` with a chart of type (β), the ambient space contains an embedded half
bidisc `Dᵏ₊ × Dᵐ`, where `Dᵏ₊` is the half `0 ≤ u₀` of the closed unit ball of `ℝᵏ`, centred at the
point, that meets `S` exactly in `Dᵏ₊ × {0}` and the boundary of the ambient space exactly in the
image of the face `u₀ = 0`. -/
theorem HasBoundaryChartAt.exists_isEmbedding_halfBidisc {k m : ℕ} [NeZero k] [NeZero (k + m)]
    {S : Set M} {x : M} (h : HasBoundaryChartAt (k + m) k S x) (hx : x ∈ S) :
    ∃ φ : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
          0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} ×
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M,
      Topology.IsEmbedding φ ∧ (∀ p, φ p ∈ S ↔ (p.2 : EuclideanSpace ℝ (Fin m)) = 0) ∧
        (∀ p, φ p ∈ boundary (k + m) M ↔
          ((p.1 : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) : EuclideanSpace ℝ (Fin k)) 0
            = 0) ∧
        φ (⟨⟨0, mem_closedBall_self zero_le_one⟩, le_refl _⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩) = x := by
  obtain ⟨-, Φ, hxs, hx0, hΦ⟩ := h
  have hxP : (Φ x).1 ∈ coordPlane (k + m) k :=
    (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx
  obtain ⟨⟨a, b⟩, hab⟩ := (euclideanAppend k m).surjective (Φ x).1
  have hb : b = 0 := (euclideanAppend_mem_coordPlane a b).1 (hab ▸ hxP)
  subst hb
  have ha0 : a 0 = 0 := by
    rw [← euclideanAppend_apply_zero a (0 : EuclideanSpace ℝ (Fin m)), hab]
    exact hx0
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 Φ.open_target
  have hxO : euclideanAppend k m (a, 0) ∈ O := by
    have : Φ x ∈ Subtype.val ⁻¹' O := hOt ▸ Φ.map_source hxs
    rw [hab]
    exact this
  obtain ⟨ε, hε, hsub⟩ := exists_bidiscIncl_subset (m := m) a hO hxO
  -- the inclusion of the half bidisc in the half-space
  have hnonneg : ∀ p : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
        0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      0 ≤ bidiscIncl (m := m) a ε (p.1.1, p.2) 0 := by
    intro p
    change 0 ≤ euclideanAppend k m _ 0
    rw [euclideanAppend_apply_zero, PiLp.add_apply, PiLp.smul_apply, ha0, zero_add, smul_eq_mul]
    exact mul_nonneg hε.le p.1.2
  have hι : Topology.IsEmbedding fun p : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
        0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      bidiscIncl (m := m) a ε (p.1.1, p.2) :=
    (isEmbedding_bidiscIncl a hε.ne').comp
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)
  have hι' : Topology.IsEmbedding fun p : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
        0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      (⟨bidiscIncl (m := m) a ε (p.1.1, p.2), hnonneg p⟩ : EuclideanHalfSpace (k + m)) :=
    Topology.IsEmbedding.of_comp (Continuous.subtype_mk hι.continuous _) continuous_subtype_val hι
  have hmem : ∀ p : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
        0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      (⟨bidiscIncl (m := m) a ε (p.1.1, p.2), hnonneg p⟩ : EuclideanHalfSpace (k + m)) ∈
        Φ.target := by
    intro p
    rw [← hOt]
    exact hsub _
  have hemb : Topology.IsEmbedding fun p : {u : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 //
        0 ≤ (u : EuclideanSpace ℝ (Fin k)) 0} × closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =>
      Φ.symm ⟨bidiscIncl (m := m) a ε (p.1.1, p.2), hnonneg p⟩ :=
    Φ.symm.isOpenEmbedding_restrict.isEmbedding.comp (hι'.codRestrict Φ.target hmem)
  refine ⟨_, hemb, fun p => ?_, fun p => ?_, ?_⟩
  · rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hmem p)), Φ.right_inv (hmem p)]
    change euclideanAppend k m _ ∈ coordPlane (k + m) k ↔ _
    rw [euclideanAppend_mem_coordPlane, smul_eq_zero]
    exact ⟨fun h0 => h0.resolve_left hε.ne', fun h0 => Or.inr h0⟩
  · rw [mem_boundary_iff_of_mem_source Φ (Φ.map_target (hmem p)), Φ.right_inv (hmem p)]
    change euclideanAppend k m _ 0 = 0 ↔ _
    rw [euclideanAppend_apply_zero, PiLp.add_apply, PiLp.smul_apply, ha0, zero_add, smul_eq_mul,
      mul_eq_zero]
    exact ⟨fun h0 => h0.resolve_left hε.ne', fun h0 => Or.inr h0⟩
  · have h0 : (⟨bidiscIncl (m := m) a ε
        ((⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1),
          (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
        hnonneg (⟨⟨0, mem_closedBall_self zero_le_one⟩, le_refl _⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩)⟩ : EuclideanHalfSpace (k + m)) = Φ x := by
      apply Subtype.ext
      change euclideanAppend k m (a + ε • (0 : EuclideanSpace ℝ (Fin k)),
        ε • (0 : EuclideanSpace ℝ (Fin m))) = (Φ x).1
      rw [smul_zero, smul_zero, add_zero, hab]
    change Φ.symm _ = x
    rw [h0, Φ.left_inv hxs]

end TopManifold
