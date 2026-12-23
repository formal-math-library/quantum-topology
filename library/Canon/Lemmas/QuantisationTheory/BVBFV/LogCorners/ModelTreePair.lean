/-
Coordinates of nearby pairs from trees of clusters.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTree

/-!
# Two points of a model tree

Two points of a model tree are a nearby pair whose coordinates are polynomials in those of the
tree: the projection to the hyperplane and the scale of the least cluster with both points bound to
it, and in units of this scale the first point, the scale of the least cluster of both and their
difference.  At admissible coordinates these lie in the domain of nearby pairs of every chart
containing the two points, so a form smooth on two points pulls back to a smooth form.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.pairCoords`: these coordinates.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.nearbyPairMap_pairCoords`: they give the two points.
* `QuantisationTheory.BVBFV.ModelTree.pairCoords_mem_nearbyPairDomain`: they are in the domain.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coordinates along the hyperplane `x₀ = 0`. -/
def hyperplaneCoords (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm :
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj i.succ)

/-- A vector on the hyperplane is given by its coordinates along it. -/
theorem toLp_cons_hyperplaneCoords {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (h : v 0 = 0) :
    (WithLp.toLp 2 (Fin.cons 0 fun i => hyperplaneCoords n v i) : EuclideanSpace ℝ (Fin (n + 1))) =
      v := by
  refine PiLp.ext fun a => ?_
  refine Fin.cases ?_ (fun i => ?_) a <;> simp [hyperplaneCoords, h]

namespace ModelTree

variable {P : Type*} [DecidableEq P] [Fintype P] {wall : Finset P} (𝒯 : ModelTree P wall) {n : ℕ}

/-- The least cluster bound to the hyperplane with two points. -/
abbrev wallPair (i j : P) : PointCluster P :=
  ({i, j}, true)

omit [Fintype P] in
theorem joinCluster_le_wallPair (i j : P) : joinCluster wall i j ≤ wallPair i j :=
  ⟨le_rfl, Bool.le_true _⟩

omit [Fintype P] in
theorem wallCluster_le_wallPair (i j : P) :
    (({i}, true) : PointCluster P) ≤ wallPair i j :=
  ⟨by simp, le_rfl⟩

/-- The coordinates of two points as a nearby pair. -/
def pairCoords (i j : P) (c : TreeCoords P n) : NearbyPair n :=
  (hyperplaneCoords n (𝒯.offset (wallPair i j) ⊤ c), 𝒯.ratio (wallPair i j) ⊤ c,
    𝒯.offset (leafCluster wall i) (wallPair i j : WithTop (PointCluster P)) c,
    𝒯.ratio (joinCluster wall i j) (wallPair i j : WithTop (PointCluster P)) c,
    𝒯.pairOffset i j c)

theorem contDiff_pairCoords (i j : P) : ContDiff ℝ ∞ (𝒯.pairCoords (n := n) i j) :=
  ((hyperplaneCoords n).contDiff.comp (𝒯.contDiff_offset _ _)).prodMk
    ((𝒯.contDiff_ratio _ _).prodMk ((𝒯.contDiff_offset _ _).prodMk
      ((𝒯.contDiff_ratio _ _).prodMk (𝒯.contDiff_pairOffset i j))))

/-- The second point relative to the least cluster of both bound to the hyperplane. -/
theorem pairCoords_second (i j : P) (c : TreeCoords P n) :
    (𝒯.pairCoords i j c).2.2.1 + (𝒯.pairCoords i j c).2.2.2.1 • (𝒯.pairCoords i j c).2.2.2.2 =
      𝒯.offset (leafCluster wall j) (wallPair i j : WithTop (PointCluster P)) c := by
  have hle := WithTop.coe_le_coe.2 (joinCluster_le_wallPair (wall := wall) i j)
  have e1 := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i)
    (leafCluster_le_joinCluster_left i j) hle c
  have e2 := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty j)
    (leafCluster_le_joinCluster_right i j) hle c
  simp only [pairCoords, pairOffset, ← e1, ← e2, smul_sub]
  abel

/-- The coordinates give the two points. -/
theorem nearbyPairMap_pairCoords (i j : P) (c : TreeCoords P n) :
    nearbyPairMap (𝒯.pairCoords i j c) = (𝒯.position c i, 𝒯.position c j) := by
  have h0 : (WithLp.toLp 2 (Fin.cons 0 fun a => (𝒯.pairCoords i j c).1 a) :
      EuclideanSpace ℝ (Fin (n + 1))) = 𝒯.offset (wallPair i j) ⊤ c :=
    toLp_cons_hyperplaneCoords (𝒯.offset_apply_zero rfl ⊤ c)
  have hj : leafCluster wall j ≤ wallPair i j :=
    (leafCluster_le_joinCluster_right i j).trans (joinCluster_le_wallPair i j)
  simp only [nearbyPairMap, h0, 𝒯.pairCoords_second i j c]
  rw [𝒯.position_eq ((leafCluster_le_joinCluster_left i j).trans (joinCluster_le_wallPair i j)) c,
    𝒯.position_eq hj c]
  rfl

/-- With positive scales both scales of the pair are positive. -/
theorem pairCoords_scales_pos (i j : P) {c : TreeCoords P n} (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) :
    0 < (𝒯.pairCoords i j c).2.1 ∧ 0 < (𝒯.pairCoords i j c).2.2.2.1 :=
  ⟨𝒯.ratio_pos ht, 𝒯.ratio_pos ht⟩

/-- In units of the scale of any cluster bound to the hyperplane with it a point is not below
it. -/
theorem offset_apply_zero_nonneg {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c) {i : P}
    {C : PointCluster P} (hiC : i ∈ C.1) (hC : C.2 = true) :
    0 ≤ 𝒯.offset (leafCluster wall i) (C : WithTop (PointCluster P)) c 0 := by
  by_cases hi : i ∈ wall
  · exact (𝒯.offset_apply_zero (by simp [leafCluster, hi]) _ c).ge
  have hle : (({i}, true) : PointCluster P) ≤ C := ⟨by simpa using hiC, hC.ge⟩
  rw [← 𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty i)
    (leafCluster_le_wallCluster i) (WithTop.coe_le_coe.2 hle) c]
  simpa [heightOffset, 𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl] using
    mul_nonneg (𝒯.ratio_nonneg hc.1) (hc.2.1 i hi).le

/-- The pair is separated from the hyperplane or from each other: either the first point has a
positive height in units of its least cluster, or the scale of the difference is positive. -/
theorem pairCoords_height_or_scale {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c) (i j : P) :
    0 < (𝒯.pairCoords i j c).2.2.1 0 ∨ 0 < (𝒯.pairCoords i j c).2.2.2.1 := by
  rcases (𝒯.ratio_nonneg hc.1 : 0 ≤ (𝒯.pairCoords i j c).2.2.2.1).lt_or_eq with h | h
  · exact Or.inr h
  refine Or.inl ?_
  obtain ⟨B, hB, -⟩ := Finset.prod_eq_zero_iff.1 h.symm
  obtain ⟨hB, hjoin, hwall⟩ := Finset.mem_filter.1 hB
  have hBi : i ∈ B.1 := hjoin.1 (by simp [joinCluster])
  have hBj : j ∈ B.1 := hjoin.1 (by simp [joinCluster])
  have hfree : B.2 = false := by
    by_contra h2
    exact hwall (WithTop.coe_le_coe.2 ⟨hjoin.1, le_of_eq (by simpa using h2)⟩)
  have hi : i ∉ wall := fun hw =>
    Finset.disjoint_left.1 (𝒯.free_disjoint_wall B hB hfree) hBi hw
  have e := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i)
    (leafCluster_le_wallCluster (wall := wall) i) (WithTop.coe_le_coe.2 (wallCluster_le_wallPair i j)) c
  have hone : 𝒯.ratio (({i}, true) : PointCluster P) (wallPair i j : WithTop (PointCluster P)) c
      = 1 := by
    refine Finset.prod_eq_one fun A hA => absurd hA fun hA' => ?_
    obtain ⟨hA, hAi, hAw⟩ := Finset.mem_filter.1 hA'
    have hA2 : A.2 = true := Bool.eq_true_of_true_le hAi.2
    rcases 𝒯.le_or_le_of_mem (𝒯.node_mem_items hA) (𝒯.node_mem_items hB)
      (hAi.1 (Finset.mem_singleton_self i)) hBi with h3 | h3
    · have h4 := h3.2
      rw [hA2, hfree] at h4
      exact absurd (Bool.eq_true_of_true_le h4) Bool.false_ne_true
    · exact hAw (WithTop.coe_le_coe.2 ⟨fun a ha => h3.1 (by
        rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [hBi, (Finset.mem_singleton.1 ha).symm ▸ hBj]), hA2.ge⟩)
  simp only [pairCoords]
  rw [← e, hone, one_smul]
  simpa [heightOffset, 𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl] using
    hc.2.1 i hi

/-- At admissible coordinates the coordinates of two points are in the domain of nearby pairs of
every chart containing them. -/
theorem pairCoords_mem_nearbyPairDomain {Q : PolarisedManifold n} {x₀ : Q.M} {c : TreeCoords P n}
    (hc : 𝒯.IsAdmissible c) {i j : P} (hij : i ≠ j)
    (hi : 𝒯.position c i ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hj : 𝒯.position c j ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    𝒯.pairCoords i j c ∈ nearbyPairDomain Q x₀ := by
  refine ⟨𝒯.ratio_nonneg hc.1, 𝒯.ratio_nonneg hc.1, hc.2.2 i j hij,
    𝒯.offset_apply_zero_nonneg hc (by simp) rfl, ?_, 𝒯.pairCoords_height_or_scale hc i j, ?_, ?_⟩
  · rw [𝒯.pairCoords_second]
    exact 𝒯.offset_apply_zero_nonneg hc (by simp) rfl
  · rwa [𝒯.nearbyPairMap_pairCoords]
  · rwa [𝒯.nearbyPairMap_pairCoords]

end ModelTree

end QuantisationTheory.BVBFV

end
