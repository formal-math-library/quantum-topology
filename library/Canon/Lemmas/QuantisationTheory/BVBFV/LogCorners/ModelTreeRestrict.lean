/-
Leaving out clusters of a model tree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeBase

/-!
# Leaving out clusters of a tree

Some clusters of a tree may be left out: scale and centre of each remaining one relative to the
next remaining one are polynomials in the coordinates and give the same points.  If the scales left
out are positive and the others vanish, admissible coordinates go to admissible ones, so statements
about vanishing scales apply near all admissible coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.restrictNodes`: the smaller tree.
* `QuantisationTheory.BVBFV.ModelTree.restrictCoords`: its coordinates.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.position_restrictCoords`: the points are the same.
* `QuantisationTheory.BVBFV.ModelTree.isAdmissible_restrictCoords`: admissibility is kept.
-/

open scoped ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ModelTree

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ} (𝒯 : ModelTree P wall)

/-- The tree of the clusters with `p`. -/
def restrictNodes (p : PointCluster P → Prop) [DecidablePred p] : ModelTree P wall where
  nodes := 𝒯.nodes.filter p
  nonempty_fst B hB := 𝒯.nonempty_fst B (Finset.mem_filter.1 hB).1
  nested B hB C hC := 𝒯.nested B (Finset.mem_filter.1 hB).1 C (Finset.mem_filter.1 hC).1
  free_disjoint_wall B hB := 𝒯.free_disjoint_wall B (Finset.mem_filter.1 hB).1
  ne_leaf i h := 𝒯.ne_leaf i (Finset.mem_filter.1 h).1

variable [Fintype P] (p : PointCluster P → Prop) [DecidablePred p]

/-- The coordinates in the tree of the clusters with `p`. -/
def restrictCoords (c : TreeCoords P n) : TreeCoords P n :=
  (fun A => 𝒯.ratio A ((𝒯.restrictNodes p).upperLevel A) c,
    fun A => 𝒯.offset A ((𝒯.restrictNodes p).upperLevel A) c)

theorem contDiff_restrictCoords : ContDiff ℝ ∞ (𝒯.restrictCoords (n := n) p) :=
  (contDiff_pi.2 fun _ => 𝒯.contDiff_ratio _ _).prodMk
    (contDiff_pi.2 fun _ => 𝒯.contDiff_offset _ _)

theorem placedPosition_restrictCoords (c : TreeCoords P n) (A : PointCluster P) :
    placedPosition (𝒯.restrictCoords p c) A =
      𝒯.offset A ((𝒯.restrictNodes p).upperLevel A) c := by
  cases h : A.2
  · simp [placedPosition, restrictCoords, h]
  · simp [placedPosition, restrictCoords, h, hyperplaneProjection_eq_self,
      𝒯.offset_apply_zero h]

theorem items_restrictNodes {A : PointCluster P} (hA : A ∈ (𝒯.restrictNodes p).items) :
    A ∈ 𝒯.items := by
  rcases (𝒯.restrictNodes p).mem_items.1 hA with h | h
  exacts [𝒯.node_mem_items (Finset.mem_filter.1 h).1, 𝒯.mem_items.2 (Or.inr h)]

/-- The remaining clusters keep their centres and scales. -/
theorem offset_restrictCoords (c : TreeCoords P n) {A : PointCluster P}
    (hA : A ∈ (𝒯.restrictNodes p).items) :
    (𝒯.restrictNodes p).offset A ⊤ (𝒯.restrictCoords p c) = 𝒯.offset A ⊤ c ∧
      (A ∈ (𝒯.restrictNodes p).nodes →
        (𝒯.restrictNodes p).ratio A ⊤ (𝒯.restrictCoords p c) = 𝒯.ratio A ⊤ c) := by
  induction A using WellFoundedGT.induction with
  | ind A ih =>
    have hne := 𝒯.items_nonempty_fst (𝒯.items_restrictNodes p hA)
    set 𝒯' := 𝒯.restrictNodes p
    set c' := 𝒯.restrictCoords p c
    have hoff : 𝒯'.offset A (𝒯'.upperLevel A) c' = 𝒯.offset A (𝒯'.upperLevel A) c :=
      (𝒯'.offset_upperLevel hA c').trans (𝒯.placedPosition_restrictCoords p c A)
    have hrat : A ∈ 𝒯'.nodes → 𝒯'.ratio A (𝒯'.upperLevel A) c' =
        𝒯.ratio A (𝒯'.upperLevel A) c := fun h => (𝒯'.ratio_upperLevel h c').trans rfl
    rcases 𝒯'.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩
    · rw [h] at hoff hrat
      exact ⟨hoff, hrat⟩
    · obtain ⟨ihc, ihr⟩ := ih Q (lt_of_le_of_ne hQp.1 hQp.2) (𝒯'.node_mem_items hQ)
      rw [h] at hoff hrat
      refine ⟨?_, fun hAn => ?_⟩
      · rw [← 𝒯'.offset_add_ratio_smul_offset hne hQp.1 le_top c',
          ← 𝒯.offset_add_ratio_smul_offset hne hQp.1 le_top c, ihc, ihr hQ, hoff]
      · rw [← 𝒯'.ratio_mul_ratio hQp.1 le_top c', ← 𝒯.ratio_mul_ratio hQp.1 le_top c, ihr hQ,
          hrat hAn]

/-- Leaving out clusters keeps the points. -/
theorem position_restrictCoords (c : TreeCoords P n) :
    (𝒯.restrictNodes p).position (𝒯.restrictCoords p c) = 𝒯.position c :=
  funext fun i =>
    (𝒯.offset_restrictCoords p c ((𝒯.restrictNodes p).leafCluster_mem_items i)).1

variable {p}

omit [Fintype P] [DecidablePred p] in
/-- If the clusters with `p` above `C` are above `E`, the scale of `C` relative to `E` is
positive as soon as the others have positive scales. -/
theorem ratio_pos_of_forall {c : TreeCoords P n} (hpos : ∀ B ∈ 𝒯.nodes, ¬p B → 0 < c.1 B)
    {C : PointCluster P} {E : WithTop (PointCluster P)}
    (h : ∀ B ∈ 𝒯.nodes, p B → C ≤ B → E ≤ (B : WithTop (PointCluster P))) :
    0 < 𝒯.ratio C E c :=
  Finset.prod_pos fun B hB => by
    obtain ⟨hBn, hCB, hEB⟩ := Finset.mem_filter.1 hB
    exact hpos B hBn fun hp => hEB (h B hBn hp hCB)

/-- **Admissibility is kept**: if the scales left out are positive and the others vanish, the
coordinates of the smaller tree are admissible and all its scales vanish. -/
theorem isAdmissible_restrictCoords {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c)
    (hpos : ∀ B ∈ 𝒯.nodes, ¬p B → 0 < c.1 B) (hzero : ∀ B ∈ 𝒯.nodes, p B → c.1 B = 0) :
    (𝒯.restrictNodes p).IsAdmissible (𝒯.restrictCoords p c) ∧
      ∀ B ∈ (𝒯.restrictNodes p).nodes, (𝒯.restrictCoords p c).1 B = 0 := by
  set 𝒯' := 𝒯.restrictNodes p
  have h0 : ∀ B ∈ 𝒯'.nodes, (𝒯.restrictCoords p c).1 B = 0 := fun B hB =>
    Finset.prod_eq_zero (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hB).1, le_rfl,
      𝒯'.not_upperLevel_le (𝒯'.node_mem_items hB)⟩)
      (hzero B (Finset.mem_filter.1 hB).1 (Finset.mem_filter.1 hB).2)
  refine ⟨(𝒯'.isAdmissible_iff_of_eq_zero h0).2 ⟨?_, ?_⟩, h0⟩
  · intro A hA B hB hne hup heq
    obtain ⟨i, hi⟩ := 𝒯'.items_nonempty_fst hA
    obtain ⟨j, hj⟩ := 𝒯'.items_nonempty_fst hB
    have hjA : j ∉ A.1 := 𝒯'.notMem_of_upperLevel_eq hB hA hne.symm hup.symm hj
    have hij : i ≠ j := fun h => hjA (h ▸ hi)
    set E := 𝒯'.upperLevel A
    have hpt : ∀ C ∈ 𝒯'.items, 𝒯'.upperLevel C = E → ∀ k ∈ C.1,
        𝒯.offset (leafCluster wall k) E c = placedPosition (𝒯.restrictCoords p c) C := by
      intro C hC hCE k hk
      rw [𝒯.placedPosition_restrictCoords, hCE,
        ← 𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty k)
          (𝒯'.leafCluster_le_of_mem hC hk) (hCE ▸ 𝒯'.le_upperLevel C)]
      rcases 𝒯'.mem_items.1 hC with h | ⟨l, rfl⟩
      · have := h0 C h
        change 𝒯.ratio C (𝒯'.upperLevel C) c = 0 at this
        rw [hCE] at this
        rw [this, zero_smul, add_zero]
      · obtain rfl : k = l := by simpa [leafCluster] using hk
        rw [offset_self, smul_zero, add_zero]
    have hiE := (WithTop.coe_le_coe.2 (𝒯'.leafCluster_le_of_mem hA hi)).trans
      (𝒯'.le_upperLevel A)
    have hjE := (WithTop.coe_le_coe.2 (𝒯'.leafCluster_le_of_mem hB hj)).trans
      (hup ▸ 𝒯'.le_upperLevel B)
    have hJE : (joinCluster wall i j : WithTop (PointCluster P)) ≤ E := by
      rcases 𝒯'.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, -, -, h, -⟩
      · exact le_top.trans_eq h.symm
      · refine (WithTop.coe_le_coe.2 (joinCluster_le ?_ ?_)).trans_eq h.symm
        exacts [WithTop.coe_le_coe.1 (hiE.trans_eq h), WithTop.coe_le_coe.1 (hjE.trans_eq h)]
    have hr : 0 < 𝒯.ratio (joinCluster wall i j) E c := by
      refine 𝒯.ratio_pos_of_forall hpos fun C hC hCp hJC => 𝒯'.leastNode_le
        (Finset.mem_filter.2 ⟨hC, hCp⟩) ?_
      rcases 𝒯.le_or_le_of_mem (𝒯.items_restrictNodes p hA) (𝒯.node_mem_items hC) hi
        (hJC.1 (by simp [joinCluster])) with h | h
      · refine ⟨h, ?_⟩
        rintro rfl
        exact hjA (hJC.1 (by simp [joinCluster]))
      · exact absurd (h.1 (hJC.1 (by simp [joinCluster]))) hjA
    have ei := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i)
      (leafCluster_le_joinCluster_left i j) hJE c
    have ej := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty j)
      (leafCluster_le_joinCluster_right i j) hJE c
    rw [hpt A hA rfl i hi] at ei
    rw [hpt B hB hup.symm j hj, ← heq, ← ei] at ej
    refine hc.2.2 i j hij ?_
    rw [pairOffset, smul_right_injective _ hr.ne' (add_left_cancel ej), sub_self]
  · intro A hA hA2 hup
    obtain ⟨i, hi⟩ := 𝒯'.items_nonempty_fst hA
    have hiA := 𝒯'.leafCluster_le_of_mem hA hi
    have hiw : i ∉ wall := fun hw => Bool.false_ne_true (hA2.symm.trans
      ((leafCluster_le_iff.1 hiA).2 hw))
    set E := 𝒯'.upperLevel A
    have hCE : ((({i}, true) : PointCluster P) : WithTop (PointCluster P)) ≤ E := by
      rcases 𝒯'.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, -, hQp, h, -⟩
      · exact le_top.trans_eq h.symm
      · exact (WithTop.coe_le_coe.2 (show (({i}, true) : PointCluster P) ≤ Q from
          ⟨by simpa using hQp.1.1 hi, (hup Q h).ge⟩)).trans_eq h.symm
    have hr : 0 < 𝒯.ratio (({i}, true) : PointCluster P) E c := by
      refine 𝒯.ratio_pos_of_forall hpos fun C hC hCp hiC => 𝒯'.leastNode_le
        (Finset.mem_filter.2 ⟨hC, hCp⟩) ?_
      have hC2 : C.2 = true := Bool.eq_true_of_true_le hiC.2
      rcases 𝒯.le_or_le_of_mem (𝒯.items_restrictNodes p hA) (𝒯.node_mem_items hC) hi
        (hiC.1 (Finset.mem_singleton_self i)) with h | h
      · exact ⟨h, fun he => Bool.false_ne_true (hA2.symm.trans (he ▸ hC2))⟩
      · have h2 := h.2
        rw [hC2, hA2] at h2
        exact absurd (Bool.eq_true_of_true_le h2) Bool.false_ne_true
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
      (𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i)
        (leafCluster_le_wallCluster (wall := wall) i) hCE c)
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
      (𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i) hiA
        (𝒯'.le_upperLevel A) c)
    have hsm : 𝒯.ratio A E c • 𝒯.offset (leafCluster wall i) (A : WithTop (PointCluster P)) c
        = 0 := by
      rcases 𝒯'.mem_items.1 hA with h | ⟨l, rfl⟩
      · have := h0 A h
        change 𝒯.ratio A E c = 0 at this
        rw [this, zero_smul]
      · obtain rfl : i = l := by simpa [leafCluster] using hi
        rw [offset_self, smul_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply,
      𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl, zero_add] at e1
    rw [hsm, add_zero] at e2
    rw [𝒯.placedPosition_restrictCoords, e2, ← e1]
    exact smul_pos hr (hc.2.1 i hiw)

end ModelTree

end QuantisationTheory.BVBFV

end
