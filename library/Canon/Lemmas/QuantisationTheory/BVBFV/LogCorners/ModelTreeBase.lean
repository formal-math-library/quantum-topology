/-
Model trees at vanishing scales.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeLimit

/-!
# Model trees at vanishing scales

When all scales of a tree vanish a point relative to a cluster of the tree has the position of the
child of the cluster which contains it.  So the coordinates are admissible exactly when children of
one cluster differ and free children of clusters bound to the hyperplane, and of the whole space,
are above it.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.offset_leafCluster_of_eq_zero`: the relative positions.
* `QuantisationTheory.BVBFV.ModelTree.isAdmissible_iff_of_eq_zero`: admissibility by children.
-/

open scoped ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ}

/-- A cluster with two points contains their least cluster. -/
theorem joinCluster_le {i j : P} {B : PointCluster P} (hi : leafCluster wall i ≤ B)
    (hj : leafCluster wall j ≤ B) : joinCluster wall i j ≤ B := by
  obtain ⟨hi1, hi2⟩ := leafCluster_le_iff.1 hi
  obtain ⟨hj1, hj2⟩ := leafCluster_le_iff.1 hj
  refine ⟨by simp [joinCluster, Finset.insert_subset_iff, hi1, hj1], Bool.le_iff_imp.2 fun h => ?_⟩
  simp only [joinCluster, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim hi2 hj2

namespace ModelTree

variable [Fintype P] (𝒯 : ModelTree P wall)

/-- A cluster of the tree, or the whole space. -/
def IsTreeLevel (E : WithTop (PointCluster P)) : Prop :=
  ∀ Q : PointCluster P, E = Q → Q ∈ 𝒯.nodes

theorem leafCluster_le_of_mem {A : PointCluster P} (hA : A ∈ 𝒯.items) {i : P} (hi : i ∈ A.1) :
    leafCluster wall i ≤ A :=
  leafCluster_le_iff.2 ⟨hi, 𝒯.eq_true_of_mem hA hi⟩

omit [Fintype P] in
theorem le_upperLevel (A : PointCluster P) : (A : WithTop (PointCluster P)) ≤ 𝒯.upperLevel A :=
  Finset.le_inf fun _ hB => WithTop.coe_le_coe.2 (Finset.mem_filter.1 hB).2.1

theorem upperLevel_spec {A : PointCluster P} (hA : A ∈ 𝒯.items) :
    (𝒯.upperLevel A = ⊤ ∧ ∀ B ∈ 𝒯.nodes, ¬(A ≤ B ∧ A ≠ B)) ∨
      ∃ Q ∈ 𝒯.nodes, (A ≤ Q ∧ A ≠ Q) ∧ 𝒯.upperLevel A = (Q : WithTop (PointCluster P)) ∧
        ∀ B ∈ 𝒯.nodes, A ≤ B ∧ A ≠ B → Q ≤ B := by
  obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
  exact 𝒯.leastNode_spec (p := fun B => A ≤ B ∧ A ≠ B) (i := i) fun B hB => hB.1.1 hi

theorem isTreeLevel_upperLevel {A : PointCluster P} (hA : A ∈ 𝒯.items) :
    𝒯.IsTreeLevel (𝒯.upperLevel A) := by
  intro Q hQ
  rcases 𝒯.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q', hQ', -, h, -⟩
  · exact absurd (hQ.symm.trans h) WithTop.coe_ne_top
  · exact WithTop.coe_inj.1 (h.symm.trans hQ) ▸ hQ'

theorem not_upperLevel_le {A : PointCluster P} (hA : A ∈ 𝒯.items) :
    ¬𝒯.upperLevel A ≤ (A : WithTop (PointCluster P)) := by
  rcases 𝒯.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, -, hQ, h, -⟩ <;> rw [h]
  · exact fun hle => WithTop.coe_ne_top (top_le_iff.1 hle)
  · exact fun hle => hQ.2 (le_antisymm hQ.1 (WithTop.coe_le_coe.1 hle))

/-- A point below a level is in one of its children. -/
theorem exists_child {E : WithTop (PointCluster P)} (hE : 𝒯.IsTreeLevel E) {i : P}
    (hi : (leafCluster wall i : WithTop (PointCluster P)) ≤ E)
    (hne : (leafCluster wall i : WithTop (PointCluster P)) ≠ E) :
    ∃ M ∈ 𝒯.items, leafCluster wall i ≤ M ∧ 𝒯.upperLevel M = E := by
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_maximal
    (s := 𝒯.items.filter fun A =>
      leafCluster wall i ≤ A ∧ ¬E ≤ (A : WithTop (PointCluster P)))
    ⟨leafCluster wall i, Finset.mem_filter.2 ⟨𝒯.leafCluster_mem_items i, le_rfl,
      fun h => hne (le_antisymm hi h)⟩⟩
  obtain ⟨hMi, hiM, hME⟩ := Finset.mem_filter.1 hM
  have hMle : (M : WithTop (PointCluster P)) ≤ E := by
    cases E with
    | top => exact le_top
    | coe Q =>
      rcases 𝒯.le_or_le_of_mem hMi (𝒯.node_mem_items (hE Q rfl))
        (hiM.1 (Finset.mem_singleton_self i))
        ((WithTop.coe_le_coe.1 hi).1 (Finset.mem_singleton_self i)) with h | h
      exacts [WithTop.coe_le_coe.2 h, absurd (WithTop.coe_le_coe.2 h) hME]
  refine ⟨M, hMi, hiM, le_antisymm ?_ ?_⟩
  · cases E with
    | top => exact le_top
    | coe Q =>
      exact 𝒯.leastNode_le (hE Q rfl) ⟨WithTop.coe_le_coe.1 hMle, fun he => hME (he ▸ le_rfl)⟩
  · rcases 𝒯.upperLevel_spec hMi with ⟨h, -⟩ | ⟨Q', hQ', hQ'p, h, -⟩ <;> rw [h]
    · exact le_top
    · by_contra hE'
      exact hQ'p.2 (le_antisymm hQ'p.1 (hMmax (Finset.mem_filter.2
        ⟨𝒯.node_mem_items hQ', hiM.trans hQ'p.1, hE'⟩) hQ'p.1))

/-- Of two children of one level none contains the other. -/
theorem not_le_of_upperLevel_eq {A B : PointCluster P} (hA : A ∈ 𝒯.items) (hB : B ∈ 𝒯.items)
    (hne : A ≠ B) (hup : 𝒯.upperLevel A = 𝒯.upperLevel B) : ¬A ≤ B := by
  intro hle
  rcases 𝒯.mem_items.1 hB with h | ⟨k, rfl⟩
  · exact 𝒯.not_upperLevel_le hB (hup ▸ 𝒯.leastNode_le h ⟨hle, hne⟩)
  · obtain ⟨a, ha⟩ := 𝒯.items_nonempty_fst hA
    obtain rfl : a = k := by simpa [leafCluster] using hle.1 ha
    exact hne (le_antisymm hle (𝒯.leafCluster_le_of_mem hA ha))

/-- Two children of one level have no point in common. -/
theorem notMem_of_upperLevel_eq {A B : PointCluster P} (hA : A ∈ 𝒯.items) (hB : B ∈ 𝒯.items)
    (hne : A ≠ B) (hup : 𝒯.upperLevel A = 𝒯.upperLevel B) {i : P} (hi : i ∈ A.1) : i ∉ B.1 := by
  intro hiB
  rcases 𝒯.le_or_le_of_mem hA hB hi hiB with h | h
  exacts [𝒯.not_le_of_upperLevel_eq hA hB hne hup h,
    𝒯.not_le_of_upperLevel_eq hB hA hne.symm hup.symm h]

variable {c : TreeCoords P n}

/-- **At vanishing scales** a point relative to a level has the position of the child with it. -/
theorem offset_leafCluster_of_eq_zero (hc : ∀ B ∈ 𝒯.nodes, c.1 B = 0) {M : PointCluster P}
    (hM : M ∈ 𝒯.items) {i : P} (hi : leafCluster wall i ≤ M) :
    𝒯.offset (leafCluster wall i) (𝒯.upperLevel M) c = placedPosition c M := by
  rw [← 𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty i) hi (𝒯.le_upperLevel M),
    𝒯.offset_upperLevel hM]
  rcases 𝒯.mem_items.1 hM with h | ⟨j, rfl⟩
  · rw [𝒯.ratio_upperLevel h, hc M h, zero_smul, add_zero]
  · obtain rfl : i = j := by simpa [leafCluster] using hi.1 (Finset.mem_singleton_self i)
    rw [offset_self, smul_zero, add_zero]

omit [Fintype P] in
/-- Between a cluster and the least cluster of the tree containing it nothing is scaled. -/
theorem ratio_leastNode (C : PointCluster P) :
    𝒯.ratio C (𝒯.leastNode fun B => C ≤ B) c = 1 :=
  Finset.prod_eq_one fun B hB => absurd hB fun hB' => by
    obtain ⟨hB, hCB, hEB⟩ := Finset.mem_filter.1 hB'
    exact hEB (𝒯.leastNode_le hB hCB)

omit [Fintype P] in
theorem coe_le_leastNode (C : PointCluster P) :
    (C : WithTop (PointCluster P)) ≤ 𝒯.leastNode fun B => C ≤ B :=
  Finset.le_inf fun _ hB => WithTop.coe_le_coe.2 (Finset.mem_filter.1 hB).2

/-- A point relative to a cluster with it, up to the centre of the cluster, is a point relative to
the least level containing the cluster. -/
theorem offset_leastNode {i : P} {C : PointCluster P} (hi : leafCluster wall i ≤ C) :
    𝒯.offset C (𝒯.leastNode fun B => C ≤ B) c +
        𝒯.offset (leafCluster wall i) (C : WithTop (PointCluster P)) c =
      𝒯.offset (leafCluster wall i) (𝒯.leastNode fun B => C ≤ B) c := by
  have e := 𝒯.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i) hi
    (𝒯.coe_le_leastNode C) c
  rw [𝒯.ratio_leastNode C, one_smul] at e
  exact e

/-- The least level with a cluster of at least two items of points below it has a child with each
point. -/
theorem exists_child_leastNode {i : P} {C : PointCluster P} (hi : leafCluster wall i ≤ C)
    (hne : leafCluster wall i ≠ C) :
    ∃ M ∈ 𝒯.items, leafCluster wall i ≤ M ∧
      𝒯.upperLevel M = 𝒯.leastNode (fun B => C ≤ B) ∧ ¬C ≤ M := by
  have hiC : i ∈ C.1 := hi.1 (Finset.mem_singleton_self i)
  have hCE := 𝒯.coe_le_leastNode C
  have hlevel : 𝒯.IsTreeLevel (𝒯.leastNode fun B => C ≤ B) := by
    intro Q hQ
    rcases 𝒯.leastNode_spec (p := fun B => C ≤ B) (i := i) (fun B hB => hB.1 hiC) with
      ⟨h, -⟩ | ⟨Q', hQ', -, h, -⟩
    · exact absurd (hQ.symm.trans h) WithTop.coe_ne_top
    · exact WithTop.coe_inj.1 (h.symm.trans hQ) ▸ hQ'
  obtain ⟨M, hM, hiM, hup⟩ := 𝒯.exists_child hlevel
    ((WithTop.coe_le_coe.2 hi).trans hCE) fun he =>
      hne (le_antisymm hi (WithTop.coe_le_coe.1 (he.symm ▸ hCE)))
  refine ⟨M, hM, hiM, hup, fun hCM => ?_⟩
  rcases 𝒯.mem_items.1 hM with h | ⟨j, rfl⟩
  · exact 𝒯.not_upperLevel_le hM (hup ▸ 𝒯.leastNode_le h hCM)
  · obtain rfl : i = j := by simpa [leafCluster] using hiM.1 (Finset.mem_singleton_self i)
    exact hne (le_antisymm hi hCM)

/-- **Admissibility at vanishing scales**: children of one level differ and free children of
levels bound to the hyperplane are above it. -/
theorem isAdmissible_iff_of_eq_zero (hc : ∀ B ∈ 𝒯.nodes, c.1 B = 0) :
    𝒯.IsAdmissible c ↔
      (∀ A ∈ 𝒯.items, ∀ B ∈ 𝒯.items, A ≠ B → 𝒯.upperLevel A = 𝒯.upperLevel B →
          placedPosition c A ≠ placedPosition c B) ∧
        ∀ A ∈ 𝒯.items, A.2 = false →
          (∀ Q : PointCluster P, 𝒯.upperLevel A = Q → Q.2 = true) →
          0 < placedPosition c A 0 := by
  constructor
  · rintro ⟨-, hh, hp⟩
    constructor
    · intro A hA B hB hne hup heq
      obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
      obtain ⟨j, hj⟩ := 𝒯.items_nonempty_fst hB
      have hjA : j ∉ A.1 := 𝒯.notMem_of_upperLevel_eq hB hA hne.symm hup.symm hj
      have hij : i ≠ j := fun h => hjA (h ▸ hi)
      refine hp i j hij ?_
      have hiA := 𝒯.leafCluster_le_of_mem hA hi
      have hjB := 𝒯.leafCluster_le_of_mem hB hj
      have hE : 𝒯.leastNode (fun C => joinCluster wall i j ≤ C) = 𝒯.upperLevel A := by
        refine le_antisymm ?_ (Finset.le_inf fun C hC => ?_)
        · rcases 𝒯.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩ <;> rw [h]
          · exact le_top
          · refine 𝒯.leastNode_le hQ (joinCluster_le (hiA.trans hQp.1) (hjB.trans ?_))
            exact WithTop.coe_le_coe.1 (h ▸ hup ▸ 𝒯.le_upperLevel B)
        · obtain ⟨hCn, hjC⟩ := Finset.mem_filter.1 hC
          refine 𝒯.leastNode_le hCn ?_
          have hiC : i ∈ C.1 := hjC.1 (by simp [joinCluster])
          rcases 𝒯.le_or_le_of_mem hA (𝒯.node_mem_items hCn) hi hiC with h | h
          · refine ⟨h, ?_⟩
            rintro rfl
            exact hjA (hjC.1 (by simp [joinCluster]))
          · exact absurd (h.1 (hjC.1 (by simp [joinCluster]))) hjA
      have ei := 𝒯.offset_leastNode (c := c) (leafCluster_le_joinCluster_left (wall := wall) i j)
      have ej := 𝒯.offset_leastNode (c := c) (leafCluster_le_joinCluster_right (wall := wall) i j)
      rw [hE, 𝒯.offset_leafCluster_of_eq_zero hc hA hiA] at ei
      rw [hE, hup, 𝒯.offset_leafCluster_of_eq_zero hc hB hjB, ← hup, ← heq, ← ei] at ej
      rw [pairOffset, add_left_cancel ej, sub_self]
    · intro A hA hA2 hup
      obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
      have hiA := 𝒯.leafCluster_le_of_mem hA hi
      have hiw : i ∉ wall := fun hw => Bool.false_ne_true (hA2.symm.trans
        ((leafCluster_le_iff.1 hiA).2 hw))
      have hpos := hh i hiw
      have hE : 𝒯.leastNode (fun C => (({i}, true) : PointCluster P) ≤ C) = 𝒯.upperLevel A := by
        refine le_antisymm ?_ (Finset.le_inf fun C hC => ?_)
        · rcases 𝒯.upperLevel_spec hA with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩ <;> rw [h]
          · exact le_top
          · exact 𝒯.leastNode_le hQ ⟨by simpa using hQp.1.1 hi, (hup Q h).ge⟩
        · obtain ⟨hCn, hiC⟩ := Finset.mem_filter.1 hC
          refine 𝒯.leastNode_le hCn ?_
          have hC2 : C.2 = true := Bool.eq_true_of_true_le hiC.2
          rcases 𝒯.le_or_le_of_mem hA (𝒯.node_mem_items hCn) hi
            (hiC.1 (Finset.mem_singleton_self i)) with h | h
          · exact ⟨h, fun he => Bool.false_ne_true (hA2.symm.trans (he ▸ hC2))⟩
          · have h2 := h.2
            rw [hC2, hA2] at h2
            exact absurd (Bool.eq_true_of_true_le h2) Bool.false_ne_true
      have e := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
        (𝒯.offset_leastNode (c := c) (leafCluster_le_wallCluster (wall := wall) i))
      simp only [hE, 𝒯.offset_leafCluster_of_eq_zero hc hA hiA, PiLp.add_apply,
        𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl, zero_add] at e
      rwa [heightOffset, e] at hpos
  · rintro ⟨hdiff, hup⟩
    refine ⟨fun B hB => (hc B hB).ge, fun i hi => ?_, fun i j hij => ?_⟩
    · have hne : leafCluster wall i ≠ (({i}, true) : PointCluster P) := by simp [leafCluster, hi]
      obtain ⟨M, hM, hiM, hMup, hnle⟩ :=
        𝒯.exists_child_leastNode (leafCluster_le_wallCluster i) hne
      have e := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
        (𝒯.offset_leastNode (c := c) (leafCluster_le_wallCluster (wall := wall) i))
      simp only [← hMup, 𝒯.offset_leafCluster_of_eq_zero hc hM hiM, PiLp.add_apply,
        𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl, zero_add] at e
      rw [heightOffset, e]
      have hM2 : M.2 = false := by
        by_contra h
        exact hnle ⟨by simpa [leafCluster] using hiM.1, by simp_all⟩
      refine hup M hM hM2 fun Q hQ => ?_
      rcases 𝒯.leastNode_spec (p := fun B => (({i}, true) : PointCluster P) ≤ B) (i := i)
        (fun B hB => hB.1 (Finset.mem_singleton_self i)) with ⟨h, -⟩ | ⟨Q', -, hQ'p, h, -⟩
      · exact absurd (hQ.symm.trans (hMup.trans h)) WithTop.coe_ne_top
      · exact WithTop.coe_inj.1 (hQ.symm.trans (hMup.trans h)) ▸ Bool.eq_true_of_true_le hQ'p.2
    · intro h0
      have hnei : leafCluster wall i ≠ joinCluster wall i j := fun h => hij <| by
        have : j ∈ (leafCluster wall i).1 := h ▸ by simp [joinCluster]
        simpa [leafCluster, eq_comm] using this
      have hnej : leafCluster wall j ≠ joinCluster wall i j := fun h => hij <| by
        have : i ∈ (leafCluster wall j).1 := h ▸ by simp [joinCluster]
        simpa [leafCluster] using this
      obtain ⟨M, hM, hiM, hMup, hnM⟩ :=
        𝒯.exists_child_leastNode (leafCluster_le_joinCluster_left i j) hnei
      obtain ⟨M', hM', hjM', hM'up, -⟩ :=
        𝒯.exists_child_leastNode (leafCluster_le_joinCluster_right i j) hnej
      refine hdiff M hM M' hM' (fun he => hnM (joinCluster_le hiM (he ▸ hjM')))
        (hMup.trans hM'up.symm) ?_
      have ei := 𝒯.offset_leastNode (c := c) (leafCluster_le_joinCluster_left (wall := wall) i j)
      have ej := 𝒯.offset_leastNode (c := c) (leafCluster_le_joinCluster_right (wall := wall) i j)
      rw [← hMup, 𝒯.offset_leafCluster_of_eq_zero hc hM hiM, hMup] at ei
      rw [← hM'up, 𝒯.offset_leafCluster_of_eq_zero hc hM' hjM', hM'up] at ej
      rw [pairOffset, sub_eq_zero] at h0
      rw [← ei, ← ej, h0]

end ModelTree

end QuantisationTheory.BVBFV

end
