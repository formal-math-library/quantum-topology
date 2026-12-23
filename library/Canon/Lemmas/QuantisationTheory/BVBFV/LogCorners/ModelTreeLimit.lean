/-
The tree of a limit of configurations and its coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeShape

/-!
# The tree of a limit of configurations

Compatible positions and shapes determine a tree: its clusters are the proper clusters which are
collapsed in the positions and in the shape of every larger cluster.  The coordinates of this tree
are polynomials on the whole space of positions and shapes, which give back the points of every
configuration, and at the limit itself they are admissible with all scales zero.  So near every
limit of configurations they are a smooth left inverse of the positions in tree coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.IsShapeSystem.tree`: the tree of compatible shapes.
* `QuantisationTheory.BVBFV.ModelTree.shapeCoords`: the coordinates of a tree read from shapes.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.position_shapeCoords`: they give back a configuration.
* `QuantisationTheory.BVBFV.IsShapeSystem.isAdmissible_shapeCoords`: they are admissible at the
  limit.
* `QuantisationTheory.BVBFV.exists_modelTree_of_mem_closure`: every limit of configurations has a
  tree with such coordinates.
-/

open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type*} [DecidableEq P] [Fintype P] {wall : Finset P} {n : ℕ}

namespace ModelTree

variable (𝒯 : ModelTree P wall)

omit [Fintype P] in
theorem isProperCluster_of_mem {B : PointCluster P} (hB : B ∈ 𝒯.nodes) :
    IsProperCluster wall B :=
  ⟨𝒯.nonempty_fst B hB, 𝒯.free_disjoint_wall B hB, fun i h => 𝒯.ne_leaf i (h ▸ hB)⟩

/-- The least cluster of the tree satisfying `p`, or the whole space. -/
def leastNode (p : PointCluster P → Prop) [DecidablePred p] : WithTop (PointCluster P) :=
  (𝒯.nodes.filter p).inf fun B => (B : WithTop (PointCluster P))

omit [Fintype P] in
theorem leastNode_le {p : PointCluster P → Prop} [DecidablePred p] {B : PointCluster P}
    (hB : B ∈ 𝒯.nodes) (h : p B) : 𝒯.leastNode p ≤ B :=
  Finset.inf_le (Finset.mem_filter.2 ⟨hB, h⟩)

/-- If the clusters with `p` have a point in common, the least of them is one of them. -/
theorem leastNode_spec {p : PointCluster P → Prop} [DecidablePred p] {i : P}
    (hp : ∀ B, p B → i ∈ B.1) :
    (𝒯.leastNode p = ⊤ ∧ ∀ B ∈ 𝒯.nodes, ¬p B) ∨
      ∃ Q ∈ 𝒯.nodes, p Q ∧ 𝒯.leastNode p = (Q : WithTop (PointCluster P)) ∧
        ∀ B ∈ 𝒯.nodes, p B → Q ≤ B := by
  rcases (𝒯.nodes.filter p).eq_empty_or_nonempty with h | h
  · exact Or.inl ⟨by simp [leastNode, h], fun B hB hpB =>
      Finset.notMem_empty B (h ▸ Finset.mem_filter.2 ⟨hB, hpB⟩)⟩
  · obtain ⟨Q, hQ, hmin⟩ := Finset.exists_minimal h
    obtain ⟨hQn, hQp⟩ := Finset.mem_filter.1 hQ
    have hall : ∀ B ∈ 𝒯.nodes, p B → Q ≤ B := fun B hB hpB => by
      rcases 𝒯.le_or_le_of_mem (𝒯.node_mem_items hQn) (𝒯.node_mem_items hB) (hp Q hQp)
        (hp B hpB) with h' | h'
      exacts [h', hmin (Finset.mem_filter.2 ⟨hB, hpB⟩) h']
    refine Or.inr ⟨Q, hQn, hQp, le_antisymm (𝒯.leastNode_le hQn hQp)
      (Finset.le_inf fun B hB => WithTop.coe_le_coe.2 ?_), hall⟩
    exact hall B (Finset.mem_filter.1 hB).1 (Finset.mem_filter.1 hB).2

/-- The next larger cluster of the tree, or the whole space. -/
def upperLevel (A : PointCluster P) : WithTop (PointCluster P) :=
  𝒯.leastNode fun B => A ≤ B ∧ A ≠ B

/-- The coordinates of the tree read from positions and shapes. -/
def shapeCoords (z : HalfBlowup P n) : TreeCoords P n :=
  (fun A => shapeFactor z A (shapeAt z (𝒯.upperLevel A)),
    fun A => clusterCentre A (shapeAt z (𝒯.upperLevel A)))

theorem contDiff_shapeCoords : ContDiff ℝ ∞ (𝒯.shapeCoords (n := n)) :=
  (contDiff_pi.2 fun A => contDiff_shapeFactor A _).prodMk
    (contDiff_pi.2 fun A => (contDiff_clusterCentre A).comp (contDiff_shapeAt _))

theorem placedPosition_shapeCoords (z : HalfBlowup P n) (A : PointCluster P) :
    placedPosition (𝒯.shapeCoords z) A = clusterCentre A (shapeAt z (𝒯.upperLevel A)) := by
  cases h : A.2
  · simp [placedPosition, shapeCoords, h]
  · simp [placedPosition, shapeCoords, h, hyperplaneProjection_eq_self,
      clusterCentre_apply_zero h]

/-- An item relative to the next larger cluster. -/
theorem offset_upperLevel {A : PointCluster P} (hA : A ∈ 𝒯.items) (c : TreeCoords P n) :
    𝒯.offset A (𝒯.upperLevel A) c = placedPosition c A := by
  obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
  have e : 𝒯.items.filter (fun B => A ≤ B ∧ ¬𝒯.upperLevel A ≤ (B : WithTop (PointCluster P))) =
      {A} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hB, hAB, hup⟩
      by_contra hne
      refine hup (𝒯.leastNode_le ?_ ⟨hAB, Ne.symm hne⟩)
      rcases 𝒯.mem_items.1 hB with h | ⟨j, rfl⟩
      · exact h
      exfalso
      have hij : i = j := by simpa [leafCluster] using hAB.1 hi
      subst hij
      have h1 : A.1 = {i} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hi, fun k hk => by simpa [leafCluster] using hAB.1 hk⟩
      refine hne (le_antisymm ?_ hAB)
      exact leafCluster_le_iff.2 ⟨hi, 𝒯.eq_true_of_mem hA hi⟩
    · rintro rfl
      refine ⟨hA, le_rfl, ?_⟩
      rcases 𝒯.leastNode_spec (p := fun C => B ≤ C ∧ B ≠ C) (i := i) (fun C hC => hC.1.1 hi) with
        ⟨h, -⟩ | ⟨Q, -, hQ, h, -⟩
      · simp [upperLevel, h]
      · simp only [upperLevel, h, WithTop.coe_le_coe]
        exact fun hle => hQ.2 (le_antisymm hQ.1 hle)
  rw [offset, e, Finset.sum_singleton, Finset.prod_eq_one, one_smul]
  intro B hB
  obtain ⟨hB, hAB, hup⟩ := Finset.mem_filter.1 hB
  exact absurd (𝒯.leastNode_le (p := fun C => A ≤ C ∧ A ≠ C) hB hAB) hup

/-- A cluster of the tree relative to the next larger one. -/
theorem ratio_upperLevel {A : PointCluster P} (hA : A ∈ 𝒯.nodes) (c : TreeCoords P n) :
    𝒯.ratio A (𝒯.upperLevel A) c = c.1 A := by
  obtain ⟨i, hi⟩ := 𝒯.nonempty_fst A hA
  refine Finset.prod_eq_single_of_mem A (Finset.mem_filter.2 ⟨hA, le_rfl, ?_⟩) fun B hB hne => ?_
  · rcases 𝒯.leastNode_spec (p := fun C => A ≤ C ∧ A ≠ C) (i := i) (fun C hC => hC.1.1 hi) with
      ⟨h, -⟩ | ⟨Q, -, hQ, h, -⟩
    · simp [upperLevel, h]
    · simp only [upperLevel, h, WithTop.coe_le_coe]
      exact fun hle => hQ.2 (le_antisymm hQ.1 hle)
  · obtain ⟨hB, hAB, hup⟩ := Finset.mem_filter.1 hB
    exact absurd (𝒯.leastNode_le (p := fun C => A ≤ C ∧ A ≠ C) hB ⟨hAB, hne.symm⟩) hup

/-- The coordinates read from a configuration have its radii and centres. -/
theorem offset_shapeCoords {x : P → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : IsHalfConfiguration wall x) {A : PointCluster P} (hA : A ∈ 𝒯.items) :
    𝒯.offset A ⊤ (𝒯.shapeCoords (halfBlowupMap x)) = clusterCentre A x ∧
      (A ∈ 𝒯.nodes → 𝒯.ratio A ⊤ (𝒯.shapeCoords (halfBlowupMap x)) = clusterRadius A x) := by
  induction A using WellFoundedGT.induction with
  | ind A ih =>
    obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
    set c := 𝒯.shapeCoords (halfBlowupMap x)
    have hoff := (𝒯.offset_upperLevel hA c).trans (𝒯.placedPosition_shapeCoords _ A)
    rcases 𝒯.leastNode_spec (p := fun C => A ≤ C ∧ A ≠ C) (i := i) (fun C hC => hC.1.1 hi) with
      ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩
    · have h' : 𝒯.upperLevel A = ⊤ := h
      rw [h'] at hoff
      refine ⟨hoff, fun hAn => ?_⟩
      have hr := 𝒯.ratio_upperLevel hAn c
      rw [h'] at hr
      rw [hr]
      change shapeFactor _ A (shapeAt _ (𝒯.upperLevel A)) = _
      rw [h']
      exact (shapeFactor_halfBlowupMap x (v := x) (one_smul ℝ _).symm).trans (one_mul _)
    · have h' : 𝒯.upperLevel A = (Q : WithTop (PointCluster P)) := h
      obtain ⟨ihc, ihr⟩ := ih Q (lt_of_le_of_ne hQp.1 hQp.2) (𝒯.node_mem_items hQ)
      rw [h'] at hoff
      have hQR := clusterRadius_pos (𝒯.isProperCluster_of_mem hQ) hx
      have hsh : shapeAt (halfBlowupMap x) (Q : WithTop (PointCluster P)) =
          (clusterRadius Q x)⁻¹ • relativePositions Q x := rfl
      refine ⟨?_, fun hAn => ?_⟩
      · rw [← 𝒯.offset_add_ratio_smul_offset ⟨i, hi⟩ hQp.1 le_top c, ihc, ihr hQ, hoff, hsh,
          clusterCentre_smul, smul_smul, mul_inv_cancel₀ hQR.ne', one_smul,
          clusterCentre_sub ⟨i, hi⟩ (b := clusterCentre Q x) (v := x)
            (w := relativePositions Q x)
            (fun hA2 => clusterCentre_apply_zero (Bool.eq_true_of_true_le (hA2 ▸ hQp.1.2)) x)
            fun j hj => if_pos (hQp.1.1 hj)]
        abel
      · have hr := 𝒯.ratio_upperLevel hAn c
        rw [h'] at hr
        rw [← 𝒯.ratio_mul_ratio hQp.1 le_top c, ihr hQ, hr]
        change shapeFactor _ A (shapeAt _ (𝒯.upperLevel A)) * _ = _
        rw [h', hsh, shapeFactor_halfBlowupMap x (a := (clusterRadius Q x)⁻¹)
          (by rw [relativePositions_smul, relativePositions_relativePositions ⟨i, hi⟩ hQp.1])]
        field_simp

/-- **The coordinates read from a configuration give it back.** -/
theorem position_shapeCoords {x : P → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : IsHalfConfiguration wall x) :
    𝒯.position (𝒯.shapeCoords (halfBlowupMap x)) = x := by
  funext i
  rw [position, (𝒯.offset_shapeCoords hx (𝒯.leafCluster_mem_items i)).1]
  exact clusterCentre_eq_of_forall (Finset.singleton_nonempty i)
    (fun h => hx.2.1 i (by simpa [leafCluster] using h))
    fun j hj => by simp [leafCluster] at hj; rw [hj]

/-- The scales read from a configuration are positive. -/
theorem shapeCoords_pos {x : P → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : IsHalfConfiguration wall x) {B : PointCluster P} (hB : B ∈ 𝒯.nodes) :
    0 < (𝒯.shapeCoords (halfBlowupMap x)).1 B := by
  obtain ⟨i, hi⟩ := 𝒯.nonempty_fst B hB
  have hR := clusterRadius_pos (𝒯.isProperCluster_of_mem hB) hx
  change 0 < shapeFactor _ B (shapeAt _ (𝒯.upperLevel B))
  rcases 𝒯.leastNode_spec (p := fun C => B ≤ C ∧ B ≠ C) (i := i) (fun C hC => hC.1.1 hi) with
    ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩
  · rw [upperLevel, h]
    exact hR.trans_eq ((shapeFactor_halfBlowupMap x (v := x) (one_smul ℝ _).symm).trans
      (one_mul _)).symm
  · rw [upperLevel, h, shapeFactor_halfBlowupMap x (a := (clusterRadius Q x)⁻¹)
      (by
        change relativePositions B ((clusterRadius Q x)⁻¹ • relativePositions Q x) = _
        rw [relativePositions_smul, relativePositions_relativePositions ⟨i, hi⟩ hQp.1])]
    exact mul_pos (inv_pos.2 (clusterRadius_pos (𝒯.isProperCluster_of_mem hQ) hx)) hR

end ModelTree

namespace IsShapeSystem

variable {z : HalfBlowup P n} (hz : IsShapeSystem wall z)

open Classical in
/-- The clusters of the tree of compatible shapes. -/
def collapsedClusters (wall : Finset P) (z : HalfBlowup P n) : Finset (PointCluster P) :=
  Finset.univ.filter fun C => IsProperCluster wall C ∧ relativePositions C z.1 = 0 ∧
    ∀ E, IsProperCluster wall E → C ≤ E → C ≠ E → relativePositions C (z.2 E) = 0

theorem mem_collapsedClusters {C : PointCluster P} :
    C ∈ collapsedClusters wall z ↔ IsProperCluster wall C ∧ relativePositions C z.1 = 0 ∧
      ∀ E, IsProperCluster wall E → C ≤ E → C ≠ E → relativePositions C (z.2 E) = 0 := by
  classical
  simp [collapsedClusters]

include hz in
/-- The shape of a proper cluster is not collapsed on it. -/
theorem relativePositions_shape_ne_zero {C : PointCluster P} (hC : IsProperCluster wall C) :
    relativePositions C (z.2 C) ≠ 0 := by
  intro h0
  have := hz.normalised C hC
  rw [← hz.centred C hC, h0] at this
  simp at this

include hz in
theorem nested_collapsedClusters {B C : PointCluster P} (hB : B ∈ collapsedClusters wall z)
    (hC : C ∈ collapsedClusters wall z) : B ≤ C ∨ C ≤ B ∨ Disjoint B.1 C.1 := by
  by_cases hd : Disjoint B.1 C.1
  · exact Or.inr (Or.inr hd)
  obtain ⟨hBp, -, hB'⟩ := mem_collapsedClusters.1 hB
  obtain ⟨hCp, -, hC'⟩ := mem_collapsedClusters.1 hC
  obtain ⟨i, hiB, hiC⟩ := Finset.not_disjoint_iff.1 hd
  set U : PointCluster P := B ⊔ C
  by_cases hBU : B = U
  · exact Or.inr (Or.inl (hBU ▸ le_sup_right))
  by_cases hCU : C = U
  · exact Or.inl (hCU ▸ le_sup_left)
  have hU1 : U.1 = B.1 ∪ C.1 := rfl
  have hUp : IsProperCluster wall U := hBp.mono le_sup_left fun h => by
    have hb : B.2 = false ∧ C.2 = false := by
      have : (B.2 || C.2) = false := h
      simpa [Bool.or_eq_false_iff] using this
    rw [hU1]
    exact Finset.disjoint_union_left.2 ⟨hBp.2.1 hb.1, hCp.2.1 hb.2⟩
  obtain ⟨a, ha, hBa⟩ := (relativePositions_eq_zero_iff hBp.1).1
    (hB' U hUp le_sup_left hBU)
  obtain ⟨b, hb, hCb⟩ := (relativePositions_eq_zero_iff hCp.1).1
    (hC' U hUp le_sup_right hCU)
  have hab : a = b := (hBa i hiB).symm.trans (hCb i hiC)
  refine absurd ((relativePositions_eq_zero_iff hUp.1).2 ⟨a, fun h => ?_, fun j hj => ?_⟩)
    (hz.relativePositions_shape_ne_zero hUp)
  · have : (B.2 || C.2) = true := h
    rcases Bool.or_eq_true_iff.1 this with h' | h'
    exacts [ha h', hab ▸ hb h']
  · rw [hU1, Finset.mem_union] at hj
    rcases hj with h' | h'
    exacts [hBa j h', (hCb j h').trans hab.symm]

include hz in
/-- **The tree of compatible shapes.** -/
def tree : ModelTree P wall where
  nodes := collapsedClusters wall z
  nonempty_fst _ hB := (mem_collapsedClusters.1 hB).1.1
  nested _ hB _ hC := hz.nested_collapsedClusters hB hC
  free_disjoint_wall _ hB := (mem_collapsedClusters.1 hB).1.2.1
  ne_leaf i hi := (mem_collapsedClusters.1 hi).1.2.2 i rfl

omit [Fintype P] in
theorem isLevel_top : IsLevel wall (⊤ : WithTop (PointCluster P)) :=
  fun _ h => absurd h.symm WithTop.coe_ne_top

include hz in
/-- An item is collapsed in the shape of a larger cluster of the tree. -/
theorem relativePositions_shapeAt_eq_zero {B : PointCluster P} (hB : B ∈ hz.tree.nodes)
    {E : WithTop (PointCluster P)} (hE : IsLevel wall E) (hle : (B : WithTop (PointCluster P)) ≤ E)
    (hne : (B : WithTop (PointCluster P)) ≠ E) : relativePositions B (shapeAt z E) = 0 := by
  obtain ⟨-, hX, hall⟩ := mem_collapsedClusters.1 hB
  cases E with
  | top => exact hX
  | coe E => exact hall E (hE E rfl) (WithTop.coe_le_coe.1 hle) fun h => hne (h ▸ rfl)

include hz in
/-- A cluster collapsed in a level, with no larger one below that level, is in the tree. -/
theorem mem_tree_of_maximal {E : WithTop (PointCluster P)} (hE : IsLevel wall E)
    (hEt : ∀ Q : PointCluster P, E = Q → Q ∈ hz.tree.nodes) {Z : PointCluster P}
    (hZ : IsProperCluster wall Z) (hZE : (Z : WithTop (PointCluster P)) ≤ E)
    (hcol : relativePositions Z (shapeAt z E) = 0)
    (hmax : ∀ C : PointCluster P, Z ≤ C → (C : WithTop (PointCluster P)) ≤ E →
      relativePositions C (shapeAt z E) = 0 → C ≤ Z) : Z ∈ hz.tree.nodes := by
  have below : ∀ C, IsProperCluster wall C → Z ≤ C → Z ≠ C → (C : WithTop (PointCluster P)) ≤ E →
      relativePositions Z (z.2 C) = 0 := by
    intro C hC hZC hne hCE
    have h := hz.restrict C hC E hE hCE
    have hρ : shapeFactor z C (shapeAt z E) ≠ 0 := fun h0 => hne (le_antisymm hZC
      (hmax C hZC hCE (by rw [h, h0, zero_smul])))
    have h2 := congrArg (relativePositions Z) h
    rw [relativePositions_relativePositions hZ.1 hZC, hcol, relativePositions_smul] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left hρ
  cases E with
  | top => exact mem_collapsedClusters.2 ⟨hZ, hcol, fun C hC h hne => below C hC h hne le_top⟩
  | coe Q =>
    have hQ := hEt Q rfl
    obtain ⟨hQp, hQX, -⟩ := mem_collapsedClusters.1 hQ
    have hZQ := WithTop.coe_le_coe.1 hZE
    refine mem_collapsedClusters.2 ⟨hZ, relativePositions_eq_zero_of_le hZ.1 hZQ hQX,
      fun C hC hZC hne => ?_⟩
    by_cases hCQ : C ≤ Q
    · exact below C hC hZC hne (WithTop.coe_le_coe.2 hCQ)
    set U : PointCluster P := C ⊔ Q
    have hUp : IsProperCluster wall U := hQp.mono le_sup_right fun h => by
      have hb : C.2 = false ∧ Q.2 = false := by
        have : (C.2 || Q.2) = false := h
        simpa [Bool.or_eq_false_iff] using this
      change Disjoint (C.1 ∪ Q.1) wall
      exact Finset.disjoint_union_left.2 ⟨hC.2.1 hb.1, hQp.2.1 hb.2⟩
    have hQU : Q ≠ U := fun h => hCQ (h ▸ le_sup_left)
    have hlevel : IsLevel wall (U : WithTop (PointCluster P)) := fun _ h =>
      WithTop.coe_inj.1 h ▸ hUp
    have hcolQ : relativePositions Q (z.2 U) = 0 :=
      (mem_collapsedClusters.1 hQ).2.2 U hUp le_sup_right hQU
    have h := hz.restrict C hC U hlevel (WithTop.coe_le_coe.2 le_sup_left)
    change relativePositions C (z.2 U) = shapeFactor z C (z.2 U) • z.2 C at h
    rcases eq_or_ne (shapeFactor z C (z.2 U)) 0 with hρ | hρ
    · exfalso
      obtain ⟨a, ha, hCa⟩ := (relativePositions_eq_zero_iff hC.1).1
        (by rw [h, hρ, zero_smul] : relativePositions C (z.2 U) = 0)
      obtain ⟨b, hb, hQb⟩ := (relativePositions_eq_zero_iff hQp.1).1 hcolQ
      obtain ⟨i, hi⟩ := hZ.1
      have hab : a = b := (hCa i (hZC.1 hi)).symm.trans (hQb i (hZQ.1 hi))
      refine hz.relativePositions_shape_ne_zero hUp ((relativePositions_eq_zero_iff hUp.1).2
        ⟨a, fun h' => ?_, fun j hj => ?_⟩)
      · have : (C.2 || Q.2) = true := h'
        rcases Bool.or_eq_true_iff.1 this with h'' | h''
        exacts [ha h'', hab ▸ hb h'']
      · rcases Finset.mem_union.1 (show j ∈ C.1 ∪ Q.1 from hj) with h'' | h''
        exacts [hCa j h'', (hQb j h'').trans hab.symm]
    · have h2 := congrArg (relativePositions Z) h
      rw [relativePositions_relativePositions hZ.1 hZC, relativePositions_smul,
        relativePositions_eq_zero_of_le hZ.1 hZQ hcolQ] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left hρ

include hz in
/-- At the limit all relative scales vanish. -/
theorem shapeCoords_eq_zero {B : PointCluster P} (hB : B ∈ hz.tree.nodes) :
    (hz.tree.shapeCoords z).1 B = 0 := by
  obtain ⟨i, hi⟩ := hz.tree.nonempty_fst B hB
  have h0 : relativePositions B (shapeAt z (hz.tree.upperLevel B)) = 0 := by
    rcases hz.tree.leastNode_spec (p := fun C => B ≤ C ∧ B ≠ C) (i := i)
      (fun C hC => hC.1.1 hi) with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩
    · rw [ModelTree.upperLevel, h]
      exact hz.relativePositions_shapeAt_eq_zero hB isLevel_top le_top WithTop.coe_ne_top
    · rw [ModelTree.upperLevel, h]
      exact hz.relativePositions_shapeAt_eq_zero hB
        (fun C hC => WithTop.coe_inj.1 hC ▸ hz.tree.isProperCluster_of_mem hQ)
        (WithTop.coe_le_coe.2 hQp.1) fun he => hQp.2 (WithTop.coe_inj.1 he)
  simp [ModelTree.shapeCoords, shapeFactor, h0]

include hz in
/-- At the limit a point relative to a larger cluster of the tree has the position of its shape. -/
theorem offset_leafCluster {E : WithTop (PointCluster P)} {i : P}
    (hEt : ∀ Q : PointCluster P, E = Q → Q ∈ hz.tree.nodes)
    (hiE : (leafCluster wall i : WithTop (PointCluster P)) ≤ E)
    (hne : (leafCluster wall i : WithTop (PointCluster P)) ≠ E) :
    hz.tree.offset (leafCluster wall i) E (hz.tree.shapeCoords z) = shapeAt z E i := by
  have hE : IsLevel wall E := fun Q h => hz.tree.isProperCluster_of_mem (hEt Q h)
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_maximal
    (s := hz.tree.items.filter fun A =>
      leafCluster wall i ≤ A ∧ ¬E ≤ (A : WithTop (PointCluster P)))
    ⟨leafCluster wall i, Finset.mem_filter.2 ⟨hz.tree.leafCluster_mem_items i, le_rfl,
      fun h => hne (le_antisymm hiE h)⟩⟩
  obtain ⟨hMi, hiM, hME⟩ := Finset.mem_filter.1 hM
  have hi : i ∈ M.1 := hiM.1 (Finset.mem_singleton_self i)
  have hMle : (M : WithTop (PointCluster P)) ≤ E := by
    cases E with
    | top => exact le_top
    | coe Q =>
      rcases hz.tree.le_or_le_of_mem hMi (hz.tree.node_mem_items (hEt Q rfl)) hi
        ((WithTop.coe_le_coe.1 hiE).1 (Finset.mem_singleton_self i)) with h | h
      exacts [WithTop.coe_le_coe.2 h, absurd (WithTop.coe_le_coe.2 h) hME]
  have hup : hz.tree.upperLevel M = E := by
    rcases hz.tree.leastNode_spec (p := fun C => M ≤ C ∧ M ≠ C) (i := i)
      (fun C hC => hC.1.1 hi) with ⟨h, hno⟩ | ⟨Q', hQ', hQ'p, h, hall⟩
    · rw [ModelTree.upperLevel, h]
      cases E with
      | top => rfl
      | coe Q =>
        exact (hno Q (hEt Q rfl) ⟨WithTop.coe_le_coe.1 hMle, fun he => hME (he ▸ le_rfl)⟩).elim
    · rw [ModelTree.upperLevel, h]
      have h1 : E ≤ (Q' : WithTop (PointCluster P)) := by
        by_contra hE'
        exact hQ'p.2 (le_antisymm hQ'p.1 (hMmax (Finset.mem_filter.2
          ⟨hz.tree.node_mem_items hQ', hiM.trans hQ'p.1, hE'⟩) hQ'p.1))
      refine le_antisymm ?_ h1
      cases E with
      | top => exact le_top
      | coe Q =>
        exact WithTop.coe_le_coe.2 (hall Q (hEt Q rfl)
          ⟨WithTop.coe_le_coe.1 hMle, fun he => hME (he ▸ le_rfl)⟩)
  have hplaced := (hz.tree.offset_upperLevel hMi (hz.tree.shapeCoords z)).trans
    (hz.tree.placedPosition_shapeCoords z M)
  rw [hup] at hplaced
  rw [← hz.tree.offset_add_ratio_smul_offset (Finset.singleton_nonempty i) hiM hMle, hplaced]
  rcases hz.tree.mem_items.1 hMi with hMn | ⟨j, rfl⟩
  · have hr := hz.tree.ratio_upperLevel hMn (hz.tree.shapeCoords z)
    rw [hup] at hr
    rw [hr, hz.shapeCoords_eq_zero hMn, zero_smul, add_zero]
    have h0 := congrFun (hz.relativePositions_shapeAt_eq_zero hMn hE hMle
      (fun h => hME h.ge)) i
    simp only [relativePositions, if_pos hi, Pi.zero_apply, sub_eq_zero] at h0
    exact h0.symm
  · obtain rfl : i = j := by simpa [leafCluster] using hi
    rw [ModelTree.offset_self, smul_zero, add_zero]
    exact clusterCentre_eq_of_forall (Finset.singleton_nonempty i)
      (fun h => hz.height_eq_zero E hE i (by simpa [leafCluster] using h))
      fun k hk => by simp [leafCluster] at hk; rw [hk]

include hz in
/-- A point of the relative height zero lies in a cluster bound to the hyperplane. -/
theorem exists_node_of_height_eq_zero {E : WithTop (PointCluster P)}
    (hEt : ∀ Q : PointCluster P, E = Q → Q ∈ hz.tree.nodes ∧ Q.2 = true) {i : P}
    (hi : i ∉ wall) (hiE : ((({i}, true) : PointCluster P) : WithTop (PointCluster P)) ≤ E)
    (h0 : shapeAt z E i 0 = 0) :
    ∃ Z ∈ hz.tree.nodes, (({i}, true) : PointCluster P) ≤ Z ∧ (Z : WithTop (PointCluster P)) ≤ E ∧
      (Z : WithTop (PointCluster P)) ≠ E := by
  classical
  let Z : PointCluster P := (Finset.univ.filter fun k =>
    (leafCluster wall k : WithTop (PointCluster P)) ≤ E ∧ shapeAt z E k = shapeAt z E i, true)
  have hiL : (leafCluster wall i : WithTop (PointCluster P)) ≤ E :=
    (WithTop.coe_le_coe.2 (leafCluster_le_wallCluster i)).trans hiE
  have hsub : (({i}, true) : PointCluster P) ≤ Z :=
    ⟨by simp [Z, hiL], le_rfl⟩
  have hZp : IsProperCluster wall Z := by
    refine ⟨⟨i, hsub.1 (Finset.mem_singleton_self i)⟩, fun h => absurd h (by simp [Z]),
      fun j hj => hi ?_⟩
    have h1 : i = j := by
      simpa [← hj, leafCluster] using hsub.1 (Finset.mem_singleton_self i)
    simpa [leafCluster, h1, Z] using congrArg Prod.snd hj
  have hZE : (Z : WithTop (PointCluster P)) ≤ E := by
    cases E with
    | top => exact le_top
    | coe Q =>
      exact WithTop.coe_le_coe.2 ⟨fun k hk => (WithTop.coe_le_coe.1
        (Finset.mem_filter.1 hk).2.1).1 (Finset.mem_singleton_self k), (hEt Q rfl).2.ge⟩
  have hcol : relativePositions Z (shapeAt z E) = 0 :=
    (relativePositions_eq_zero_iff hZp.1).2
      ⟨shapeAt z E i, fun _ => h0, fun k hk => (Finset.mem_filter.1 hk).2.2⟩
  have hE : IsLevel wall E := fun Q h => hz.tree.isProperCluster_of_mem (hEt Q h).1
  refine ⟨Z, hz.mem_tree_of_maximal hE (fun Q h => (hEt Q h).1) hZp hZE hcol
    (fun C hZC hCE hC => ?_), hsub, hZE, fun h => ?_⟩
  · obtain ⟨a, -, hCa⟩ := (relativePositions_eq_zero_iff (hZp.1.mono hZC.1)).1 hC
    refine ⟨fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_, ?_⟩, Bool.le_true _⟩
    · refine le_trans (WithTop.coe_le_coe.2 (leafCluster_le_iff.2 ⟨hk, fun _ => ?_⟩)) hCE
      exact Bool.eq_true_of_true_le hZC.2
    · exact (hCa k hk).trans (hCa i (hZC.1 (hsub.1 (Finset.mem_singleton_self i)))).symm
  · have hc := hcol
    rw [← h] at hc
    exact hz.relativePositions_shape_ne_zero hZp hc

include hz in
/-- Two points with the same relative position lie in a smaller cluster. -/
theorem exists_node_of_eq {E : WithTop (PointCluster P)}
    (hEt : ∀ Q : PointCluster P, E = Q → Q ∈ hz.tree.nodes) {i j : P} (hij : i ≠ j)
    (hle : (joinCluster wall i j : WithTop (PointCluster P)) ≤ E) (h : shapeAt z E i = shapeAt z E j) :
    ∃ Z ∈ hz.tree.nodes, joinCluster wall i j ≤ Z ∧ (Z : WithTop (PointCluster P)) ≤ E ∧
      (Z : WithTop (PointCluster P)) ≠ E := by
  classical
  have hE : IsLevel wall E := fun Q h => hz.tree.isProperCluster_of_mem (hEt Q h)
  let b : Bool := decide ((∀ Q : PointCluster P, E = Q → Q.2 = true) ∧ shapeAt z E i 0 = 0)
  let Z : PointCluster P := (Finset.univ.filter fun k =>
    (leafCluster wall k : WithTop (PointCluster P)) ≤ E ∧ shapeAt z E k = shapeAt z E i, b)
  have hwallZ : ∀ k ∈ Z.1, k ∈ wall → b = true := by
    intro k hk hw
    obtain ⟨-, hkE, hki⟩ := Finset.mem_filter.1 hk
    refine decide_eq_true ⟨fun Q hQ => ?_, hki ▸ hz.height_eq_zero E hE k hw⟩
    subst hQ
    exact Bool.eq_true_of_true_le (by simpa [leafCluster, hw] using (WithTop.coe_le_coe.1 hkE).2)
  have hiE : (leafCluster wall i : WithTop (PointCluster P)) ≤ E :=
    (WithTop.coe_le_coe.2 (leafCluster_le_joinCluster_left i j)).trans hle
  have hjE : (leafCluster wall j : WithTop (PointCluster P)) ≤ E :=
    (WithTop.coe_le_coe.2 (leafCluster_le_joinCluster_right i j)).trans hle
  have hiZ : i ∈ Z.1 := Finset.mem_filter.2 ⟨Finset.mem_univ i, hiE, rfl⟩
  have hjZ : j ∈ Z.1 := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjE, h.symm⟩
  have hsub : joinCluster wall i j ≤ Z := by
    refine ⟨by simp [joinCluster, Finset.insert_subset_iff, hiZ, hjZ], Bool.le_iff_imp.2 fun hw => ?_⟩
    simp only [joinCluster, Bool.or_eq_true, decide_eq_true_eq] at hw
    exact hw.elim (hwallZ i hiZ) (hwallZ j hjZ)
  have hZp : IsProperCluster wall Z := by
    refine ⟨⟨i, hiZ⟩, fun hf => Finset.disjoint_left.2 fun k hk hw => ?_, fun k hk => hij ?_⟩
    · exact Bool.false_ne_true (hf.symm.trans (hwallZ k hk hw))
    · have h1 := hiZ
      have h2 := hjZ
      rw [← hk] at h1 h2
      simp only [leafCluster, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
  have hZE : (Z : WithTop (PointCluster P)) ≤ E := by
    cases E with
    | top => exact le_top
    | coe Q =>
      refine WithTop.coe_le_coe.2 ⟨fun k hk => (WithTop.coe_le_coe.1
        (Finset.mem_filter.1 hk).2.1).1 (Finset.mem_singleton_self k), Bool.le_iff_imp.2 fun hb => ?_⟩
      exact (of_decide_eq_true hb).1 Q rfl
  have hcol : relativePositions Z (shapeAt z E) = 0 :=
    (relativePositions_eq_zero_iff hZp.1).2
      ⟨shapeAt z E i, fun hb => (of_decide_eq_true hb).2,
        fun k hk => (Finset.mem_filter.1 hk).2.2⟩
  refine ⟨Z, hz.mem_tree_of_maximal hE hEt hZp hZE hcol (fun C hZC hCE hC => ?_), hsub, hZE,
    fun h => ?_⟩
  · obtain ⟨a, ha, hCa⟩ := (relativePositions_eq_zero_iff (hZp.1.mono hZC.1)).1 hC
    refine ⟨fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_,
      (hCa k hk).trans (hCa i (hZC.1 hiZ)).symm⟩, Bool.le_iff_imp.2 fun hC2 => decide_eq_true ?_⟩
    · refine le_trans (WithTop.coe_le_coe.2 (leafCluster_le_iff.2 ⟨hk, fun hw => ?_⟩)) hCE
      by_contra hC2
      have hb : b = false := by
        refine le_antisymm (hZC.2.trans ?_) (Bool.false_le _)
        simp [Bool.eq_false_iff.2 hC2]
      have hkE : (leafCluster wall k : WithTop (PointCluster P)) ≤ E := by
        cases E with
        | top => exact le_top
        | coe Q =>
          exact WithTop.coe_le_coe.2 (leafCluster_le_iff.2
            ⟨(WithTop.coe_le_coe.1 hCE).1 hk, hz.tree.eq_true_of_mem
              (hz.tree.node_mem_items (hEt Q rfl)) ((WithTop.coe_le_coe.1 hCE).1 hk)⟩)
      exact Bool.false_ne_true (hb.symm.trans (hwallZ k (Finset.mem_filter.2 ⟨Finset.mem_univ k,
        hkE, (hCa k hk).trans (hCa i (hZC.1 hiZ)).symm⟩) hw))
    · refine ⟨fun Q hQ => ?_, by rw [hCa i (hZC.1 hiZ)]; exact ha hC2⟩
      subst hQ
      exact Bool.eq_true_of_true_le (hC2 ▸ (WithTop.coe_le_coe.1 hCE).2)
  · have hc := hcol
    rw [← h] at hc
    exact hz.relativePositions_shape_ne_zero hZp hc

include hz in
/-- A point relative to a cluster with it has, up to the centre of the cluster, the position of
its shape in the least level above the cluster. -/
theorem offset_eq_shapeAt {i : P} {C : PointCluster P} (hiC : leafCluster wall i ≤ C)
    (hne : leafCluster wall i ≠ C) :
    hz.tree.offset C (hz.tree.leastNode fun B => C ≤ B) (hz.tree.shapeCoords z) +
        hz.tree.offset (leafCluster wall i) (C : WithTop (PointCluster P)) (hz.tree.shapeCoords z) =
      shapeAt z (hz.tree.leastNode fun B => C ≤ B) i := by
  have hi : i ∈ C.1 := hiC.1 (Finset.mem_singleton_self i)
  set E := hz.tree.leastNode fun B => C ≤ B
  have hCE : (C : WithTop (PointCluster P)) ≤ E := Finset.le_inf fun B hB =>
    WithTop.coe_le_coe.2 (Finset.mem_filter.1 hB).2
  have hEt : ∀ Q : PointCluster P, E = Q → Q ∈ hz.tree.nodes := by
    intro Q hQ
    rcases hz.tree.leastNode_spec (p := fun B => C ≤ B) (i := i) (fun B hB => hB.1 hi) with
      ⟨h, -⟩ | ⟨Q', hQ', -, h, -⟩
    · exact absurd (hQ.symm.trans h) WithTop.coe_ne_top
    · exact WithTop.coe_inj.1 (h.symm.trans hQ) ▸ hQ'
  have hone : hz.tree.ratio C E (hz.tree.shapeCoords z) = 1 :=
    Finset.prod_eq_one fun B hB => absurd hB fun hB' => by
      obtain ⟨hB, hCB, hEB⟩ := Finset.mem_filter.1 hB'
      exact hEB (hz.tree.leastNode_le hB hCB)
  have e := hz.tree.offset_add_ratio_smul_offset (n := n) (Finset.singleton_nonempty i) hiC hCE
    (hz.tree.shapeCoords z)
  rw [hone, one_smul] at e
  rw [e]
  refine hz.offset_leafCluster hEt ((WithTop.coe_le_coe.2 hiC).trans hCE) fun he => hne ?_
  exact le_antisymm hiC (WithTop.coe_le_coe.1 (he.symm ▸ hCE))

include hz in
/-- **The coordinates of the tree are admissible at the limit.** -/
theorem isAdmissible_shapeCoords : hz.tree.IsAdmissible (hz.tree.shapeCoords z) := by
  refine ⟨fun B hB => (hz.shapeCoords_eq_zero hB).ge, fun i hi => ?_, fun i j hij => ?_⟩
  · have hne : leafCluster wall i ≠ (({i}, true) : PointCluster P) := by
      simp [leafCluster, hi]
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0)
      (hz.offset_eq_shapeAt (leafCluster_le_wallCluster i) hne)
    simp only [PiLp.add_apply,
      hz.tree.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl, zero_add] at e
    rw [ModelTree.heightOffset, e]
    rcases hz.tree.leastNode_spec (p := fun B => (({i}, true) : PointCluster P) ≤ B) (i := i)
      (fun B hB => hB.1 (Finset.mem_singleton_self i)) with ⟨h, hno⟩ | ⟨Q, hQ, hQp, h, hall⟩
    · rw [h]
      refine (hz.height_nonneg ⊤ isLevel_top
        (fun C hC => absurd hC.symm WithTop.coe_ne_top) i).lt_of_ne' fun h0 => ?_
      obtain ⟨Z, hZ, hsub, -, -⟩ := hz.exists_node_of_height_eq_zero
        (E := ⊤) (fun Q hQ => absurd hQ.symm WithTop.coe_ne_top) hi le_top h0
      exact hno Z hZ hsub
    · rw [h]
      have hQ2 : Q.2 = true := Bool.eq_true_of_true_le hQp.2
      refine (hz.height_nonneg Q (fun C hC => WithTop.coe_inj.1 hC ▸
        hz.tree.isProperCluster_of_mem hQ) (fun C hC => WithTop.coe_inj.1 hC ▸ hQ2) i).lt_of_ne'
          fun h0 => ?_
      obtain ⟨Z, hZ, hsub, hZE, hne'⟩ := hz.exists_node_of_height_eq_zero
        (E := Q) (fun C hC => WithTop.coe_inj.1 hC ▸ ⟨hQ, hQ2⟩) hi
        (WithTop.coe_le_coe.2 hQp) h0
      exact hne' (le_antisymm hZE (WithTop.coe_le_coe.2 (hall Z hZ hsub)))
  · intro h0
    have hnei : leafCluster wall i ≠ joinCluster wall i j := fun h => hij <| by
      have : j ∈ (leafCluster wall i).1 := h ▸ by simp [joinCluster]
      simpa [leafCluster, eq_comm] using this
    have hnej : leafCluster wall j ≠ joinCluster wall i j := fun h => hij <| by
      have : i ∈ (leafCluster wall j).1 := h ▸ by simp [joinCluster]
      simpa [leafCluster] using this
    have ei := hz.offset_eq_shapeAt (leafCluster_le_joinCluster_left i j) hnei
    have ej := hz.offset_eq_shapeAt (leafCluster_le_joinCluster_right i j) hnej
    rw [ModelTree.pairOffset, sub_eq_zero] at h0
    have heq := ei.symm.trans ((congrArg (_ + ·) h0.symm).trans ej)
    rcases hz.tree.leastNode_spec (p := fun B => joinCluster wall i j ≤ B) (i := i)
      (fun B hB => hB.1 (by simp [joinCluster])) with ⟨h, hno⟩ | ⟨Q, hQ, hQp, h, hall⟩
    · rw [h] at heq
      obtain ⟨Z, hZ, hsub, -, -⟩ := hz.exists_node_of_eq (E := ⊤)
        (fun Q hQ => absurd hQ.symm WithTop.coe_ne_top) hij le_top heq
      exact hno Z hZ hsub
    · rw [h] at heq
      obtain ⟨Z, hZ, hsub, hZE, hne'⟩ := hz.exists_node_of_eq (E := Q)
        (fun C hC => WithTop.coe_inj.1 hC ▸ hQ) hij (WithTop.coe_le_coe.2 hQp) heq
      exact hne' (le_antisymm hZE (WithTop.coe_le_coe.2 (hall Z hZ hsub)))

end IsShapeSystem

/-- **Coordinates near a limit of configurations**: a tree whose coordinates, read by polynomials
from positions and shapes, give back every configuration and are admissible at the limit with all
scales zero. -/
theorem exists_modelTree_of_mem_closure {z : HalfBlowup P n}
    (h : z ∈ closure (halfBlowupMap '' {x | IsHalfConfiguration wall x})) :
    ∃ 𝒯 : ModelTree P wall, 𝒯.IsAdmissible (𝒯.shapeCoords z) ∧
      ∀ B ∈ 𝒯.nodes, (𝒯.shapeCoords z).1 B = 0 :=
  let hz := IsShapeSystem.of_mem_closure h
  ⟨hz.tree, hz.isAdmissible_shapeCoords, fun _ hB => hz.shapeCoords_eq_zero hB⟩

end QuantisationTheory.BVBFV

end
