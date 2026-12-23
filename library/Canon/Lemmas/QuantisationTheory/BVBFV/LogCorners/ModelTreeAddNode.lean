/-
Inserting a cluster in a model tree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeRestrict

/-!
# Inserting a cluster in a tree

A cluster can be inserted in a tree below a level, between it and some of its children.  If the
children have as scales and positions the products and sums of the new ones the points are the
same, and at vanishing scales admissibility is decided by the children of the two levels concerned.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.addNode`: the larger tree.
* `QuantisationTheory.BVBFV.ModelTree.Splits`: the relation of the coordinates.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.position_addNode`: the points are the same.
* `QuantisationTheory.BVBFV.ModelTree.isAdmissible_addNode`: admissibility at vanishing scales.
-/

open scoped ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ModelTree

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ} (𝒯 : ModelTree P wall)

/-- The tree with one more cluster. -/
def addNode (N : PointCluster P) (hN : IsProperCluster wall N)
    (hnest : ∀ B ∈ 𝒯.nodes, N ≤ B ∨ B ≤ N ∨ Disjoint N.1 B.1) : ModelTree P wall where
  nodes := insert N 𝒯.nodes
  nonempty_fst B hB := (Finset.mem_insert.1 hB).elim (fun h => h ▸ hN.1) (𝒯.nonempty_fst B)
  nested B hB C hC := by
    rcases Finset.mem_insert.1 hB with hB' | hB' <;> rcases Finset.mem_insert.1 hC with hC' | hC'
    · exact Or.inl (hB'.trans hC'.symm).le
    · exact hB'.symm ▸ hnest C hC'
    · subst hC'
      rcases hnest B hB' with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h.symm)]
    · exact 𝒯.nested B hB' C hC'
  free_disjoint_wall B hB := by
    rcases Finset.mem_insert.1 hB with rfl | hB
    exacts [hN.2.1, 𝒯.free_disjoint_wall B hB]
  ne_leaf i hi := (Finset.mem_insert.1 hi).elim (hN.2.2 i) (𝒯.ne_leaf i)

variable [Fintype P]

omit [Fintype P] in
/-- The next larger cluster is the least level above. -/
theorem upperLevel_eq_of {A : PointCluster P} {E : WithTop (PointCluster P)}
    (hE : 𝒯.IsTreeLevel E) (hAE : (A : WithTop (PointCluster P)) ≤ E)
    (hne : (A : WithTop (PointCluster P)) ≠ E)
    (h : ∀ B ∈ 𝒯.nodes, A ≤ B → A ≠ B → E ≤ (B : WithTop (PointCluster P))) :
    𝒯.upperLevel A = E := by
  refine le_antisymm ?_ (Finset.le_inf fun B hB => ?_)
  · cases E with
    | top => exact le_top
    | coe Q =>
      exact 𝒯.leastNode_le (hE Q rfl) ⟨WithTop.coe_le_coe.1 hAE, fun he => hne (he ▸ rfl)⟩
  · exact h B (Finset.mem_filter.1 hB).1 (Finset.mem_filter.1 hB).2.1
      (Finset.mem_filter.1 hB).2.2

/-- The relative scale and position of an item depend on its coordinates alone. -/
theorem position_congr {c c' : TreeCoords P n} (ht : ∀ B ∈ 𝒯.nodes, c.1 B = c'.1 B)
    (hu : ∀ A ∈ 𝒯.items, placedPosition c A = placedPosition c' A) :
    𝒯.position c = 𝒯.position c' := by
  funext i
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [hu A (Finset.mem_filter.1 hA).1,
    Finset.prod_congr rfl fun B hB => ht B (Finset.mem_filter.1 hB).1]

variable {E : WithTop (PointCluster P)} {N : PointCluster P} (hN : IsProperCluster wall N)
  (hnest : ∀ B ∈ 𝒯.nodes, N ≤ B ∨ B ≤ N ∨ Disjoint N.1 B.1)

theorem mem_items_addNode {A : PointCluster P} :
    A ∈ (𝒯.addNode N hN hnest).items ↔ A = N ∨ A ∈ 𝒯.items := by
  rw [(𝒯.addNode N hN hnest).mem_items, 𝒯.mem_items,
    show (𝒯.addNode N hN hnest).nodes = insert N 𝒯.nodes from rfl, Finset.mem_insert, or_assoc]

omit [Fintype P] in
theorem restrictNodes_addNode (hNn : N ∉ 𝒯.nodes) :
    (𝒯.addNode N hN hnest).restrictNodes (fun B => B ≠ N) = 𝒯 := by
  obtain ⟨nodes, _, _, _, _⟩ := 𝒯
  simp only [restrictNodes, addNode, ModelTree.mk.injEq]
  ext B
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun he => hNn (he ▸ h)⟩⟩

/-- The place of a cluster inserted below the level `E`. -/
structure IsSlot (E : WithTop (PointCluster P)) (N : PointCluster P) : Prop where
  /-- The level is one. -/
  isTreeLevel : 𝒯.IsTreeLevel E
  /-- The cluster is below it. -/
  le : (N : WithTop (PointCluster P)) ≤ E
  /-- The cluster is not it. -/
  ne : (N : WithTop (PointCluster P)) ≠ E
  /-- It is not in the tree. -/
  notMem : N ∉ 𝒯.nodes
  /-- Clusters of the tree above it are above the level. -/
  least : ∀ B ∈ 𝒯.nodes, N ≤ B → E ≤ (B : WithTop (PointCluster P))

variable {𝒯} (hs : 𝒯.IsSlot E N)

omit [Fintype P] in
theorem isTreeLevel_addNode {E' : WithTop (PointCluster P)} (h : 𝒯.IsTreeLevel E') :
    (𝒯.addNode N hN hnest).IsTreeLevel E' :=
  fun Q hQ => Finset.mem_insert_of_mem (h Q hQ)

omit [Fintype P] in
include hs in
theorem upperLevel_addNode_self : (𝒯.addNode N hN hnest).upperLevel N = E :=
  (𝒯.addNode N hN hnest).upperLevel_eq_of (isTreeLevel_addNode hN hnest hs.isTreeLevel) hs.le
    hs.ne fun B hB hle hne => hs.least B ((Finset.mem_insert.1 hB).resolve_left hne.symm) hle

omit [Fintype P] in
include hs in
/-- The children of the level in the cluster become its children. -/
theorem upperLevel_addNode_of_le {A : PointCluster P} (hne : A ≠ N)
    (hle : A ≤ N) (hup : 𝒯.upperLevel A = E) :
    (𝒯.addNode N hN hnest).upperLevel A = (N : WithTop (PointCluster P)) := by
  refine (𝒯.addNode N hN hnest).upperLevel_eq_of
    (fun Q hQ => WithTop.coe_inj.1 hQ ▸ Finset.mem_insert_self N 𝒯.nodes)
    (WithTop.coe_le_coe.2 hle) (fun h => hne (WithTop.coe_inj.1 h)) fun B hB hAB hneB => ?_
  rcases Finset.mem_insert.1 hB with rfl | hB
  · exact le_rfl
  · exact hs.le.trans (hup ▸ 𝒯.leastNode_le hB ⟨hAB, hneB⟩)

include hs in
/-- The other clusters keep theirs. -/
theorem upperLevel_addNode_of_not {A : PointCluster P} (hA : A ∈ 𝒯.items)
    (h : ¬(A ≤ N ∧ 𝒯.upperLevel A = E)) :
    (𝒯.addNode N hN hnest).upperLevel A = 𝒯.upperLevel A := by
  refine (𝒯.addNode N hN hnest).upperLevel_eq_of
    (isTreeLevel_addNode hN hnest (𝒯.isTreeLevel_upperLevel hA)) (𝒯.le_upperLevel A)
    (fun he => 𝒯.not_upperLevel_le hA he.ge) fun B hB hAB hne => ?_
  rcases Finset.mem_insert.1 hB with rfl | hB
  swap
  · exact 𝒯.leastNode_le hB ⟨hAB, hne⟩
  rcases 𝒯.upperLevel_spec hA with ⟨hu, hno⟩ | ⟨Q, hQ, hQp, hu, -⟩
  · refine absurd ⟨hAB, hu.trans ?_⟩ h
    rcases eq_or_ne E ⊤ with hE | hE
    · exact hE.symm
    · obtain ⟨Q, rfl⟩ := WithTop.ne_top_iff_exists.1 hE
      refine absurd ⟨hAB.trans (WithTop.coe_le_coe.1 hs.le), ?_⟩ (hno Q (hs.isTreeLevel Q rfl))
      rintro rfl
      exact hs.ne (le_antisymm hs.le (WithTop.coe_le_coe.2 hAB))
  · rw [hu, WithTop.coe_le_coe]
    obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hA
    rcases hnest Q hQ with h' | h' | h'
    · refine absurd ⟨hAB, le_antisymm ?_ (hu ▸ hs.least Q hQ h')⟩ h
      rcases eq_or_ne E ⊤ with hE | hE
      · exact hE ▸ le_top
      · obtain ⟨Q', rfl⟩ := WithTop.ne_top_iff_exists.1 hE
        refine 𝒯.leastNode_le (hs.isTreeLevel Q' rfl)
          ⟨hAB.trans (WithTop.coe_le_coe.1 hs.le), ?_⟩
        rintro rfl
        exact hs.ne (le_antisymm hs.le (WithTop.coe_le_coe.2 hAB))
    · exact h'
    · exact absurd (hQp.1.1 hi) (Finset.disjoint_left.1 h' (hAB.1 hi))

variable (𝒯)

/-- The coordinates `c'` of the larger tree **split** `c`: children of the level in the new cluster
have the products of the scales and the composite positions, other clusters are unchanged. -/
def Splits (E : WithTop (PointCluster P)) (N : PointCluster P) (c' c : TreeCoords P n) : Prop :=
  ∀ A ∈ 𝒯.items,
    (A ≤ N ∧ 𝒯.upperLevel A = E → (A ∈ 𝒯.nodes → c.1 A = c'.1 A * c'.1 N) ∧
      placedPosition c A = placedPosition c' N + c'.1 N • placedPosition c' A) ∧
    (¬(A ≤ N ∧ 𝒯.upperLevel A = E) → (A ∈ 𝒯.nodes → c.1 A = c'.1 A) ∧
      placedPosition c A = placedPosition c' A)

variable {𝒯}

include hs in
/-- Inserting a cluster keeps the points. -/
theorem position_addNode {c c' : TreeCoords P n} (h : 𝒯.Splits E N c' c) :
    (𝒯.addNode N hN hnest).position c' = 𝒯.position c := by
  set 𝒯' := 𝒯.addNode N hN hnest
  have key : ∀ A ∈ 𝒯.items, (A ∈ 𝒯.nodes → 𝒯'.ratio A (𝒯.upperLevel A) c' = c.1 A) ∧
      𝒯'.offset A (𝒯.upperLevel A) c' = placedPosition c A := by
    intro A hA
    have hA' : A ∈ 𝒯'.items := (𝒯.mem_items_addNode hN hnest).2 (Or.inr hA)
    by_cases hcase : A ≤ N ∧ 𝒯.upperLevel A = E
    · obtain ⟨ht, hu⟩ := (h A hA).1 hcase
      have hne : A ≠ N := by
        rintro rfl
        rcases 𝒯.mem_items.1 hA with h1 | ⟨j, rfl⟩
        exacts [hs.notMem h1, hN.2.2 j rfl]
      have h1 := upperLevel_addNode_of_le hN hnest hs hne hcase.1 hcase.2
      have hN' := upperLevel_addNode_self hN hnest hs
      have hNi : N ∈ 𝒯'.items := (𝒯.mem_items_addNode hN hnest).2 (Or.inl rfl)
      have hNn : N ∈ 𝒯'.nodes := Finset.mem_insert_self N 𝒯.nodes
      have e1 := 𝒯'.offset_upperLevel hA' c'
      have e2 := 𝒯'.offset_upperLevel hNi c'
      have e3 := 𝒯'.ratio_upperLevel hNn c'
      rw [h1] at e1
      rw [hN'] at e2 e3
      rw [hcase.2]
      refine ⟨fun hAn => ?_, ?_⟩
      · have e4 := 𝒯'.ratio_upperLevel (show A ∈ 𝒯'.nodes from Finset.mem_insert_of_mem hAn) c'
        rw [h1] at e4
        rw [← 𝒯'.ratio_mul_ratio hcase.1 hs.le c', e3, e4, ht hAn]
      · rw [← 𝒯'.offset_add_ratio_smul_offset (𝒯.items_nonempty_fst hA) hcase.1 hs.le c', e1,
          e2, e3, hu]
    · obtain ⟨ht, hu⟩ := (h A hA).2 hcase
      have h1 := upperLevel_addNode_of_not hN hnest hs hA hcase
      refine ⟨fun hAn => ?_, ?_⟩
      · rw [← h1, 𝒯'.ratio_upperLevel (show A ∈ 𝒯'.nodes from Finset.mem_insert_of_mem hAn),
          ht hAn]
      · rw [← h1, 𝒯'.offset_upperLevel hA', hu]
  have hres := 𝒯.restrictNodes_addNode hN hnest hs.notMem
  have := 𝒯'.position_restrictCoords (fun B => B ≠ N) c'
  have hco : ∀ A, (𝒯'.restrictCoords (fun B => B ≠ N) c').1 A =
      𝒯'.ratio A (𝒯.upperLevel A) c' ∧
      placedPosition (𝒯'.restrictCoords (fun B => B ≠ N) c') A =
        𝒯'.offset A (𝒯.upperLevel A) c' := fun A => by
    rw [𝒯'.placedPosition_restrictCoords]
    constructor
    · change 𝒯'.ratio A ((𝒯'.restrictNodes _).upperLevel A) c' = _
      rw [hres]
    · rw [hres]
  rw [hres] at this
  rw [← this]
  refine 𝒯.position_congr (fun A hA => ?_) fun A hA => ?_
  · rw [(hco A).1, (key A (𝒯.node_mem_items hA)).1 hA]
  · rw [(hco A).2, (key A hA).2]

include hs in
/-- **Admissibility after inserting a cluster**, at vanishing scales. -/
theorem isAdmissible_addNode {c c' : TreeCoords P n}
    (hc : ∀ B ∈ 𝒯.nodes, c.1 B = 0) (hc' : ∀ B ∈ (𝒯.addNode N hN hnest).nodes, c'.1 B = 0)
    (hadm : 𝒯.IsAdmissible c)
    (hsame : ∀ A ∈ 𝒯.items, ¬(A ≤ N ∧ 𝒯.upperLevel A = E) →
      placedPosition c' A = placedPosition c A)
    (houtside : ∀ A ∈ 𝒯.items, 𝒯.upperLevel A = E → ¬A ≤ N →
      placedPosition c' N ≠ placedPosition c' A)
    (hinside : ∀ A ∈ 𝒯.items, ∀ B ∈ 𝒯.items, A ≠ B → A ≤ N → B ≤ N → 𝒯.upperLevel A = E →
      𝒯.upperLevel B = E → placedPosition c' A ≠ placedPosition c' B)
    (hheightN : N.2 = false → (∀ Q : PointCluster P, E = Q → Q.2 = true) →
      0 < placedPosition c' N 0)
    (hheight : N.2 = true → ∀ A ∈ 𝒯.items, A.2 = false → A ≤ N → 𝒯.upperLevel A = E →
      0 < placedPosition c' A 0) :
    (𝒯.addNode N hN hnest).IsAdmissible c' := by
  set 𝒯' := 𝒯.addNode N hN hnest
  obtain ⟨hdiff, hpos⟩ := (𝒯.isAdmissible_iff_of_eq_zero hc).1 hadm
  have hNne : ∀ A ∈ 𝒯.items, A ≠ N := by
    rintro A hA rfl
    rcases 𝒯.mem_items.1 hA with h1 | ⟨j, rfl⟩
    exacts [hs.notMem h1, hN.2.2 j rfl]
  have hlevelN : ∀ A ∈ 𝒯.items, 𝒯.upperLevel A ≠ (N : WithTop (PointCluster P)) := fun A hA h =>
    hs.notMem (𝒯.isTreeLevel_upperLevel hA N h)
  have hupN := upperLevel_addNode_self hN hnest hs
  refine (𝒯'.isAdmissible_iff_of_eq_zero hc').2 ⟨?_, ?_⟩
  · intro A hA B hB hne hup
    rcases (𝒯.mem_items_addNode hN hnest).1 hA with rfl | hA' <;>
      rcases (𝒯.mem_items_addNode hN hnest).1 hB with rfl | hB'
    · exact absurd rfl hne
    · rw [hupN] at hup
      by_cases hcase : B ≤ A ∧ 𝒯.upperLevel B = E
      · rw [upperLevel_addNode_of_le hN hnest hs (hNne B hB') hcase.1 hcase.2] at hup
        exact absurd hup.symm hs.ne
      · rw [upperLevel_addNode_of_not hN hnest hs hB' hcase] at hup
        exact houtside B hB' hup.symm fun h => hcase ⟨h, hup.symm⟩
    · rw [hupN] at hup
      by_cases hcase : A ≤ B ∧ 𝒯.upperLevel A = E
      · rw [upperLevel_addNode_of_le hN hnest hs (hNne A hA') hcase.1 hcase.2] at hup
        exact absurd hup hs.ne
      · rw [upperLevel_addNode_of_not hN hnest hs hA' hcase] at hup
        exact (houtside A hA' hup fun h => hcase ⟨h, hup⟩).symm
    · by_cases ha : A ≤ N ∧ 𝒯.upperLevel A = E <;> by_cases hb : B ≤ N ∧ 𝒯.upperLevel B = E
      · exact hinside A hA' B hB' hne ha.1 hb.1 ha.2 hb.2
      · rw [upperLevel_addNode_of_le hN hnest hs (hNne A hA') ha.1 ha.2,
          upperLevel_addNode_of_not hN hnest hs hB' hb] at hup
        exact absurd hup.symm (hlevelN B hB')
      · rw [upperLevel_addNode_of_not hN hnest hs hA' ha,
          upperLevel_addNode_of_le hN hnest hs (hNne B hB') hb.1 hb.2] at hup
        exact absurd hup (hlevelN A hA')
      · rw [upperLevel_addNode_of_not hN hnest hs hA' ha,
          upperLevel_addNode_of_not hN hnest hs hB' hb] at hup
        rw [hsame A hA' ha, hsame B hB' hb]
        exact hdiff A hA' B hB' hne hup
  · intro A hA hA2 hup
    rcases (𝒯.mem_items_addNode hN hnest).1 hA with rfl | hA'
    · rw [hupN] at hup
      exact hheightN hA2 hup
    · by_cases ha : A ≤ N ∧ 𝒯.upperLevel A = E
      · rw [upperLevel_addNode_of_le hN hnest hs (hNne A hA') ha.1 ha.2] at hup
        exact hheight (hup N rfl) A hA' hA2 ha.1 ha.2
      · rw [upperLevel_addNode_of_not hN hnest hs hA' ha] at hup
        rw [hsame A hA' ha]
        exact hpos A hA' hA2 hup

end ModelTree

end QuantisationTheory.BVBFV

end
