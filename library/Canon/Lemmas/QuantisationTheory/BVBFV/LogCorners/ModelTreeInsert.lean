/-
A new free point in a model tree.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeAddNode
import Mathlib.Data.Finset.Option

/-!
# A new point in a model tree

A new point, not bound to the hyperplane, is added to a tree as a child of one of its levels.  The
old points keep their positions and the new one is the centre of the level plus its scale times a
vector; at vanishing scales the coordinates are admissible when this vector differs from the
children of the level and is above the hyperplane where the level is bound to it.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.insertChild`: the tree with the new point.
* `QuantisationTheory.BVBFV.ModelTree.childCoords`: its coordinates.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.position_childCoords_some`,
  `QuantisationTheory.BVBFV.ModelTree.position_childCoords_none`: the points.
* `QuantisationTheory.BVBFV.ModelTree.isAdmissible_childCoords`: admissibility at vanishing scales.
-/

open scoped ContDiff
open Function

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ}

/-- An old cluster among the points with one more. -/
def mapCluster (A : PointCluster P) : PointCluster (Option P) :=
  (A.1.map Embedding.some, A.2)

/-- An old cluster with the new point. -/
def addPoint (A : PointCluster P) : PointCluster (Option P) :=
  (Finset.insertNone A.1, A.2)

/-- The old points of a cluster. -/
def forgetPoint (X : PointCluster (Option P)) : PointCluster P :=
  (Finset.eraseNone X.1, X.2)

/-- An old cluster, with the new point when it contains the level `E`. -/
def liftCluster (E : WithTop (PointCluster P)) (B : PointCluster P) : PointCluster (Option P) :=
  if E ≤ (B : WithTop (PointCluster P)) then addPoint B else mapCluster B

/-- An old level with the new point. -/
def liftLevel (E E' : WithTop (PointCluster P)) : WithTop (PointCluster (Option P)) :=
  WithTop.map (liftCluster E) E'

omit [DecidableEq P] in
theorem forgetPoint_mapCluster (A : PointCluster P) : forgetPoint (mapCluster A) = A := by
  simp [forgetPoint, mapCluster]

omit [DecidableEq P] in
theorem forgetPoint_addPoint (A : PointCluster P) : forgetPoint (addPoint A) = A := by
  simp [forgetPoint, addPoint]

theorem forgetPoint_liftCluster (E : WithTop (PointCluster P)) (B : PointCluster P) :
    forgetPoint (liftCluster E B) = B := by
  unfold liftCluster
  split_ifs
  exacts [forgetPoint_addPoint B, forgetPoint_mapCluster B]

theorem some_mem_liftCluster {E : WithTop (PointCluster P)} {B : PointCluster P} {i : P} :
    some i ∈ (liftCluster E B).1 ↔ i ∈ B.1 := by
  unfold liftCluster
  split_ifs <;> simp [addPoint, mapCluster]

theorem none_mem_liftCluster {E : WithTop (PointCluster P)} {B : PointCluster P} :
    none ∈ (liftCluster E B).1 ↔ E ≤ (B : WithTop (PointCluster P)) := by
  unfold liftCluster
  split_ifs with h <;> simp [addPoint, mapCluster, h]

theorem liftCluster_snd (E : WithTop (PointCluster P)) (B : PointCluster P) :
    (liftCluster E B).2 = B.2 := by
  unfold liftCluster
  split_ifs <;> rfl

theorem liftCluster_le_iff {E : WithTop (PointCluster P)} {B C : PointCluster P} :
    liftCluster E B ≤ liftCluster E C ↔ B ≤ C := by
  constructor
  · intro h
    refine ⟨fun i hi => some_mem_liftCluster.1 (h.1 (some_mem_liftCluster.2 hi)), ?_⟩
    simpa [liftCluster_snd] using h.2
  · intro h
    refine ⟨fun x hx => ?_, by simpa [liftCluster_snd] using h.2⟩
    cases x with
    | none => exact none_mem_liftCluster.2 ((none_mem_liftCluster.1 hx).trans
        (WithTop.coe_le_coe.2 h))
    | some i => exact some_mem_liftCluster.2 (h.1 (some_mem_liftCluster.1 hx))

theorem liftCluster_injective (E : WithTop (PointCluster P)) : Injective (liftCluster E) :=
  LeftInverse.injective (forgetPoint_liftCluster E)

theorem liftCluster_snd_eq_true {E : WithTop (PointCluster P)} {Q : PointCluster P}
    (h : (liftCluster E Q).2 = true) : Q.2 = true :=
  liftCluster_snd E Q ▸ h

omit [DecidableEq P] in
/-- The new point is not bound to the hyperplane. -/
theorem none_notMem_map_some (s : Finset P) : none ∉ s.map Embedding.some := by
  simp

namespace ModelTree

variable (𝒯 : ModelTree P wall)

theorem mapCluster_leafCluster (i : P) :
    mapCluster (leafCluster wall i) = leafCluster (wall.map Embedding.some) (some i) := by
  simp [mapCluster, leafCluster, Finset.mem_map]

omit [DecidableEq P] in
theorem eq_or_ne_top (E : WithTop (PointCluster P)) :
    E = ⊤ ∨ ∃ Q : PointCluster P, E = (Q : WithTop (PointCluster P)) := by
  cases E
  exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩]

variable [Fintype P] {E : WithTop (PointCluster P)} (hE : 𝒯.IsTreeLevel E)

include hE in
theorem not_level_le_leafCluster (i : P) :
    ¬E ≤ (leafCluster wall i : WithTop (PointCluster P)) := by
  intro h
  rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
  · exact WithTop.coe_ne_top (top_le_iff.1 h)
  have hle := WithTop.coe_le_coe.1 h
  obtain ⟨j, hj⟩ := 𝒯.nonempty_fst Q (hE Q rfl)
  obtain rfl : j = i := by simpa [leafCluster] using hle.1 hj
  exact 𝒯.ne_leaf j (le_antisymm hle
    (𝒯.leafCluster_le_of_mem (𝒯.node_mem_items (hE Q rfl)) hj) ▸ hE Q rfl)

include hE in
theorem liftCluster_leafCluster (i : P) :
    liftCluster E (leafCluster wall i) = leafCluster (wall.map Embedding.some) (some i) := by
  rw [liftCluster, if_neg (𝒯.not_level_le_leafCluster hE i), mapCluster_leafCluster]

variable (E)

/-- The tree with a new point as a child of the level `E`. -/
def insertChild : ModelTree (Option P) (wall.map Embedding.some) where
  nodes := 𝒯.nodes.image (liftCluster E)
  nonempty_fst X hX := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨i, hi⟩ := 𝒯.nonempty_fst B hB
    exact ⟨some i, some_mem_liftCluster.2 hi⟩
  nested X hX Y hY := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hY
    rcases 𝒯.nested B hB C hC with h | h | h
    · exact Or.inl (liftCluster_le_iff.2 h)
    · exact Or.inr (Or.inl (liftCluster_le_iff.2 h))
    refine Or.inr (Or.inr (Finset.disjoint_left.2 fun x hxB hxC => ?_))
    cases x with
    | none =>
      have hB' := none_mem_liftCluster.1 hxB
      have hC' := none_mem_liftCluster.1 hxC
      rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
      · exact WithTop.coe_ne_top (top_le_iff.1 hB')
      obtain ⟨i, hi⟩ := 𝒯.nonempty_fst Q (hE Q rfl)
      exact Finset.disjoint_left.1 h ((WithTop.coe_le_coe.1 hB').1 hi)
        ((WithTop.coe_le_coe.1 hC').1 hi)
    | some i =>
      exact Finset.disjoint_left.1 h (some_mem_liftCluster.1 hxB) (some_mem_liftCluster.1 hxC)
  free_disjoint_wall X hX hf := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    refine Finset.disjoint_left.2 fun x hx hw => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw
    exact Finset.disjoint_left.1 (𝒯.free_disjoint_wall B hB (by rwa [liftCluster_snd] at hf))
      (some_mem_liftCluster.1 hx) hi
  ne_leaf x hx := by
    obtain ⟨B, hB, hBe⟩ := Finset.mem_image.1 hx
    cases x with
    | none =>
      obtain ⟨i, hi⟩ := 𝒯.nonempty_fst B hB
      have := hBe ▸ some_mem_liftCluster (E := E).2 hi
      simp [leafCluster] at this
    | some i =>
      rw [← 𝒯.liftCluster_leafCluster hE] at hBe
      exact 𝒯.ne_leaf i (liftCluster_injective E hBe ▸ hB)

variable {E}

theorem mem_items_insertChild {X : PointCluster (Option P)} :
    X ∈ (𝒯.insertChild E hE).items ↔
      (∃ B ∈ 𝒯.items, liftCluster E B = X) ∨ X = leafCluster (wall.map Embedding.some) none := by
  rw [(𝒯.insertChild E hE).mem_items, show (𝒯.insertChild E hE).nodes =
    𝒯.nodes.image (liftCluster E) from rfl, Finset.mem_image]
  constructor
  · rintro (⟨B, hB, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl ⟨B, 𝒯.node_mem_items hB, rfl⟩
    · cases x with
      | none => exact Or.inr rfl
      | some i =>
        exact Or.inl ⟨leafCluster wall i, 𝒯.leafCluster_mem_items i,
          𝒯.liftCluster_leafCluster hE i⟩
  · rintro (⟨B, hB, rfl⟩ | rfl)
    · rcases 𝒯.mem_items.1 hB with h | ⟨i, rfl⟩
      exacts [Or.inl ⟨B, h, rfl⟩, Or.inr ⟨some i, (𝒯.liftCluster_leafCluster hE i).symm⟩]
    · exact Or.inr ⟨none, rfl⟩

theorem isTreeLevel_liftLevel {E' : WithTop (PointCluster P)} (h : 𝒯.IsTreeLevel E') :
    (𝒯.insertChild E hE).IsTreeLevel (liftLevel E E') := by
  intro Q hQ
  rcases eq_or_ne_top E' with rfl | ⟨Q', rfl⟩
  · exact absurd hQ.symm WithTop.coe_ne_top
  · exact WithTop.coe_inj.1 hQ ▸ Finset.mem_image_of_mem _ (h Q' rfl)

/-- An old item has as next larger cluster the old one. -/
theorem upperLevel_liftCluster {B : PointCluster P} (hB : B ∈ 𝒯.items) :
    (𝒯.insertChild E hE).upperLevel (liftCluster E B) = liftLevel E (𝒯.upperLevel B) := by
  refine (𝒯.insertChild E hE).upperLevel_eq_of
    (𝒯.isTreeLevel_liftLevel hE (𝒯.isTreeLevel_upperLevel hB)) ?_ ?_ fun X hX hle hne => ?_
  · rcases 𝒯.upperLevel_spec hB with ⟨h, -⟩ | ⟨Q, -, hQ, h, -⟩ <;> rw [h]
    · exact le_top
    · exact WithTop.coe_le_coe.2 (liftCluster_le_iff.2 hQ.1)
  · rcases 𝒯.upperLevel_spec hB with ⟨h, -⟩ | ⟨Q, -, hQ, h, -⟩ <;> rw [h]
    · exact WithTop.coe_ne_top
    · exact fun he => hQ.2 (liftCluster_injective E (WithTop.coe_inj.1 he))
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hX
    rcases 𝒯.upperLevel_spec hB with ⟨-, hno⟩ | ⟨Q, -, -, h, hall⟩
    · exact absurd ⟨liftCluster_le_iff.1 hle, fun he => hne (he ▸ rfl)⟩ (hno C hC)
    · rw [h]
      exact WithTop.coe_le_coe.2 (liftCluster_le_iff.2
        (hall C hC ⟨liftCluster_le_iff.1 hle, fun he => hne (he ▸ rfl)⟩))

/-- The new point is a child of the level. -/
theorem upperLevel_none :
    (𝒯.insertChild E hE).upperLevel (leafCluster (wall.map Embedding.some) none) =
      liftLevel E E := by
  refine (𝒯.insertChild E hE).upperLevel_eq_of (𝒯.isTreeLevel_liftLevel hE hE) ?_ ?_
    fun X hX hle _ => ?_
  · rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact le_top
    · exact WithTop.coe_le_coe.2 (leafCluster_le_iff.2 ⟨none_mem_liftCluster.2 le_rfl,
        fun h => absurd h (none_notMem_map_some wall)⟩)
  · rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact WithTop.coe_ne_top
    · intro h
      obtain ⟨i, hi⟩ := 𝒯.nonempty_fst Q (hE Q rfl)
      have hmem := (some_mem_liftCluster (E := (Q : WithTop (PointCluster P)))).2 hi
      rw [← WithTop.coe_inj.1 h] at hmem
      simp [leafCluster] at hmem
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hX
    have h := none_mem_liftCluster.1 (hle.1 (Finset.mem_singleton_self none))
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    · exact WithTop.coe_le_coe.2 (liftCluster_le_iff.2 (WithTop.coe_le_coe.1 h))

variable (wall) in
/-- The coordinates with the new point at `v` in units of its level. -/
def childCoords (q : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))) : TreeCoords (Option P) n :=
  (fun X => q.1.1 (forgetPoint X),
    fun X => if X = leafCluster (wall.map Embedding.some) none then q.2 else q.1.2 (forgetPoint X))

theorem contDiff_childCoords :
    ContDiff ℝ ∞ (childCoords (P := P) (n := n) wall) := by
  refine (contDiff_pi.2 fun X => ?_).prodMk (contDiff_pi.2 fun X => ?_)
  · fun_prop
  · by_cases h : X = leafCluster (wall.map Embedding.some) none
    · simpa [h] using contDiff_snd
    · simp only [h, if_false]
      fun_prop

variable {c : TreeCoords P n} {v : EuclideanSpace ℝ (Fin (n + 1))}

omit [Fintype P] in
theorem childCoords_fst_liftCluster (B : PointCluster P) :
    (childCoords wall (c, v)).1 (liftCluster E B) = c.1 B := by
  simp [childCoords, forgetPoint_liftCluster]

omit [Fintype P] in
theorem placedPosition_childCoords_none :
    placedPosition (childCoords wall (c, v)) (leafCluster (wall.map Embedding.some) none) = v := by
  simp [placedPosition, childCoords, leafCluster]

theorem placedPosition_childCoords_liftCluster {B : PointCluster P} (hB : B ∈ 𝒯.items) :
    placedPosition (childCoords wall (c, v)) (liftCluster E B) = placedPosition c B := by
  obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hB
  have hne : liftCluster E B ≠ leafCluster (wall.map Embedding.some) none := fun h => by
    have := h ▸ some_mem_liftCluster (E := E).2 hi
    simp [leafCluster] at this
  simp [placedPosition, childCoords, liftCluster_snd, hne, forgetPoint_liftCluster]

/-- Old items keep their centres and scales. -/
theorem offset_childCoords {B : PointCluster P} (hB : B ∈ 𝒯.items) :
    (𝒯.insertChild E hE).offset (liftCluster E B) ⊤ (childCoords wall (c, v)) = 𝒯.offset B ⊤ c ∧
      (B ∈ 𝒯.nodes → (𝒯.insertChild E hE).ratio (liftCluster E B) ⊤ (childCoords wall (c, v)) =
        𝒯.ratio B ⊤ c) := by
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    set 𝒯' := 𝒯.insertChild E hE
    set c' := childCoords wall (c, v)
    obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hB
    have hne : (liftCluster E B).1.Nonempty := ⟨some i, some_mem_liftCluster.2 hi⟩
    have hB' : liftCluster E B ∈ 𝒯'.items := (𝒯.mem_items_insertChild hE).2 (Or.inl ⟨B, hB, rfl⟩)
    have e1 := 𝒯'.offset_upperLevel hB' c'
    have e1' := 𝒯.offset_upperLevel hB c
    rw [𝒯.upperLevel_liftCluster hE hB, 𝒯.placedPosition_childCoords_liftCluster hB, ← e1'] at e1
    have e2 : B ∈ 𝒯.nodes → 𝒯'.ratio (liftCluster E B) (liftLevel E (𝒯.upperLevel B)) c' =
        𝒯.ratio B (𝒯.upperLevel B) c := fun h => by
      rw [← 𝒯.upperLevel_liftCluster hE hB, 𝒯'.ratio_upperLevel (Finset.mem_image_of_mem _ h),
        childCoords_fst_liftCluster, 𝒯.ratio_upperLevel h]
    rcases 𝒯.upperLevel_spec hB with ⟨h, -⟩ | ⟨Q, hQ, hQp, h, -⟩
    · rw [h] at e1 e2
      exact ⟨e1, e2⟩
    · obtain ⟨ihc, ihr⟩ := ih Q (lt_of_le_of_ne hQp.1 hQp.2) (𝒯.node_mem_items hQ)
      rw [h] at e1 e2
      refine ⟨?_, fun hBn => ?_⟩
      · rw [← 𝒯.offset_add_ratio_smul_offset ⟨i, hi⟩ hQp.1 le_top c,
          ← 𝒯'.offset_add_ratio_smul_offset hne (liftCluster_le_iff.2 hQp.1) le_top c', ihc,
          ihr hQ]
        exact congrArg (fun w => _ + _ • w) e1
      · rw [← 𝒯.ratio_mul_ratio hQp.1 le_top c,
          ← 𝒯'.ratio_mul_ratio (liftCluster_le_iff.2 hQp.1) le_top c', ihr hQ]
        exact congrArg (· * _) (e2 hBn)

/-- **The old points stay.** -/
theorem position_childCoords_some (i : P) :
    (𝒯.insertChild E hE).position (childCoords wall (c, v)) (some i) = 𝒯.position c i := by
  rw [position, position, ← 𝒯.liftCluster_leafCluster hE]
  exact (𝒯.offset_childCoords hE (𝒯.leafCluster_mem_items i)).1

/-- **The new point**: the centre of the level plus its scale times `v`. -/
theorem position_childCoords_none :
    (𝒯.insertChild E hE).position (childCoords wall (c, v)) none =
      match E with
      | none => v
      | some Q => 𝒯.offset Q ⊤ c + 𝒯.ratio Q ⊤ c • v := by
  have hleaf := (𝒯.insertChild E hE).leafCluster_mem_items none
  have e := (𝒯.insertChild E hE).offset_upperLevel hleaf (childCoords wall (c, v))
  rw [𝒯.upperLevel_none hE, placedPosition_childCoords_none] at e
  rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
  · exact e
  · obtain ⟨h1, h2⟩ := 𝒯.offset_childCoords hE (c := c) (v := v) (𝒯.node_mem_items (hE Q rfl))
    rw [position, ← (𝒯.insertChild _ hE).offset_add_ratio_smul_offset (Finset.singleton_nonempty none)
      (leafCluster_le_iff.2 ⟨none_mem_liftCluster.2 le_rfl,
        fun h => absurd h (none_notMem_map_some wall)⟩) le_top, h1, h2 (hE Q rfl)]
    exact congrArg (fun w => _ + _ • w) e

/-- **Admissibility with the new point**, at vanishing scales. -/
theorem isAdmissible_childCoords (hc : ∀ B ∈ 𝒯.nodes, c.1 B = 0) (hadm : 𝒯.IsAdmissible c)
    (hdiff : ∀ B ∈ 𝒯.items, 𝒯.upperLevel B = E → placedPosition c B ≠ v)
    (hpos : (∀ Q : PointCluster P, E = Q → Q.2 = true) → 0 < v 0) :
    (𝒯.insertChild E hE).IsAdmissible (childCoords wall (c, v)) ∧
      ∀ B ∈ (𝒯.insertChild E hE).nodes, (childCoords wall (c, v)).1 B = 0 := by
  have h0 : ∀ B ∈ (𝒯.insertChild E hE).nodes, (childCoords wall (c, v)).1 B = 0 := by
    intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    rw [childCoords_fst_liftCluster, hc B hB]
  obtain ⟨hd, hp⟩ := (𝒯.isAdmissible_iff_of_eq_zero hc).1 hadm
  refine ⟨((𝒯.insertChild E hE).isAdmissible_iff_of_eq_zero h0).2 ⟨?_, ?_⟩, h0⟩
  · intro X hX Y hY hne hup
    have hinj : Injective (liftLevel E) := WithTop.map_injective (liftCluster_injective E)
    rcases (𝒯.mem_items_insertChild hE).1 hX with ⟨B, hB, rfl⟩ | rfl <;>
      rcases (𝒯.mem_items_insertChild hE).1 hY with ⟨C, hC, rfl⟩ | rfl
    · rw [𝒯.upperLevel_liftCluster hE hB, 𝒯.upperLevel_liftCluster hE hC] at hup
      rw [𝒯.placedPosition_childCoords_liftCluster hB, 𝒯.placedPosition_childCoords_liftCluster hC]
      exact hd B hB C hC (fun h => hne (h ▸ rfl)) (hinj hup)
    · rw [𝒯.upperLevel_liftCluster hE hB, 𝒯.upperLevel_none hE] at hup
      rw [𝒯.placedPosition_childCoords_liftCluster hB, placedPosition_childCoords_none]
      exact hdiff B hB (hinj hup)
    · rw [𝒯.upperLevel_liftCluster hE hC, 𝒯.upperLevel_none hE] at hup
      rw [𝒯.placedPosition_childCoords_liftCluster hC, placedPosition_childCoords_none]
      exact (hdiff C hC (hinj hup).symm).symm
    · exact absurd rfl hne
  · intro X hX hX2 hup
    rcases (𝒯.mem_items_insertChild hE).1 hX with ⟨B, hB, rfl⟩ | rfl
    · rw [liftCluster_snd] at hX2
      rw [𝒯.upperLevel_liftCluster hE hB] at hup
      rw [𝒯.placedPosition_childCoords_liftCluster hB]
      exact hp B hB hX2 fun Q hQ => liftCluster_snd_eq_true
        (hup (liftCluster E Q) (by rw [hQ]; rfl))
    · rw [𝒯.upperLevel_none hE] at hup
      rw [placedPosition_childCoords_none]
      exact hpos fun Q hQ => liftCluster_snd_eq_true (hup (liftCluster E Q) (by rw [hQ]; rfl))

end ModelTree

end QuantisationTheory.BVBFV

end
