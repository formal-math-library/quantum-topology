/-
A new point between a child of a level and the level.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Cones
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.Levels
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.BulkPoint.TwoScale

/-!
# A new point between a child of a level and the level

A new point at distance of order `a` from a child `M` of a level, in units of the level, is given
in the tree with the cluster of `M` and the point inserted: its scale is `a` and that of `M`
relative to it is the old scale of `M` divided by `a`.  In the cone coordinates of the point about
`M` the configurations depend smoothly on these two scales and the other parameters.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.splitMap`: the coordinates and vector of the new point.
* `QuantisationTheory.BVBFV.ModelTree.coneDomain`: the directions above the hyperplane.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_isLogSmoothOn_splitMap`: forms with logarithmic corners
  are smooth up to the logarithms of the two scales.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

namespace ModelTree

/-- The coordinates and the vector of the new point from two scales and a direction about `M`. -/
def splitMap (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool)
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :
    TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((update z.1.1.1 M (z.1.2.1 * z.1.2.2), z.1.1.2),
    placedPosition z.1.1 M + z.1.2.1 • coneVector k σ z.2)

/-- The directions above the hyperplane when `M` is bound to it. -/
def coneDomain (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | M.2 = true → 0 < coneVector k σ w 0}

theorem contDiff_splitMap (M : PointCluster P) (k : Fin (n + 1)) (σ : Bool) :
    ContDiff ℝ ∞ (splitMap M k σ) := by
  have h1 : ContDiff ℝ ∞ fun z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) =>
      update z.1.1.1 M (z.1.2.1 * z.1.2.2) := contDiff_pi.2 fun X => by
    simp only [update_apply]
    split_ifs
    · exact contDiff_fst.snd.fst.mul contDiff_fst.snd.snd
    · exact (contDiff_apply ℝ ℝ X).comp contDiff_fst.fst.fst
  exact (h1.prodMk contDiff_fst.fst.snd).prodMk
    (((contDiff_placedPosition M).comp contDiff_fst.fst).add
      (contDiff_fst.snd.fst.smul ((contDiff_coneVector k σ).comp contDiff_snd)))

/-- The coordinates of the tree with the cluster of `M` and the new point, the point at `θ` and
`M` at the origin in its units. -/
def splitCoords (wall : Finset P) (M : PointCluster P)
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1))) : TreeCoords (Option P) n :=
  (fun X => if X = addPoint M then z.1.2.1
      else if X = mapCluster M then z.1.2.2 else z.1.1.1 (forgetPoint X),
    fun X => if X = addPoint M then z.1.1.2 M else if X = mapCluster M then 0
      else if X = leafCluster (wall.map Embedding.some) none then z.2
      else z.1.1.2 (forgetPoint X))

theorem contDiff_splitCoords (M : PointCluster P) :
    ContDiff ℝ ∞ (splitCoords (n := n) wall M) := by
  refine (contDiff_pi.2 fun X => ?_).prodMk (contDiff_pi.2 fun X => ?_)
  · split_ifs
    exacts [contDiff_fst.snd.fst, contDiff_fst.snd.snd,
      (contDiff_apply ℝ ℝ _).comp contDiff_fst.fst.fst]
  · split_ifs
    exacts [(contDiff_apply ℝ _ _).comp contDiff_fst.fst.snd, contDiff_const, contDiff_snd,
      (contDiff_apply ℝ _ _).comp contDiff_fst.fst.snd]

omit [DecidableEq P] [Fintype P] in
theorem mapCluster_ne_addPoint (A M : PointCluster P) : mapCluster A ≠ addPoint M := fun h => by
  have : (none : Option P) ∈ (mapCluster A).1 := h ▸ by simp [addPoint]
  simp [mapCluster] at this

omit [DecidableEq P] [Fintype P] in
theorem addPoint_injective : Injective (addPoint : PointCluster P → _) :=
  LeftInverse.injective forgetPoint_addPoint

variable (𝒯 : ModelTree P wall) {E : WithTop (PointCluster P)} (hE : 𝒯.IsTreeLevel E)
  {M : PointCluster P} (hM : M ∈ 𝒯.items) (hup : 𝒯.upperLevel M = E)

include hM hup in
theorem liftCluster_eq_mapCluster : liftCluster E M = mapCluster M :=
  if_neg (hup ▸ 𝒯.not_upperLevel_le hM)

include hM hup in
theorem liftCluster_ne_addPoint (B : PointCluster P) : liftCluster E B ≠ addPoint M := by
  unfold liftCluster
  split_ifs with h
  · exact fun he => 𝒯.not_upperLevel_le hM (hup.symm ▸ addPoint_injective he ▸ h)
  · exact mapCluster_ne_addPoint B M

include hM in
theorem isProperCluster_addPoint : IsProperCluster (wall.map Embedding.some) (addPoint M) := by
  refine ⟨⟨none, by simp [addPoint]⟩, fun h => Finset.disjoint_left.2 fun x hx hw => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw
    exact Bool.false_ne_true (h.symm.trans (𝒯.eq_true_of_mem hM (by simpa [addPoint] using hx) hi))
  · intro x hx
    obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hM
    have h1 : (none : Option P) ∈ (leafCluster (wall.map Embedding.some) x).1 := by
      rw [hx]; simp [addPoint]
    have h2 : some i ∈ (leafCluster (wall.map Embedding.some) x).1 := by
      rw [hx]; simpa [addPoint] using hi
    simp only [leafCluster, Finset.mem_singleton] at h1 h2
    exact Option.some_ne_none i (h2.trans h1.symm)

include hE hM hup in
theorem nested_addPoint : ∀ B ∈ (𝒯.insertChild E hE).nodes,
    addPoint M ≤ B ∨ B ≤ addPoint M ∨ Disjoint (addPoint M).1 B.1 := by
  intro X hX
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
  have hME : (M : WithTop (PointCluster P)) ≤ E := hup ▸ 𝒯.le_upperLevel M
  unfold liftCluster
  split_ifs with h
  · have hle := WithTop.coe_le_coe.1 (hME.trans h)
    exact Or.inl ⟨fun x hx => by
      cases x <;> simp_all [addPoint]
      exact hle.1 hx, hle.2⟩
  · rcases 𝒯.items_nested (𝒯.node_mem_items hB) hM with h' | h' | h'
    · exact Or.inr (Or.inl ⟨fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        simpa [addPoint] using h'.1 hi, h'.2⟩)
    · rcases eq_or_ne B M with rfl | hne
      · exact Or.inr (Or.inl ⟨fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
          simpa [addPoint] using hi, le_rfl⟩)
      · exact absurd (hup ▸ 𝒯.leastNode_le hB ⟨h', hne.symm⟩) h
    · refine Or.inr (Or.inr (Finset.disjoint_left.2 fun x hx hxB => ?_))
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hxB
      exact Finset.disjoint_left.1 h' hi (by simpa [addPoint] using hx)

/-- The tree with the cluster of a child and the new point. -/
def splitTree : ModelTree (Option P) (wall.map Embedding.some) :=
  (𝒯.insertChild E hE).addNode (addPoint M) (𝒯.isProperCluster_addPoint hM)
    (𝒯.nested_addPoint hE hM hup)

include hE hM hup in
theorem isSlot_addPoint : (𝒯.insertChild E hE).IsSlot (liftLevel E E) (addPoint M) where
  isTreeLevel := 𝒯.isTreeLevel_liftLevel hE hE
  le := by
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact le_top
    · have hle : M ≤ Q := WithTop.coe_le_coe.1 (hup ▸ 𝒯.le_upperLevel M)
      refine WithTop.coe_le_coe.2 ⟨fun x hx => ?_, by simpa [liftCluster_snd, addPoint] using hle.2⟩
      cases x with
      | none => exact none_mem_liftCluster.2 le_rfl
      | some i => exact some_mem_liftCluster.2 (hle.1 (by simpa [addPoint] using hx))
  ne := by
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact WithTop.coe_ne_top
    · exact fun he => 𝒯.liftCluster_ne_addPoint hM hup Q (WithTop.coe_inj.1 he).symm
  notMem h := by
    obtain ⟨B, -, hBe⟩ := Finset.mem_image.1 h
    exact 𝒯.liftCluster_ne_addPoint hM hup B hBe
  least X hX hle := by
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hX
    have h := none_mem_liftCluster.1 (hle.1 (by simp [addPoint]))
    rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
    · exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    · exact WithTop.coe_le_coe.2 (liftCluster_le_iff.2 (WithTop.coe_le_coe.1 h))

include hE hM hup in
/-- The children of the level in the new cluster are `M` and the new point. -/
theorem eq_or_eq_of_le_addPoint {A : PointCluster (Option P)}
    (hA : A ∈ (𝒯.insertChild E hE).items) (hle : A ≤ addPoint M)
    (hA' : (𝒯.insertChild E hE).upperLevel A = liftLevel E E) :
    A = mapCluster M ∨ A = leafCluster (wall.map Embedding.some) none := by
  rcases (𝒯.mem_items_insertChild hE).1 hA with ⟨B, hB, rfl⟩ | rfl
  swap
  · exact Or.inr rfl
  refine Or.inl ?_
  rw [𝒯.upperLevel_liftCluster hE hB] at hA'
  have hBE := WithTop.map_injective (liftCluster_injective E) hA'
  have hBM : B ≤ M := ⟨fun i hi => by
    simpa [addPoint] using hle.1 (some_mem_liftCluster.2 hi),
    by simpa [liftCluster_snd, addPoint] using hle.2⟩
  obtain rfl : B = M := by
    by_contra hne
    exact 𝒯.not_le_of_upperLevel_eq hB hM hne (hBE.trans hup.symm) hBM
  exact 𝒯.liftCluster_eq_mapCluster hM hup

omit [Fintype P] in
theorem leafCluster_none_ne_addPoint (hM' : M.1.Nonempty) :
    leafCluster (wall.map Embedding.some) none ≠ addPoint M := fun h => by
  obtain ⟨i, hi⟩ := hM'
  have : some i ∈ (leafCluster (wall.map Embedding.some) none).1 := by
    rw [h]; simpa [addPoint] using hi
  simp [leafCluster] at this

omit [Fintype P] in
theorem leafCluster_none_ne_mapCluster (A : PointCluster P) :
    leafCluster (wall.map Embedding.some) none ≠ mapCluster A := fun h => by
  have : (none : Option P) ∈ (mapCluster A).1 := h ▸ by simp [leafCluster]
  simp [mapCluster] at this

omit [Fintype P] in
theorem placedPosition_splitCoords_addPoint
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1))) :
    placedPosition (splitCoords wall M z) (addPoint M) = placedPosition z.1.1 M := by
  have h : (addPoint M).2 = M.2 := rfl
  simp [placedPosition, splitCoords, h]

omit [Fintype P] in
theorem placedPosition_splitCoords_mapCluster
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1))) :
    placedPosition (splitCoords wall M z) (mapCluster M) = 0 := by
  simp [placedPosition, splitCoords, mapCluster_ne_addPoint]

omit [Fintype P] in
theorem placedPosition_splitCoords_none (hM' : M.1.Nonempty)
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin (n + 1))) :
    placedPosition (splitCoords wall M z) (leafCluster (wall.map Embedding.some) none) = z.2 := by
  have h : (leafCluster (wall.map Embedding.some) none).2 = false := by simp [leafCluster]
  simp [placedPosition, splitCoords, leafCluster_none_ne_addPoint hM',
    leafCluster_none_ne_mapCluster, h]

include hE hM hup in
theorem splits_splitCoords (k : Fin (n + 1)) (σ : Bool)
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :
    (𝒯.insertChild E hE).Splits (liftLevel E E) (addPoint M)
      (splitCoords wall M (z.1, coneVector k σ z.2)) (childCoords wall (splitMap M k σ z)) := by
  have hMne := 𝒯.items_nonempty_fst hM
  intro A hA
  constructor
  · rintro ⟨hle, hA'⟩
    rcases 𝒯.eq_or_eq_of_le_addPoint hE hM hup hA hle hA' with rfl | rfl
    · refine ⟨fun _ => ?_, ?_⟩
      · simp [childCoords, splitMap, splitCoords, forgetPoint_mapCluster, mapCluster_ne_addPoint,
          mul_comm]
      · have e := 𝒯.placedPosition_childCoords_liftCluster (E := E) (c := (splitMap M k σ z).1)
          (v := (splitMap M k σ z).2) hM
        rw [𝒯.liftCluster_eq_mapCluster hM hup] at e
        rw [e, placedPosition_splitCoords_addPoint, placedPosition_splitCoords_mapCluster,
          smul_zero, add_zero]
        rfl
    · refine ⟨fun h => absurd h ((𝒯.insertChild E hE).ne_leaf none), ?_⟩
      rw [placedPosition_childCoords_none, placedPosition_splitCoords_addPoint,
        placedPosition_splitCoords_none hMne]
      simp [splitMap, splitCoords]
  · intro h
    rcases (𝒯.mem_items_insertChild hE).1 hA with ⟨B, hB, rfl⟩ | rfl
    swap
    · exact absurd ⟨⟨by simp [leafCluster, addPoint], by simp [leafCluster]⟩,
        𝒯.upperLevel_none hE⟩ h
    have hBM : B ≠ M := by
      rintro rfl
      refine h ⟨?_, by rw [𝒯.upperLevel_liftCluster hE hB, hup]⟩
      rw [𝒯.liftCluster_eq_mapCluster hB hup]
      exact ⟨fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        simpa [addPoint] using hi, le_rfl⟩
    have h1 := 𝒯.liftCluster_ne_addPoint hM hup B
    have h2 : liftCluster E B ≠ mapCluster M := fun he => hBM (by
      rw [← forgetPoint_liftCluster E B, he, forgetPoint_mapCluster])
    have h3 : liftCluster E B ≠ leafCluster (wall.map Embedding.some) none := fun he => by
      obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hB
      have := he ▸ (some_mem_liftCluster (E := E)).2 hi
      simp [leafCluster] at this
    exact ⟨fun _ => by
      simp [childCoords, splitMap, splitCoords, h1, h2, forgetPoint_liftCluster, hBM],
      by simp [placedPosition, childCoords, splitMap, splitCoords, h1, h2, h3,
        forgetPoint_liftCluster]⟩

theorem position_splitCoords (k : Fin (n + 1)) (σ : Bool)
    (z : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :
    (𝒯.splitTree hE hM hup).position (splitCoords wall M (z.1, coneVector k σ z.2)) =
      𝒯.levelConfiguration E (splitMap M k σ z) :=
  (position_addNode _ _ (𝒯.isSlot_addPoint hE hM hup)
    (𝒯.splits_splitCoords hE hM hup k σ z)).trans (𝒯.position_childCoords hE _)

/-- The inserted cluster lies between the child and the level. -/
theorem isAdmissible_splitCoords {c₀ : TreeCoords P n} (hc₀ : 𝒯.IsAdmissible c₀)
    (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0) {b : ℝ} (hb : M ∈ 𝒯.nodes → b = 0)
    {θ : EuclideanSpace ℝ (Fin (n + 1))} (hθ : θ ≠ 0) (hθ' : M.2 = true → 0 < θ 0) :
    (𝒯.splitTree hE hM hup).IsAdmissible (splitCoords wall M ((c₀, 0, b), θ)) ∧
      ∀ B ∈ (𝒯.splitTree hE hM hup).nodes, (splitCoords wall M ((c₀, 0, b), θ)).1 B = 0 := by
  have hMne := 𝒯.items_nonempty_fst hM
  have h0 : ∀ B ∈ (𝒯.splitTree hE hM hup).nodes,
      (splitCoords wall M ((c₀, (0 : ℝ), b), θ)).1 B = 0 := by
    intro X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · simp [splitCoords]
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    simp only [splitCoords, 𝒯.liftCluster_ne_addPoint hM hup B, if_false]
    split_ifs with h
    · refine hb ?_
      rwa [← forgetPoint_mapCluster M, ← h, forgetPoint_liftCluster]
    · rw [forgetPoint_liftCluster, hzero B hB]
  refine ⟨?_, h0⟩
  -- a vector away from all children
  set R : ℝ := 1 + ∑ A ∈ 𝒯.items, |placedPosition c₀ A 0|
  have hR : ∀ A ∈ 𝒯.items, placedPosition c₀ A 0 < R := fun A hA => by
    have := Finset.single_le_sum (fun B _ => abs_nonneg (placedPosition c₀ B 0)) hA
    linarith [le_abs_self (placedPosition c₀ A 0)]
  have hchild := 𝒯.isAdmissible_childCoords hE (v := EuclideanSpace.single (0 : Fin (n + 1)) R)
    hzero hc₀ (fun A hA _ he => (hR A hA).ne (by simp [he]))
    fun _ => by
      simpa [R] using add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg (s := 𝒯.items) fun A _ => abs_nonneg (placedPosition c₀ A 0))
  obtain ⟨hd, hp⟩ := (𝒯.isAdmissible_iff_of_eq_zero hzero).1 hc₀
  have hN : placedPosition (splitCoords wall M ((c₀, (0 : ℝ), b), θ)) (addPoint M) =
      placedPosition c₀ M := placedPosition_splitCoords_addPoint _
  have hmap : placedPosition (splitCoords wall M ((c₀, (0 : ℝ), b), θ)) (mapCluster M) = 0 :=
    placedPosition_splitCoords_mapCluster _
  have hnone : placedPosition (splitCoords wall M ((c₀, (0 : ℝ), b), θ))
      (leafCluster (wall.map Embedding.some) none) = θ := placedPosition_splitCoords_none hMne _
  have hother : ∀ B ∈ 𝒯.items, B ≠ M →
      placedPosition (splitCoords wall M ((c₀, (0 : ℝ), b), θ)) (liftCluster E B) =
        placedPosition c₀ B := by
    intro B hB hne
    have h2 : liftCluster E B ≠ mapCluster M := fun he => hne (by
      rw [← forgetPoint_liftCluster E B, he, forgetPoint_mapCluster])
    have h3 : liftCluster E B ≠ leafCluster (wall.map Embedding.some) none := fun he => by
      obtain ⟨i, hi⟩ := 𝒯.items_nonempty_fst hB
      have := he ▸ (some_mem_liftCluster (E := E)).2 hi
      simp [leafCluster] at this
    simp [placedPosition, splitCoords, 𝒯.liftCluster_ne_addPoint hM hup B, h2, h3,
      liftCluster_snd, forgetPoint_liftCluster]
  have hin : ∀ A, A = mapCluster M ∨ A = leafCluster (wall.map Embedding.some) none →
      (A ≤ addPoint M ∧ (𝒯.insertChild E hE).upperLevel A = liftLevel E E) := by
    rintro A (rfl | rfl)
    · refine ⟨⟨fun x hx => ?_, le_rfl⟩, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
        simpa [addPoint] using hi
      · rw [← 𝒯.liftCluster_eq_mapCluster hM hup, 𝒯.upperLevel_liftCluster hE hM, hup]
    · exact ⟨⟨by simp [leafCluster, addPoint], by simp [leafCluster]⟩, 𝒯.upperLevel_none hE⟩
  refine isAdmissible_addNode _ _ (𝒯.isSlot_addPoint hE hM hup) hchild.2 h0 hchild.1 ?_ ?_ ?_ ?_ ?_
  · intro A hA hcase
    rcases (𝒯.mem_items_insertChild hE).1 hA with ⟨B, hB, rfl⟩ | rfl
    · rw [hother B hB fun he => hcase (hin _ (Or.inl (by
          rw [he, 𝒯.liftCluster_eq_mapCluster hM hup]))),
        𝒯.placedPosition_childCoords_liftCluster hB]
    · exact absurd (hin _ (Or.inr rfl)) hcase
  · intro A hA hA' hle
    rcases (𝒯.mem_items_insertChild hE).1 hA with ⟨B, hB, rfl⟩ | rfl
    · have hBM : B ≠ M := fun he =>
        hle (hin _ (Or.inl (by rw [he, 𝒯.liftCluster_eq_mapCluster hM hup]))).1
      rw [𝒯.upperLevel_liftCluster hE hB] at hA'
      rw [hN, hother B hB hBM]
      exact hd M hM B hB hBM.symm
        (hup.trans (WithTop.map_injective (liftCluster_injective E) hA').symm)
    · exact absurd (hin _ (Or.inr rfl)).1 hle
  · intro A hA B hB hne hleA hleB hA' hB'
    rcases 𝒯.eq_or_eq_of_le_addPoint hE hM hup hA hleA hA' with rfl | rfl <;>
      rcases 𝒯.eq_or_eq_of_le_addPoint hE hM hup hB hleB hB' with rfl | rfl
    · exact absurd rfl hne
    · rw [hmap, hnone]; exact hθ.symm
    · rw [hmap, hnone]; exact hθ
    · exact absurd rfl hne
  · intro hM2 hflat
    rw [hN]
    exact hp M hM hM2 fun Q hQ => liftCluster_snd_eq_true
      (hflat (liftCluster E Q) (by rw [← hup, hQ]; rfl))
  · intro hM2 A hA hA2 hle hA'
    rcases 𝒯.eq_or_eq_of_le_addPoint hE hM hup hA hle hA' with rfl | rfl
    · exact absurd ((show M.2 = true from hM2).symm.trans hA2) (by simp)
    · rw [hnone]; exact hθ' hM2

include hE hM hup in
/-- **The configurations between a child and the level.** -/
theorem exists_isLogSmoothOn_splitMap
    (hΩ : IsHalfSpaceLogForm (wall.map Embedding.some) U Ω) {c₀ : TreeCoords P n}
    (hc₀ : 𝒯.IsAdmissible c₀) (hzero : ∀ B ∈ 𝒯.nodes, c₀.1 B = 0)
    (hU : ∀ i, 𝒯.position c₀ i ∈ U) (k : Fin (n + 1)) (σ : Bool) {b : ℝ}
    (hb : M ∈ 𝒯.nodes → b = 0) {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : M.2 = true → 0 ≤ coneVector k σ w₀ 0) :
    ∃ O : Set ((TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)), IsOpen O ∧
      ((c₀, 0, b), w₀) ∈ O ∧
      IsLogSmoothOn (coordinateLogs (scalePairLogs 𝒯.scaleLog) n) O
          (O ∩ scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ)
          (configurationPullback Ω (𝒯.levelConfiguration E ∘ splitMap M k σ)) ∧
        ∀ z ∈ O ∩ scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ,
          0 < 𝒯.levelPoint E (splitMap M k σ z).1 (splitMap M k σ z).2 0 := by
  classical
  set T := 𝒯.splitTree hE hM hup
  set L := coordinateLogs (scalePairLogs 𝒯.scaleLog) n
  set s₀ : Set ((TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    scalePairPositive (𝒯.positiveCoords n) ×ˢ coneDomain M k σ
  have hMne := 𝒯.items_nonempty_fst hM
  let Φ : (TreeCoords P n × ℝ × ℝ) × EuclideanSpace ℝ (Fin n) → TreeCoords (Option P) n :=
    fun z => splitCoords wall M (z.1, coneVector k σ z.2)
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_splitCoords M).comp
    (contDiff_fst.prodMk ((contDiff_coneVector k σ).comp contDiff_snd))
  have hposz : ∀ z ∈ s₀, ∀ B ∈ T.nodes, 0 < (Φ z).1 B := by
    intro z hz X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · simpa [Φ, splitCoords] using hz.1.2.1
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    simp only [Φ, splitCoords, 𝒯.liftCluster_ne_addPoint hM hup B, if_false]
    split_ifs
    · exact hz.1.2.2
    · rw [forgetPoint_liftCluster]; exact hz.1.1.2 B hB
  have hlog : ∀ B ∈ T.nodes, IsLogSmoothOn L univ s₀ fun z => Real.log ((Φ z).1 B) := by
    intro X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · exact (isLogSmoothOn_apply (ℓ := L) (Sum.inl (Sum.inr true))).congr fun z _ => by
        simp [Φ, L, splitCoords, coordinateLogs, scalePairLogs]
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    by_cases h : liftCluster E B = mapCluster M
    · exact (isLogSmoothOn_apply (ℓ := L) (Sum.inl (Sum.inr false))).congr fun z _ => by
        simp [Φ, L, splitCoords, coordinateLogs, scalePairLogs, h, mapCluster_ne_addPoint]
    · exact (isLogSmoothOn_apply (ℓ := L) (Sum.inl (Sum.inl ⟨B, hB⟩))).congr fun z _ => by
        simp [Φ, L, splitCoords, coordinateLogs, scalePairLogs, h,
          𝒯.liftCluster_ne_addPoint hM hup B, forgetPoint_liftCluster, scaleLog]
  have hg : ∀ z, T.position (Φ z) = (𝒯.levelConfiguration E ∘ splitMap M k σ) z :=
    𝒯.position_splitCoords hE hM hup k σ
  have hUg : ∀ o, (𝒯.levelConfiguration E ∘ splitMap M k σ) ((c₀, (0 : ℝ), b), w₀) o ∈ U := by
    have hsplit : ∀ B ∈ 𝒯.nodes,
        (splitMap M k σ ((c₀, (0 : ℝ), b), w₀)).1.1 B = 0 := fun B hB => by
      by_cases h : B = M
      · simp [splitMap, h]
      · simp [splitMap, h, hzero B hB]
    have hposeq : 𝒯.position (splitMap M k σ ((c₀, (0 : ℝ), b), w₀)).1 = 𝒯.position c₀ :=
      𝒯.position_congr (fun B hB => by rw [hsplit B hB, hzero B hB]) fun A _ => rfl
    intro o
    obtain ⟨i, hi⟩ := hMne
    cases o with
    | some j =>
      show 𝒯.position (splitMap M k σ ((c₀, (0 : ℝ), b), w₀)).1 j ∈ U
      rw [hposeq]; exact hU j
    | none =>
      show 𝒯.levelPoint E _ _ ∈ U
      rcases eq_or_ne_top E with rfl | ⟨Q, rfl⟩
      · have hv : 𝒯.position c₀ i = placedPosition c₀ M := by
          have := 𝒯.offset_leafCluster_of_eq_zero hzero hM (𝒯.leafCluster_le_of_mem hM hi)
          rwa [hup] at this
        convert hU i using 1
        rw [hv]
        show (0 : EuclideanSpace ℝ (Fin (n + 1))) + (1 : ℝ) • _ = _
        simp [splitMap]
      · have hMQ : M ≤ Q := WithTop.coe_le_coe.1 (hup ▸ 𝒯.le_upperLevel M)
        have hiQ : i ∈ Q.1 := hMQ.1 hi
        rw [𝒯.levelPoint_of_eq_zero hE hsplit rfl _ hiQ, hposeq]
        exact hU i
  by_cases hcase : M.2 = true ∧ coneVector k σ w₀ 0 = 0
  · obtain ⟨hM2, hθ0⟩ := hcase
    have hi : (none : Option P) ∉ wall.map Embedding.some := none_notMem_map_some wall
    have hflag : ∀ B ∈ T.nodes, (none : Option P) ∈ B.1 → B.2 = true := by
      intro X hX hnone
      rcases Finset.mem_insert.1 hX with rfl | hX
      · exact hM2
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
      rw [liftCluster_snd]
      have hle := WithTop.coe_le_coe.1
        ((hup ▸ 𝒯.le_upperLevel M).trans (none_mem_liftCluster.1 hnone))
      exact Bool.eq_true_of_true_le (hM2 ▸ hle.2)
    have hnot : (({none}, true) : PointCluster (Option P)) ∉ T.nodes := fun h => by
      obtain ⟨i, hiM⟩ := hMne
      rcases Finset.mem_insert.1 h with h | h
      · have : some i ∈ (addPoint M).1 := by simpa [addPoint] using hiM
        rw [← h] at this
        simp at this
      · obtain ⟨B, hB, hBe⟩ := Finset.mem_image.1 h
        obtain ⟨j, hj⟩ := 𝒯.nonempty_fst B hB
        have := hBe ▸ (some_mem_liftCluster (E := E)).2 hj
        simp at this
    have hleaf : ∀ z, (Φ z).2 (leafCluster (wall.map Embedding.some) none) =
        coneVector k σ z.2 := fun z => by
      simp [Φ, splitCoords, leafCluster_none_ne_addPoint hMne, leafCluster_none_ne_mapCluster]
    have hraised : T.IsAdmissible ((Φ ((c₀, (0 : ℝ), b), w₀)).1,
        update (Φ ((c₀, (0 : ℝ), b), w₀)).2 (leafCluster (wall.map Embedding.some) none)
          ((Φ ((c₀, (0 : ℝ), b), w₀)).2 (leafCluster (wall.map Embedding.some) none) +
            EuclideanSpace.single 0 1)) := by
      have hθpos : 0 < (coneVector k σ w₀ + EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin (n + 1))) 0 := by simp [hθ0]
      convert (𝒯.isAdmissible_splitCoords hE hM hup hc₀ hzero hb
        (θ := coneVector k σ w₀ + EuclideanSpace.single 0 1)
        (fun he => by simp [he] at hθpos) fun _ => hθpos).1 using 1
      refine Prod.ext rfl (funext fun X => ?_)
      by_cases hX : X = leafCluster (wall.map Embedding.some) none
      · subst hX
        simp [Φ, splitCoords, leafCluster_none_ne_addPoint hMne, leafCluster_none_ne_mapCluster]
      · simp [Φ, splitCoords, hX]
    have hupN : T.upperLevel (leafCluster (wall.map Embedding.some) none) = (addPoint M :) :=
      upperLevel_addNode_of_le _ _ (𝒯.isSlot_addPoint hE hM hup) (leafCluster_none_ne_addPoint hMne)
        ⟨by simp [leafCluster, addPoint], by simp [leafCluster]⟩ (𝒯.upperLevel_none hE)
    have hzero' : ∀ B ∈ T.nodes, (Φ ((c₀, (0 : ℝ), b), w₀)).1 B = 0 :=
      fun B hB => (𝒯.isAdmissible_splitCoords hE hM hup hc₀ hzero hb
        (θ := EuclideanSpace.single 0 1) (by simp) fun _ => by simp).2 B hB
    obtain ⟨O, hO, hzO, hF, hp⟩ :=
      T.exists_isLogSmoothOn_configurationPullback_wallLift hi hflag hnot hΩ (ℓ := L) (s₀ := s₀)
        (Φ := Φ) (g := 𝒯.levelConfiguration E ∘ splitMap M k σ) hΦ hzero'
        (by rw [hleaf]; exact hθ0) ⟨1, hraised⟩ (fun X hX hne hX' => by
          rw [hleaf]
          rw [hupN] at hX'
          rcases ((𝒯.insertChild E hE).mem_items_addNode _ _).1 hX with rfl | hX₀
          · exact absurd hX'.le (T.not_upperLevel_le hX)
          by_cases hc : X ≤ addPoint M ∧ (𝒯.insertChild E hE).upperLevel X = liftLevel E E
          · rcases 𝒯.eq_or_eq_of_le_addPoint hE hM hup hX₀ hc.1 hc.2 with rfl | rfl
            · simpa [Φ, splitCoords, placedPosition, mapCluster_ne_addPoint] using
                (coneVector_ne_zero k w₀ σ).symm
            · exact absurd rfl hne
          · have h1 : T.upperLevel X = (𝒯.insertChild E hE).upperLevel X :=
              upperLevel_addNode_of_not _ _ (𝒯.isSlot_addPoint hE hM hup) hX₀ hc
            exact absurd ((𝒯.insertChild E hE).isTreeLevel_upperLevel hX₀ _ (h1.symm.trans hX'))
              (𝒯.isSlot_addPoint hE hM hup).notMem)
        hUg hg (fun z hz => ⟨hposz z hz, by rw [hleaf]; exact hz.2 hM2⟩) hlog (by
          have hk : k ≠ 0 := fun hk => by
            rw [hk, coneVector, insertCoord_apply_same] at hθ0
            exact abs_pos.1 (abs_coneSign σ ▸ one_pos) hθ0
          obtain ⟨j, hj⟩ := (Fin.eq_self_or_eq_succAbove k 0).resolve_left hk.symm
          refine (isLogSmoothOn_apply (ℓ := L) (Sum.inr j)).congr fun z _ => ?_
          rw [hleaf, coneVector, hj, insertCoord_apply_succAbove]
          simp [L, coordinateLogs])
    exact ⟨O, hO, hzO, hF, fun z hz => hp z hz none hi⟩
  · obtain ⟨O, hO, hzO, hF, hp⟩ := T.exists_isLogSmoothOn_configurationPullback hΩ (ℓ := L)
      (s₀ := s₀) (g := 𝒯.levelConfiguration E ∘ splitMap M k σ) (z₀ := ((c₀, (0 : ℝ), b), w₀)) hΦ
      (𝒯.isAdmissible_splitCoords hE hM hup hc₀ hzero hb (coneVector_ne_zero k w₀ σ)
        fun h => (hw₀ h).lt_of_ne' fun h0 => hcase ⟨h, h0⟩).1
      hUg hg hposz hlog
    exact ⟨O, hO, hzO, hF, fun z hz => hp z hz none (none_notMem_map_some wall)⟩

end ModelTree

end QuantisationTheory.BVBFV

end
