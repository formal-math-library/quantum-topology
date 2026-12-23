/-
The cells between parallel flat discs are prisms over their middle polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.NormalSurfaces.Crushing.ParallelFibres
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells

/-!
# The parallel cells of a cut complex

A position between two discs of one type has as its cell the room between the two, whose corners
are two over each edge of the tetrahedron that crosses the discs.  The sides through a corner are
the disc of that corner and the faces at the edge.  So the faces of the cell are those of the
middle polygon, at the bottom, at the top or across, and each segment across runs in one gap of an
edge of the complex, seen alike from all tetrahedra at it.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsBetween`: the position is between two discs of a type.
* `LowDimensionalTopology.Tower.card_not_between_le`: the other positions are boundedly many.
* `LowDimensionalTopology.Tower.cutBody_eq_room`: the cell is the room.
* `LowDimensionalTopology.Tower.betweenCorner_bijective`, `cutSides_betweenCorner`: the cell is the prism
  over the edges across the discs, with the same faces.
* `LowDimensionalTopology.Tower.cutPoint_betweenCorner`, `gapIndex_succ_lt`: where its corners lie.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ} {p q : Position x t} {k k' : Fin 7}
  {y : Fin 4 → ℝ}

/-- The position lies between two discs of the type `k`. -/
def IsBetween (p : Position x t) (k : Fin 7) : Prop :=
  0 < (p k : ℕ) ∧ (p k : ℕ) < x (t, k.castLE (by norm_num))

/-- A tetrahedron has at most `2 ^ 7` positions that lie between no two discs of a type. -/
theorem card_not_between_le : Nat.card {p : Position x t // ∀ k, ¬IsBetween p k} ≤ 2 ^ 7 := by
  have hinj : Function.Injective
      fun (p : {p : Position x t // ∀ k, ¬IsBetween p k}) (k : Fin 7) =>
        decide ((p.1 k : ℕ) = 0) := by
    intro p q h
    refine Subtype.ext (funext fun k => Fin.ext ?_)
    have e := decide_eq_decide.1 (congrFun h k)
    have hp := p.2 k
    have hq := q.2 k
    have := (p.1 k).isLt
    have := (q.1 k).isLt
    simp only [IsBetween, not_and, not_lt] at hp hq
    omega
  simpa using Nat.card_le_card_of_injective _ hinj

/-- The room of a position between two discs: the levels of the type between their bands. -/
def room (p : Position x t) (k : Fin 7) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧
    discLevel x t k y ∈ Icc ((p k : ℕ) + 1 / 4 : ℝ) ((p k : ℕ) + 3 / 4)}

/-- A cell lies in the room. -/
theorem cutBody_subset_room (hk : IsBetween p k) : cutBody (positionCuts p) ⊆ room p k := by
  intro y hy
  have h₁ := hy.2 (.inr ⟨(k, true), hk.1⟩)
  have h₂ := hy.2 (.inr ⟨(k, false), hk.2⟩)
  rw [cutForm_positionCuts p _ hy.1] at h₁ h₂
  simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
  exact ⟨mem_stdSimplex_of_mem_cutBody hy, by linarith, by linarith⟩

/-- The level in a room keeps away from the ends. -/
theorem level_mem_of_mem_room (hk : IsBetween p k) (hy : y ∈ room p k) :
    1 / 2 < discLevel x t k y ∧ discLevel x t k y < x (t, k.castLE (by norm_num)) + 1 / 2 := by
  have h₁ : (1 : ℝ) ≤ (p k : ℕ) := by exact_mod_cast hk.1
  have h₂ : ((p k : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hk.2
  exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩

/-- No other type has its level among its discs at a point of a room. -/
theorem eq_of_mem_room (hx : IsDiscNumbers x) (hk : IsBetween p k) (hy : y ∈ room p k)
    (h₀ : 1 / 2 < discLevel x t k' y)
    (h₁ : discLevel x t k' y < x (t, k'.castLE (by norm_num)) + 1 / 2) : k' = k :=
  hx.isFlatCoordinates.eq_of_discLevel (t := (t, false)) (y := ⟨y, hy.1⟩) h₀ h₁
    (level_mem_of_mem_room hk hy).1 (level_mem_of_mem_room hk hy).2

/-- A room is off the open bands. -/
theorem notMem_flatBand_of_mem_room (hx : IsDiscNumbers x) (hk : IsBetween p k)
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) ∈ room p k) :
    y ∉ flatBand x t {r | |r| < 1 / 4} := by
  rintro ⟨k', j, hj, hr⟩
  rw [mem_ofPred_eq, abs_lt] at hr
  have hj' : (j : ℝ) + 1 ≤ x (t, k'.castLE (by norm_num)) := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  obtain rfl := eq_of_mem_room hx hk hy (k' := k') (by linarith) (by linarith)
  obtain ⟨-, hy1, hy2⟩ := hy
  rcases Nat.lt_or_ge j (p k' : ℕ) with h | h
  · have : (j : ℝ) + 1 ≤ (p k' : ℕ) := by exact_mod_cast h
    linarith
  · have : ((p k' : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    linarith

/-- **The cell of a position between two discs is their room.** -/
theorem cutBody_eq_room (hx : IsDiscNumbers x) (hk : IsBetween p k)
    (hne : (cutBody (positionCuts p)).Nonempty) : cutBody (positionCuts p) = room p k := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine (cutBody_subset_room hk).antisymm fun y hy => ?_
  refine mem_cutBody_of_segment (y := ⟨y₀, mem_stdSimplex_of_mem_cutBody hy₀⟩) (z := ⟨y, hy.1⟩)
    hy₀ fun w r hr hw => notMem_flatBand_of_mem_room hx hk ⟨w.2, ?_⟩
  have h₀ := (cutBody_subset_room hk hy₀).2
  have e : discLevel x t k (w : Fin 4 → ℝ) =
      (1 - r) * discLevel x t k y₀ + r * discLevel x t k y := by
    rw [show (w : Fin 4 → ℝ) = (1 - r) • y₀ + r • y from hw]
    simp only [discLevel_eq_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [e]
  exact (convex_Icc _ _) h₀ hy.2 (by linarith [hr.2]) hr.1 (by ring)

/-- A position lies between discs of one type only, if its cell is not empty. -/
theorem IsBetween.unique (hx : IsDiscNumbers x) (hk : IsBetween p k) (hk' : IsBetween p k')
    (hne : (cutBody (positionCuts p)).Nonempty) : k' = k := by
  obtain ⟨y, hy⟩ := hne
  exact eq_of_mem_room hx hk (cutBody_subset_room hk hy)
    (level_mem_of_mem_room hk' (cutBody_subset_room hk' hy)).1
    (level_mem_of_mem_room hk' (cutBody_subset_room hk' hy)).2

/-- **Only the two discs of its type bound the cell.** -/
theorem fst_eq_of_cutForm_eq_zero (hx : IsDiscNumbers x) (hk : IsBetween p k)
    (hy : y ∈ cutBody (positionCuts p)) {i : PositionSide p}
    (h : cutForm (positionCuts p) (.inr i) y = 0) : i.1.1 = k := by
  rw [cutForm_positionCuts p i hy.1] at h
  obtain ⟨⟨k', s⟩, hs⟩ := i
  show k' = k
  refine eq_of_mem_room hx hk (cutBody_subset_room hk hy) ?_ ?_ <;> cases s <;>
    simp only [if_true, Bool.false_eq_true, if_false] at hs h
  · linarith [((p k' : ℕ).cast_nonneg : (0 : ℝ) ≤ _)]
  · linarith [(show (1 : ℝ) ≤ (p k' : ℕ) by exact_mod_cast hs)]
  · linarith [(show ((p k' : ℕ) : ℝ) + 1 ≤ x (t, k'.castLE (by norm_num)) by exact_mod_cast hs)]
  · linarith [(show ((p k' : ℕ) : ℝ) ≤ x (t, k'.castLE (by norm_num)) by
      exact_mod_cast Nat.le_of_lt_succ (p k').isLt)]

/-- Two positions with cells and the same place between discs of one type are one. -/
theorem eq_of_between (hx : IsDiscNumbers x) (hk : IsBetween p k) (hpq : p k = q k)
    (hne : (cutBody (positionCuts p)).Nonempty) (hneq : (cutBody (positionCuts q)).Nonempty) :
    p = q := by
  have hkq : IsBetween q k := by rw [IsBetween, ← hpq]; exact hk
  obtain ⟨y, hy⟩ := hne
  have hyq : y ∈ cutBody (positionCuts q) := by
    rw [cutBody_eq_room hx hkq hneq]
    refine ⟨mem_stdSimplex_of_mem_cutBody hy, ?_⟩
    rw [← hpq]
    exact (cutBody_subset_room hk hy).2
  refine funext fun k' => Fin.ext ?_
  by_contra hne'
  have key : ∀ a b : Position x t, y ∈ cutBody (positionCuts a) → y ∈ cutBody (positionCuts b) →
      ¬(a k' : ℕ) < (b k' : ℕ) := by
    intro a b ha hb h
    have h₁ := ha.2 (.inr ⟨(k', false), by
      exact Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (b k').isLt)⟩)
    have h₂ := hb.2 (.inr ⟨(k', true), show 0 < (b k' : ℕ) by omega⟩)
    rw [cutForm_positionCuts a _ ha.1] at h₁
    rw [cutForm_positionCuts b _ hb.1] at h₂
    simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
    have : ((a k' : ℕ) : ℝ) + 1 ≤ (b k' : ℕ) := by exact_mod_cast h
    linarith
  rcases lt_or_gt_of_ne hne' with h | h
  exacts [key p q hy hyq h, key q p hyq hy h]

/-- The edges of the tetrahedron across the discs of a type, each from the side of its separated
corners. -/
abbrev CrossingEdge (k : Fin 7) : Type :=
  {e : Fin 4 × Fin 4 // e.1 ∈ separatedCorners k ∧ e.2 ∉ separatedCorners k}

/-- An edge across a disc has two ends. -/
theorem CrossingEdge.ne (e : CrossingEdge k) : e.1.1 ≠ e.1.2 := fun h => e.2.2 (h ▸ e.2.1)

/-- **The weights of the levels across an edge differ by the number of its gaps.** -/
theorem discWeight_sub_eq_edgeGaps (hx : IsDiscNumbers x)
    (hk : 0 < x (t, k.castLE (by norm_num))) (e : CrossingEdge k) :
    discWeight x t k e.1.2 - discWeight x t k e.1.1 = edgeGaps x t e.1.1 e.1.2 := by
  obtain ⟨⟨a, b⟩, ha, hb⟩ := e
  show discWeight x t k b - discWeight x t k a = edgeGaps x t a b
  obtain ⟨k, hk7⟩ := k
  by_cases h4 : k < 4
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 4, c.val = k := ⟨⟨k, h4⟩, rfl⟩
    have hsep := (by decide : ∀ (c : Fin 4) (h : c.val < 7),
      separatedCorners ⟨c.val, h⟩ = {c}) c hk7
    rw [hsep, Finset.mem_singleton] at ha
    subst ha
    simp [discWeight, h4, edgeGaps_self]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    have ha' := (mem_separatedCorners_square l a).1 ha
    have hb' : ¬IsNearSide l b := fun h => hb ((mem_separatedCorners_square l b).2 h)
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hk' : 0 < squares x t l := hk
    have hzero : ∀ l', l' ≠ l → squares x t l' = 0 := fun l' hne => by
      rcases hx.compatible t ⟨l'.val + 4, by omega⟩ ⟨l.val + 4, by omega⟩
        (show 4 ≤ l'.val + 4 by omega) (show 4 ≤ l.val + 4 by omega)
        (fun h => hne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))) with h | h
      · exact h
      · exact absurd h hk'.ne'
    have e1 : edgeGaps x t a b = triangles x t a + triangles x t b + 1 +
        ∑ j : Fin 3, if IsNearSide j a ↔ IsNearSide j b then 0 else squares x t j :=
      hx.isFlatCoordinates.edgeGaps_eq (t := (t, false)) hab
    rw [Finset.sum_eq_single l (fun j _ hj => by simp [hzero j hj]) (by simp),
      if_neg fun h => hb' (h.1 ha')] at e1
    simp only [discWeight, dif_neg h4, Nat.add_sub_cancel, if_pos ha', if_neg hb', e1]
    push_cast
    ring

/-- The levels split the corners. -/
theorem isLevelSplit_discWeight (hx : IsDiscNumbers x) (t : τ) (k : Fin 7) :
    IsLevelSplit (separatedCorners k) (discWeight x t k)
      ((x (t, k.castLE (by norm_num)) : ℝ) + 1) :=
  hx.isFlatCoordinates.isLevelSplit (t, false) k

/-- The number, from the end `a`, of the gap in which the cell crosses an edge at `a`. -/
def gapIndex (p : Position x t) (k : Fin 7) (a : Fin 4) : ℕ :=
  (p k : ℕ) + if k.val < 4 then 0 else triangles x t a

/-- The number of the gap, in levels. -/
theorem cast_gapIndex (p : Position x t) {a : Fin 4} (ha : a ∈ separatedCorners k) :
    (gapIndex p k a : ℝ) = (p k : ℕ) - discWeight x t k a := by
  obtain ⟨k, hk7⟩ := k
  unfold gapIndex
  by_cases h4 : k < 4
  · have := (by decide : ∀ (c : Fin 4) (h : c.val < 7), separatedCorners ⟨c.val, h⟩ = {c})
      ⟨k, h4⟩ hk7
    rw [this, Finset.mem_singleton] at ha
    simp [discWeight, h4, ha, edgeGaps_self]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp [discWeight, h4, (mem_separatedCorners_square l a).1 ha]

/-- The gap is between two points of the edge. -/
theorem gapIndex_succ_lt (hx : IsDiscNumbers x) (hk : IsBetween p k) (e : CrossingEdge k) :
    0 < gapIndex p k e.1.1 ∧ gapIndex p k e.1.1 + 1 < edgeGaps x t e.1.1 e.1.2 := by
  refine ⟨Nat.lt_of_lt_of_le hk.1 (Nat.le_add_right _ _), ?_⟩
  have h₁ := cast_gapIndex p e.2.1
  have h₂ := discWeight_sub_eq_edgeGaps hx (hk.1.trans hk.2) e
  have h₃ := (isLevelSplit_discWeight hx t k).le _ e.2.2
  have h₄ : ((p k : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hk.2
  exact_mod_cast show ((gapIndex p k e.1.1 : ℝ) + 1 < edgeGaps x t e.1.1 e.1.2) by linarith

/-- The side of the cell at the disc below or above. -/
def betweenSide (hk : IsBetween p k) : Bool → PositionSide p
  | true => ⟨(k, true), hk.1⟩
  | false => ⟨(k, false), hk.2⟩

/-- The place of a corner on its edge. -/
def cornerRatio (p : Position x t) (k : Fin 7) (c : CrossingEdge k × Bool) : ℝ :=
  ((gapIndex p k c.1.1.1 : ℝ) + if c.2 then 1 / 4 else 3 / 4) / edgeGaps x t c.1.1.1 c.1.1.2

/-- The two ends of a segment across the cell. -/
def cornerEnds (c : CrossingEdge k × Bool) : Fin 4 × Fin 4 :=
  if c.2 then (c.1.1.1, c.1.1.2) else (c.1.1.2, c.1.1.1)

variable (hx : IsDiscNumbers x) (hk : IsBetween p k)
include hx hk

/-- The corner lies on its edge in the gap of the cell, and in the room. -/
theorem edgePoint_mem_room (c : CrossingEdge k × Bool) :
    edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c) ∈ room p k ∧
      discLevel x t k (edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c)) =
        (p k : ℕ) + if c.2 then 1 / 4 else 3 / 4 := by
  have hd := discWeight_sub_eq_edgeGaps hx (hk.1.trans hk.2) c.1
  obtain ⟨-, hlt⟩ := gapIndex_succ_lt hx hk c.1
  have hlt' : (gapIndex p k c.1.1.1 : ℝ) + 1 < edgeGaps x t c.1.1.1 c.1.1.2 := by exact_mod_cast hlt
  have hg := cast_gapIndex p c.1.2.1
  have hN : (0 : ℝ) < edgeGaps x t c.1.1.1 c.1.1.2 := by
    linarith [((gapIndex p k c.1.1.1).cast_nonneg : (0 : ℝ) ≤ _)]
  set s : ℝ := if c.2 then 1 / 4 else 3 / 4 with hs
  have hs' : 1 / 4 ≤ s ∧ s ≤ 3 / 4 := by rw [hs]; split_ifs <;> norm_num
  have hlev : discLevel x t k (edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c)) = (p k : ℕ) + s := by
    have hr : cornerRatio p k c * edgeGaps x t c.1.1.1 c.1.1.2 = (gapIndex p k c.1.1.1 : ℝ) + s :=
      div_mul_cancel₀ _ hN.ne'
    rw [← hd] at hr
    simp [discLevel_eq_sum, edgePoint, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    linarith
  have hr0 : 0 ≤ cornerRatio p k c :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)) hN.le
  have hr1 : cornerRatio p k c ≤ 1 := by
    rw [cornerRatio, div_le_one hN]
    linarith
  refine ⟨⟨⟨fun b => ?_, ?_⟩, ?_⟩, hlev⟩
  · simp only [edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp [edgePoint, Finset.sum_add_distrib]
  · rw [hlev, mem_Icc]; constructor <;> linarith

/-- The ends of a segment across the cell lie on the two sides of its disc. -/
theorem positionCuts_cornerEnds (c : CrossingEdge k × Bool) :
    positionCuts p (betweenSide hk c.2) (cornerEnds c).1 < 0 ∧
      0 < positionCuts p (betweenSide hk c.2) (cornerEnds c).2 := by
  have hs := isLevelSplit_discWeight hx t k
  have h₁ := hs.nonpos _ c.1.2.1
  have h₂ := hs.le _ c.1.2.2
  have h₃ : (1 : ℝ) ≤ (p k : ℕ) := by exact_mod_cast hk.1
  have h₄ : ((p k : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hk.2
  obtain ⟨e, _ | _⟩ := c <;> simp [betweenSide, cornerEnds, positionCuts] <;>
    constructor <;> linarith

/-- The zero of the disc of a corner on its edge is the corner. -/
theorem edgeZero_cornerEnds (c : CrossingEdge k × Bool) :
    edgeZero (positionCuts p (betweenSide hk c.2)) (cornerEnds c).1 (cornerEnds c).2 =
      edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c) := by
  have hd := discWeight_sub_eq_edgeGaps hx (hk.1.trans hk.2) c.1
  have hg := cast_gapIndex p c.1.2.1
  obtain ⟨-, hlt⟩ := gapIndex_succ_lt hx hk c.1
  have hN : (edgeGaps x t c.1.1.1 c.1.1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne := c.1.ne
  set s : ℝ := if c.2 then 1 / 4 else 3 / 4 with hs
  have hr : cornerRatio p k c = ((p k : ℕ) - discWeight x t k c.1.1.1 + s) /
      (discWeight x t k c.1.1.2 - discWeight x t k c.1.1.1) := by
    rw [cornerRatio, hg, hd]
  rw [← hd] at hN
  obtain ⟨e, u⟩ := c
  have hN' : discWeight x t k e.1.1 - discWeight x t k e.1.2 ≠ 0 := fun h => hN (by linarith)
  funext v
  cases u <;> simp only [cornerEnds, betweenSide, if_true, Bool.false_eq_true, if_false] at hs hr ⊢
  all_goals
    rcases eq_or_ne v e.1.1 with rfl | h₁
    · simp [edgeZero, edgePoint, positionCuts, hr, hs, hne]
      field_simp
      ring
    rcases eq_or_ne v e.1.2 with rfl | h₂
    · simp [edgeZero, edgePoint, positionCuts, hr, hs, hne.symm]
      field_simp
      ring
    simp [edgeZero, edgePoint, h₁, h₂]

variable (hne : (cutBody (positionCuts p)).Nonempty)
include hne

/-- The corner of the cell at an end of a segment across it. -/
def betweenCorner (c : CrossingEdge k × Bool) : CutCorner (positionCuts p) :=
  .inr ⟨(betweenSide hk c.2, cornerEnds c), (positionCuts_cornerEnds hx hk c).1,
    (positionCuts_cornerEnds hx hk c).2, fun i hi => by
      obtain ⟨hroom, hlev⟩ := edgePoint_mem_room hx hk c
      rw [edgeZero_cornerEnds hx hk c]
      have hmem := (cutBody_eq_room hx hk hne).ge hroom
      refine (hmem.2 (.inr i)).lt_of_ne' fun h => hi ?_
      have hki := fst_eq_of_cutForm_eq_zero hx hk hmem h
      rw [cutForm_positionCuts p i hmem.1] at h
      obtain ⟨⟨k', s⟩, hs⟩ := i
      obtain rfl : k' = k := hki
      obtain ⟨e, u⟩ := c
      cases s <;> cases u <;> first
        | exact rfl
        | (simp only [if_true, Bool.false_eq_true, if_false] at h hlev; linarith)⟩

/-- **The corners lie in the gaps of the edges.** -/
theorem cutPoint_betweenCorner (c : CrossingEdge k × Bool) :
    cutPoint _ (betweenCorner hx hk hne c) = edgePoint c.1.1.1 c.1.1.2 (cornerRatio p k c) :=
  edgeZero_cornerEnds hx hk c

/-- **The sides at a corner: its disc and the faces at its edge.** -/
theorem cutSides_betweenCorner [DecidableEq (PositionSide p)] (c : CrossingEdge k × Bool) :
    cutSides (positionCuts p) (betweenCorner hx hk hne c) = insert (.inr (betweenSide hk c.2))
      (((Finset.univ.erase c.1.1.1).erase c.1.1.2).image .inl) := by
  obtain ⟨e, _ | _⟩ := c
  · show insert _ (((Finset.univ.erase e.1.2).erase e.1.1).image _) = _
    rw [Finset.erase_right_comm]
  · rfl

/-- **Every corner of the cell is an end of one segment across it.** -/
theorem betweenCorner_bijective : Function.Bijective (betweenCorner hx hk hne) := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, he⟩, u⟩ ⟨⟨⟨a', b'⟩, he'⟩, u'⟩ h
    simp only [betweenCorner, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    cases u <;> cases u' <;> simp [betweenSide, cornerEnds] at h ⊢
    · exact ⟨h.2, h.1⟩
    · exact h
  have hs := isLevelSplit_discWeight hx t k
  have hp₁ : (1 : ℝ) ≤ (p k : ℕ) := by exact_mod_cast hk.1
  have hp₂ : ((p k : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hk.2
  intro j
  rcases j with ⟨a, ha⟩ | ⟨⟨i, a, b⟩, ha, hb, hi⟩
  · exfalso
    have h₁ := ha (betweenSide hk true)
    have h₂ := ha (betweenSide hk false)
    simp [betweenSide, positionCuts] at h₁ h₂
    by_cases hG : a ∈ separatedCorners k
    · linarith [hs.nonpos a hG]
    · linarith [hs.le a hG]
  · have hki : i.1.1 = k := fst_eq_of_cutForm_eq_zero hx hk
      (cutPoint_mem_cutBody (.inr ⟨(i, a, b), ha, hb, hi⟩))
      ((cutForm_cutPoint (.inr ⟨(i, a, b), ha, hb, hi⟩) _).1 (by simp [cutSides]))
    obtain ⟨⟨k', s⟩, hs'⟩ := i
    obtain rfl : k' = k := hki
    cases s <;> simp [positionCuts] at ha hb
    · refine ⟨(⟨(b, a), ?_, fun h => ?_⟩, false), rfl⟩
      · by_contra h; linarith [hs.le b h]
      · linarith [hs.nonpos a h]
    · refine ⟨(⟨(a, b), ?_, fun h => ?_⟩, true), rfl⟩
      · by_contra h; linarith [hs.le a h]
      · linarith [hs.nonpos b h]

/-- **The corners of a face are those of a face of the middle polygon, below, above or both.** -/
theorem subset_cutSides_betweenCorner [DecidableEq (PositionSide p)]
    (S : Finset (Fin 4 ⊕ PositionSide p)) (c : CrossingEdge k × Bool) :
    S ⊆ cutSides (positionCuts p) (betweenCorner hx hk hne c) ↔
      (∀ a, .inl a ∈ S → a ≠ c.1.1.1 ∧ a ≠ c.1.1.2) ∧
        ∀ i, .inr i ∈ S → i = betweenSide hk c.2 := by
  simp only [cutSides_betweenCorner, Finset.subset_iff, Finset.mem_insert, Finset.mem_image,
    Finset.mem_erase, Sum.forall, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, and_false,
    exists_false, exists_eq_right, or_false, and_true, Finset.mem_univ]
  exact ⟨fun h => ⟨fun a ha => ⟨(h.1 a ha).2, (h.1 a ha).1⟩, h.2⟩,
    fun h => ⟨fun a ha => ⟨(h.1 a ha).2, (h.1 a ha).1⟩, h.2⟩⟩

end LowDimensionalTopology.Tower
