/-
Coordinates on configurations in a vector space adapted to a tree of clusters.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinates adapted to a tree of clusters

A tree has as nodes sets of points, two of which are nested or disjoint.  The least point of a
node is its leader, and a point is a child of the smallest node in which it is not the leader.
Each node has an axis: one of its children, a component and a sign.  The scale of a node is the
signed component of the difference between this child and the leader, and the coordinates of a
configuration are the positions of the points which are children of no node, the positions of the
children relative to their leaders in units of the scales and, in the slots of the axes, the
scales relative to those of the larger nodes.  So configurations and coordinates live in the same
space.  Positions are polynomial in the coordinates, and the two maps are inverse to one another
where no scale vanishes.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree`: a tree with its axes.
* `QuantisationTheory.BVBFV.ClusterTree.position`: the positions with given coordinates.
* `QuantisationTheory.BVBFV.ClusterTree.coordinates`: the coordinates of given positions.
* `QuantisationTheory.BVBFV.ClusterTree.offset`: the positions in a node relative to its leader and
  scale.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.position_coordinates`,
  `QuantisationTheory.BVBFV.ClusterTree.coordinates_position`: the maps are inverse.
* `QuantisationTheory.BVBFV.ClusterTree.position_eq_add_offset`: positions in a node.
* `QuantisationTheory.BVBFV.ClusterTree.contDiff_position`,
  `QuantisationTheory.BVBFV.ClusterTree.contDiff_offset`: both are smooth.
-/

open scoped ContDiff
open Finset

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A tree of clusters of the points `Fin m` of `ℝⁿ` with an axis at each node. -/
structure ClusterTree (n m : ℕ) where
  /-- The nodes. -/
  nodes : Finset (Finset (Fin m))
  /-- A node has at least two points. -/
  one_lt_card : ∀ S ∈ nodes, 1 < S.card
  /-- Two nodes are nested or disjoint. -/
  laminar : ∀ S ∈ nodes, ∀ T ∈ nodes, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T
  /-- The point of the axis of a node. -/
  axisPoint : {S // S ∈ nodes} → Fin m
  /-- The component of the axis of a node. -/
  axisComp : {S // S ∈ nodes} → Fin n
  /-- The sign of the axis of a node. -/
  axisSign : {S // S ∈ nodes} → ℝ
  /-- A sign is a unit. -/
  axisSign_sq : ∀ S, axisSign S * axisSign S = 1
  /-- The point of the axis lies in the node. -/
  axisPoint_mem : ∀ S : {S // S ∈ nodes}, axisPoint S ∈ S.1
  /-- The point of the axis is not the least of the node. -/
  axisPoint_not_le : ∀ S : {S // S ∈ nodes}, ∃ l ∈ S.1, l < axisPoint S
  /-- The point of the axis is the least of every smaller node containing it. -/
  axisPoint_le : ∀ S : {S // S ∈ nodes}, ∀ T ∈ nodes, T ⊂ S.1 → axisPoint S ∈ T →
    ∀ l ∈ T, axisPoint S ≤ l

namespace ClusterTree

variable {n m : ℕ} (T : ClusterTree n m)

/-- The nodes as a type. -/
abbrev Node : Type := {S // S ∈ T.nodes}

/-- The least point of a node. -/
def lead (S : T.Node) : Fin m :=
  S.1.min' (card_pos.1 (zero_lt_one.trans (T.one_lt_card S.1 S.2)))

theorem lead_mem (S : T.Node) : T.lead S ∈ S.1 :=
  min'_mem _ _

theorem lead_le (S : T.Node) {l : Fin m} (hl : l ∈ S.1) : T.lead S ≤ l :=
  min'_le _ _ hl

theorem lead_ne_axisPoint (S : T.Node) : T.lead S ≠ T.axisPoint S := by
  obtain ⟨l, hl, hlt⟩ := T.axisPoint_not_le S
  exact ((T.lead_le S hl).trans_lt hlt).ne

/-- The point `i` is a child of the node `S`: it is in `S`, is not its leader and leads every
smaller node containing it. -/
def IsChild (S : T.Node) (i : Fin m) : Prop :=
  i ∈ S.1 ∧ i ≠ T.lead S ∧ ∀ U : T.Node, U.1 ⊂ S.1 → i ∈ U.1 → T.lead U = i

theorem isChild_axisPoint (S : T.Node) : T.IsChild S (T.axisPoint S) :=
  ⟨T.axisPoint_mem S, (T.lead_ne_axisPoint S).symm, fun U hU hi =>
    le_antisymm (T.lead_le U hi) (T.axisPoint_le S U.1 U.2 hU hi _ (T.lead_mem U))⟩

variable {T}

/-- A point is a child of one node at most. -/
theorem IsChild.unique {S S' : T.Node} {i : Fin m} (h : T.IsChild S i) (h' : T.IsChild S' i) :
    S = S' := by
  by_contra hne
  have hne' : S.1 ≠ S'.1 := fun e => hne (Subtype.ext e)
  rcases T.laminar S.1 S.2 S'.1 S'.2 with hs | hs | hs
  · exact h.2.1 (h'.2.2 S (hs.ssubset_of_ne hne') h.1).symm
  · exact h'.2.1 (h.2.2 S' (hs.ssubset_of_ne (Ne.symm hne')) h'.1).symm
  · exact disjoint_left.1 hs h.1 h'.1

/-- A point of a node which is not its leader is a child of a node inside it. -/
theorem exists_isChild {S : T.Node} {i : Fin m} (hi : i ∈ S.1) (hne : i ≠ T.lead S) :
    ∃ P : T.Node, T.IsChild P i ∧ P.1 ⊆ S.1 := by
  classical
  obtain ⟨P, hP, hmin⟩ := exists_min_image
    (univ.filter fun U : T.Node => i ∈ U.1 ∧ i ≠ T.lead U ∧ U.1 ⊆ S.1)
    (fun U => U.1.card) ⟨S, by simp [hi, hne]⟩
  obtain ⟨hiP, hPl, hPS⟩ := (mem_filter.1 hP).2
  refine ⟨P, ⟨hiP, hPl, fun U hU hiU => ?_⟩, hPS⟩
  by_contra hUl
  exact (card_lt_card hU).not_ge (hmin U (mem_filter.2
    ⟨mem_univ _, hiU, Ne.symm hUl, hU.subset.trans hPS⟩))

variable (T)

open Classical in
/-- The node of which a point is a child, if there is one. -/
def parent (i : Fin m) : Option T.Node :=
  if h : ∃ S, T.IsChild S i then some h.choose else none

variable {T}

theorem parent_eq_some {i : Fin m} {S : T.Node} : T.parent i = some S ↔ T.IsChild S i := by
  classical
  rw [parent]
  constructor
  · intro h
    split_ifs at h with hx
    exact Option.some.inj h ▸ hx.choose_spec
  · intro h
    rw [dif_pos ⟨S, h⟩]
    exact congrArg some ((Exists.choose_spec (p := fun S => T.IsChild S i) ⟨S, h⟩).unique h)

theorem lead_lt {i : Fin m} {S : T.Node} (h : T.parent i = some S) : T.lead S < i := by
  have hc := parent_eq_some.1 h
  exact lt_of_le_of_ne (T.lead_le S hc.1) hc.2.1.symm

theorem parent_axisPoint (S : T.Node) : T.parent (T.axisPoint S) = some S :=
  parent_eq_some.2 (T.isChild_axisPoint S)

theorem axisPoint_injective : Function.Injective T.axisPoint := fun S S' h =>
  (T.isChild_axisPoint S).unique (h ▸ T.isChild_axisPoint S')

variable (T)

/-- The scale of a node relative to the next larger one, or to the unit. -/
def relScale (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) : ℝ :=
  q (T.axisPoint S) (T.axisComp S)

/-- The scale of a node: the product of the relative scales of the nodes containing it. -/
def scale (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) : ℝ :=
  ∏ U ∈ univ.filter (fun U : T.Node => S.1 ⊆ U.1), T.relScale q U

/-- The scale of a node relative to a larger one. -/
def ratio (q : Fin m → EuclideanSpace ℝ (Fin n)) (P S : T.Node) : ℝ :=
  ∏ U ∈ univ.filter (fun U : T.Node => P.1 ⊆ U.1 ∧ ¬ S.1 ⊆ U.1), T.relScale q U

theorem scale_eq_mul_ratio (q : Fin m → EuclideanSpace ℝ (Fin n)) {P S : T.Node}
    (h : P.1 ⊆ S.1) : T.scale q P = T.scale q S * T.ratio q P S := by
  rw [scale, ← prod_filter_mul_prod_filter_not _ (fun U : T.Node => S.1 ⊆ U.1), scale, ratio,
    filter_filter, filter_filter]
  congr 1
  exact prod_congr (filter_congr fun U _ => ⟨fun hU => hU.2, fun hU => ⟨h.trans hU, hU⟩⟩)
    fun _ _ => rfl

/-- The position of a child of `P` relative to the leader, in units of the scale of `P`: the
coordinates of the child, with the sign in the slot of the axis. -/
def direction (q : Fin m → EuclideanSpace ℝ (Fin n)) (P : T.Node) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  if i = T.axisPoint P then
    q i + (T.axisSign P - q i (T.axisComp P)) • EuclideanSpace.single (T.axisComp P) 1
  else q i

theorem direction_axis (q : Fin m → EuclideanSpace ℝ (Fin n)) (P : T.Node) :
    T.direction q P (T.axisPoint P) (T.axisComp P) = T.axisSign P := by
  simp [direction]

/-- **The positions with given coordinates.** -/
def position (q : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  match h : T.parent i with
  | none => q i
  | some P =>
    have : T.lead P < i := lead_lt h
    position q (T.lead P) + T.scale q P • T.direction q P i
termination_by i.val

open Classical in
/-- The position of a point of a node relative to its leader, in units of the scale of the node;
zero outside the node. -/
def offset (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  match h : T.parent i with
  | none => 0
  | some P =>
    have : T.lead P < i := lead_lt h
    if P.1 ⊆ S.1 then offset q S (T.lead P) + T.ratio q P S • T.direction q P i else 0
termination_by i.val

theorem position_of_none {q : Fin m → EuclideanSpace ℝ (Fin n)} {i : Fin m}
    (h : T.parent i = none) : T.position q i = q i := by
  rw [position]
  split
  · rfl
  · rename_i P hP
    simp [h] at hP

theorem position_of_some {q : Fin m → EuclideanSpace ℝ (Fin n)} {i : Fin m} {P : T.Node}
    (h : T.parent i = some P) :
    T.position q i = T.position q (T.lead P) + T.scale q P • T.direction q P i := by
  rw [position]
  split
  · rename_i hP
    simp [h] at hP
  · rename_i P' hP
    obtain rfl : P' = P := Option.some.inj (hP.symm.trans h)
    rfl

theorem offset_lead (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) :
    T.offset q S (T.lead S) = 0 := by
  rw [offset]
  split
  · rfl
  · rename_i P hP
    refine if_neg fun hsub => ?_
    exact (lead_lt hP).not_ge (T.lead_le S (hsub (T.lead_mem P)))

theorem offset_of_some {q : Fin m → EuclideanSpace ℝ (Fin n)} {i : Fin m} {P S : T.Node}
    (h : T.parent i = some P) (hsub : P.1 ⊆ S.1) :
    T.offset q S i = T.offset q S (T.lead P) + T.ratio q P S • T.direction q P i := by
  rw [offset]
  split
  · rename_i hP
    simp [h] at hP
  · rename_i P' hP
    obtain rfl : P' = P := Option.some.inj (hP.symm.trans h)
    exact if_pos hsub

/-- The positions in a node are the position of its leader plus its scale times the offsets. -/
theorem position_eq_add_offset (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) {i : Fin m}
    (hi : i ∈ S.1) :
    T.position q i = T.position q (T.lead S) + T.scale q S • T.offset q S i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hl : i = T.lead S
    · simp [hl, T.offset_lead]
    · obtain ⟨P, hP, hsub⟩ := exists_isChild hi hl
      have hp := parent_eq_some.2 hP
      rw [T.position_of_some hp, T.offset_of_some hp hsub,
        ih _ (lead_lt hp) (hsub (T.lead_mem P)), T.scale_eq_mul_ratio q hsub, smul_add, smul_smul,
        add_assoc]

/-- The child of the axis differs from the leader by the scale times the direction. -/
theorem position_axisPoint (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) :
    T.position q (T.axisPoint S) - T.position q (T.lead S) =
      T.scale q S • T.direction q S (T.axisPoint S) := by
  rw [T.position_of_some (parent_axisPoint S), add_sub_cancel_left]

/-- The scale of a node read from positions. -/
def axisScale (x : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) : ℝ :=
  T.axisSign S * (x (T.axisPoint S) (T.axisComp S) - x (T.lead S) (T.axisComp S))

theorem axisScale_position (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) :
    T.axisScale (T.position q) S = T.scale q S := by
  have h : (T.position q (T.axisPoint S) - T.position q (T.lead S)) (T.axisComp S) =
      (T.scale q S • T.direction q S (T.axisPoint S)) (T.axisComp S) := by
    rw [T.position_axisPoint]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, T.direction_axis] at h
  rw [axisScale, h, mul_comm, mul_assoc, T.axisSign_sq, mul_one]

open Classical in
/-- The next larger node, if there is one. -/
def next (S : T.Node) : Option T.Node :=
  if h : ∃ U : T.Node, S.1 ⊂ U.1 ∧ ∀ U' : T.Node, S.1 ⊂ U'.1 → U.1 ⊆ U'.1 then some h.choose
  else none

/-- The relative scale of a node read from positions. -/
def axisRelScale (x : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) : ℝ :=
  match T.next S with
  | none => T.axisScale x S
  | some U => T.axisScale x S / T.axisScale x U

open Classical in
/-- **The coordinates of given positions.** -/
def coordinates (x : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  match T.parent i with
  | none => x i
  | some P =>
    let u := (T.axisScale x P)⁻¹ • (x i - x (T.lead P))
    if i = T.axisPoint P then
      u + (T.axisRelScale x P - u (T.axisComp P)) • EuclideanSpace.single (T.axisComp P) 1
    else u

variable {T}

/-- The nodes containing a node form a chain: above it there is a least larger node or none. -/
theorem next_spec (S : T.Node) :
    (T.next S = none ∧ ∀ U : T.Node, ¬ S.1 ⊂ U.1) ∨
      ∃ U, T.next S = some U ∧ S.1 ⊂ U.1 ∧ ∀ U' : T.Node, S.1 ⊂ U'.1 → U.1 ⊆ U'.1 := by
  classical
  by_cases hne : (univ.filter fun U : T.Node => S.1 ⊂ U.1).Nonempty
  · obtain ⟨U, hU, hmin⟩ := exists_min_image _ (fun U => U.1.card) hne
    have hSU := (mem_filter.1 hU).2
    have hex : ∃ U : T.Node, S.1 ⊂ U.1 ∧ ∀ U' : T.Node, S.1 ⊂ U'.1 → U.1 ⊆ U'.1 := by
      refine ⟨U, hSU, fun U' hU' => ?_⟩
      have hle := hmin U' (mem_filter.2 ⟨mem_univ _, hU'⟩)
      rcases T.laminar U.1 U.2 U'.1 U'.2 with h | h | h
      · exact h
      · exact (eq_of_subset_of_card_le h hle).ge
      · exact absurd (hU'.subset (T.lead_mem S))
          (disjoint_left.1 h (hSU.subset (T.lead_mem S)))
    exact Or.inr ⟨hex.choose, dif_pos hex, hex.choose_spec⟩
  · refine Or.inl ⟨dif_neg fun h => hne ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.1⟩⟩,
      fun U hU => hne ⟨U, mem_filter.2 ⟨mem_univ _, hU⟩⟩⟩

/-- The scale of a node is its relative scale times that of the next larger node. -/
theorem scale_step (q : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) :
    T.scale q S = T.relScale q S * (match T.next S with
      | none => 1
      | some U => T.scale q U) := by
  classical
  rcases next_spec S with ⟨hn, h⟩ | ⟨U, hn, hSU, h⟩
  · rw [hn, scale, prod_eq_single_of_mem S (by simp) fun U hU hne => absurd
      ((mem_filter.1 hU).2.ssubset_of_ne fun e => hne (Subtype.ext e.symm)) (h U), mul_one]
  · rw [hn]
    simp only [scale]
    rw [← mul_prod_erase _ _ (mem_filter.2 ⟨mem_univ S, Finset.Subset.refl _⟩)]
    congr 1
    refine prod_congr (ext fun W => ?_) fun _ _ => rfl
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨fun hW => h W (hW.2.ssubset_of_ne fun e => hW.1 (Subtype.ext e.symm)),
      fun hW => ⟨fun e => hSU.not_subset (e ▸ hW), hSU.subset.trans hW⟩⟩

theorem scale_ne_zero {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ S : T.Node, T.relScale q S ≠ 0) (S : T.Node) : T.scale q S ≠ 0 :=
  prod_ne_zero_iff.2 fun U _ => hq U

theorem scale_pos {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ S : T.Node, 0 < T.relScale q S) (S : T.Node) : 0 < T.scale q S :=
  prod_pos fun U _ => hq U

theorem relScale_coordinates (x : Fin m → EuclideanSpace ℝ (Fin n)) (S : T.Node) :
    T.relScale (T.coordinates x) S = T.axisRelScale x S := by
  simp [relScale, coordinates, parent_axisPoint S]

/-- The scale of the coordinates of positions is the scale read from them. -/
theorem scale_coordinates {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ S : T.Node, T.axisScale x S ≠ 0) (S : T.Node) :
    T.scale (T.coordinates x) S = T.axisScale x S := by
  suffices h : ∀ d : ℕ, ∀ S : T.Node, m - S.1.card = d →
      T.scale (T.coordinates x) S = T.axisScale x S from h _ S rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S hd
    rw [scale_step, relScale_coordinates]
    rcases next_spec S with ⟨hn, -⟩ | ⟨U, hn, hSU, -⟩
    · simp [axisRelScale, hn]
    · have h1 := card_lt_card hSU
      have h2 : U.1.card ≤ m := by simpa using card_le_univ U.1
      simp only [axisRelScale, hn, ih (m - U.1.card) (by omega) U rfl]
      exact div_mul_cancel₀ _ (hx U)

/-- The positions with the coordinates of given positions are these, where no scale vanishes. -/
theorem position_coordinates {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ S : T.Node, T.axisScale x S ≠ 0) : T.position (T.coordinates x) = x := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hp : T.parent i with _ | P
    · simp [T.position_of_none hp, coordinates, hp]
    · rw [T.position_of_some hp, ih _ (lead_lt hp), scale_coordinates hx]
      have hd : T.direction (T.coordinates x) P i =
          (T.axisScale x P)⁻¹ • (x i - x (T.lead P)) := by
        by_cases hj : i = T.axisPoint P
        · subst hj
          have hs : T.axisSign P * T.axisScale x P =
              x (T.axisPoint P) (T.axisComp P) - x (T.lead P) (T.axisComp P) := by
            rw [axisScale, ← mul_assoc, T.axisSign_sq, one_mul]
          have hu : ((T.axisScale x P)⁻¹ • (x (T.axisPoint P) - x (T.lead P))) (T.axisComp P) =
              T.axisSign P := by
            rw [PiLp.smul_apply, PiLp.sub_apply, ← hs, smul_eq_mul]
            field_simp [hx P]
          simp only [direction, if_pos, coordinates, parent_axisPoint P, hu, PiLp.add_apply,
            PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_one]
          module
        · simp [direction, hj, coordinates, hp]
      rw [hd, smul_smul, mul_inv_cancel₀ (hx P), one_smul, add_sub_cancel]

/-- The coordinates of the positions with given coordinates are these, where no relative scale
vanishes. -/
theorem coordinates_position {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ S : T.Node, T.relScale q S ≠ 0) : T.coordinates (T.position q) = q := by
  funext i
  rcases hp : T.parent i with _ | P
  · simp [coordinates, hp, T.position_of_none hp]
  · have hu : (T.axisScale (T.position q) P)⁻¹ • (T.position q i - T.position q (T.lead P)) =
        T.direction q P i := by
      rw [axisScale_position, T.position_of_some hp, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ (scale_ne_zero hq P), one_smul]
    have hr : T.axisRelScale (T.position q) P = T.relScale q P := by
      have hs := scale_step q P
      rcases next_spec P with ⟨hn, -⟩ | ⟨U, hn, -, -⟩
      · simp only [axisRelScale, hn, axisScale_position] at hs ⊢
        simpa using hs
      · simp only [axisRelScale, hn, axisScale_position] at hs ⊢
        rw [hs, mul_div_cancel_right₀ _ (scale_ne_zero hq U)]
    simp only [coordinates, hp, hu, hr]
    by_cases hj : i = T.axisPoint P
    · subst hj
      rw [if_pos rfl, T.direction_axis, direction, if_pos rfl, relScale]
      module
    · simp [hj, direction]

variable (T)

@[fun_prop]
theorem contDiff_relScale (S : T.Node) : ContDiff ℝ ∞ fun q => T.relScale q S := by
  exact ((EuclideanSpace.proj (T.axisComp S)).contDiff).comp (contDiff_apply ℝ _ (T.axisPoint S))

@[fun_prop]
theorem contDiff_scale (S : T.Node) : ContDiff ℝ ∞ fun q => T.scale q S :=
  contDiff_prod fun U _ => T.contDiff_relScale U

@[fun_prop]
theorem contDiff_ratio (P S : T.Node) : ContDiff ℝ ∞ fun q => T.ratio q P S :=
  contDiff_prod fun U _ => T.contDiff_relScale U

@[fun_prop]
theorem contDiff_direction (P : T.Node) (i : Fin m) :
    ContDiff ℝ ∞ fun q => T.direction q P i := by
  have h : ContDiff ℝ ∞ fun q : Fin m → EuclideanSpace ℝ (Fin n) => q i := contDiff_apply ℝ _ i
  unfold direction
  split_ifs
  · exact h.add ((contDiff_const.sub ((EuclideanSpace.proj (T.axisComp P)).contDiff.comp h)).smul
      contDiff_const)
  · exact h

/-- Positions are smooth in the coordinates. -/
theorem contDiff_position : ContDiff ℝ ∞ T.position := by
  refine contDiff_pi.2 fun i => ?_
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hp : T.parent i with _ | P
    · simp only [T.position_of_none hp]
      fun_prop
    · simp only [T.position_of_some hp]
      exact (ih _ (lead_lt hp)).add ((T.contDiff_scale P).smul (T.contDiff_direction P i))

/-- Offsets are smooth in the coordinates. -/
theorem contDiff_offset (S : T.Node) (i : Fin m) : ContDiff ℝ ∞ fun q => T.offset q S i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hp : T.parent i with _ | P
    · have h : (fun q => T.offset q S i) = fun _ => 0 := by
        funext q
        rw [offset]
        split
        · rfl
        · rename_i P hP
          simp [hp] at hP
      rw [h]
      exact contDiff_const
    · by_cases hsub : P.1 ⊆ S.1
      · simp only [T.offset_of_some hp hsub]
        exact (ih _ (lead_lt hp)).add ((T.contDiff_ratio P S).smul (T.contDiff_direction P i))
      · have h : (fun q => T.offset q S i) = fun _ => 0 := by
          funext q
          rw [offset]
          split
          · rfl
          · rename_i P' hP
            obtain rfl : P' = P := Option.some.inj (hP.symm.trans hp)
            exact if_neg hsub
        rw [h]
        exact contDiff_const

end ClusterTree

end QuantisationTheory.BVBFV

end
