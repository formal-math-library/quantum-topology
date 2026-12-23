/-
The squares of the integer grid pulled back by a map to the plane, and retracts.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A space over the integer grid of the plane

A map `τ` of a space to the plane cuts it into the components of the preimages of the unit
squares of the integer grid, the cells.  The lower end of a cell lies over the left and the lower
side of its square, the upper end over the right and the upper side.

## Main definitions

* `Set.IsRetractOf`: a set is the image of a retraction of a larger one.
* `Topology.Grid.square`, `Topology.Grid.lowerSides`, `Topology.Grid.upperSides`
* `Topology.Grid.cell`: the component of a point in the preimage of a square.
* `Topology.Grid.upperRegion`, `Topology.Grid.lowerRegion`, `Topology.Grid.staircase`: the
  squares of value at least `c`, those of lower value, and where they meet.

## Main results

* `Topology.Grid.locallyFinite_preimage_square`
* `Topology.Grid.mem_lowerSides_of_value_le`
-/

open Set Filter Topology

/-- The set `A` is a retract of the set `B`: some function, continuous on `B`, carries `B` into
`A` and fixes `A`. -/
def Set.IsRetractOf {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  A ⊆ B ∧ ∃ r : X → X, ContinuousOn r B ∧ MapsTo r B A ∧ EqOn r id A

namespace Topology.Grid

/-- The closed unit square with lower left corner `i`. -/
def square (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc (i.1 : ℝ) (i.1 + 1) ×ˢ Icc (i.2 : ℝ) (i.2 + 1)

/-- The left and the lower side of a unit square. -/
def lowerSides (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  square i ∩ {z | z.1 = i.1 ∨ z.2 = i.2}

/-- The right and the upper side of a unit square. -/
def upperSides (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  square i ∩ {z | z.1 = i.1 + 1 ∨ z.2 = i.2 + 1}

/-- The value of a square under the weights `p` and `q`. -/
def value (p q : ℕ) (i : ℤ × ℤ) : ℤ :=
  p * i.1 + q * i.2

/-- The squares are closed. -/
theorem isClosed_square (i : ℤ × ℤ) : IsClosed (square i) :=
  isClosed_Icc.prod isClosed_Icc

/-- A point lies in the square of its integral parts. -/
theorem mem_square_floor (z : ℝ × ℝ) : z ∈ square (⌊z.1⌋, ⌊z.2⌋) :=
  ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩

/-- Two squares with a common point have lower left corners at distance at most one. -/
theorem abs_sub_le_one {i j : ℤ × ℤ} {z : ℝ × ℝ} (hi : z ∈ square i) (hj : z ∈ square j) :
    (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∧ i.2 ≤ j.2 + 1 ∧ j.2 ≤ i.2 + 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hi
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hj
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact Int.cast_le.1 (by push_cast; linarith : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ))

/-- A point that a square shares with another one of no larger value lies on its lower sides. -/
theorem mem_lowerSides_of_value_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {i j : ℤ × ℤ}
    (hne : i ≠ j) (hv : value p q j ≤ value p q i) {z : ℝ × ℝ} (hi : z ∈ square i)
    (hj : z ∈ square j) : z ∈ lowerSides i := by
  refine ⟨hi, ?_⟩
  obtain ⟨⟨a, b⟩, c, d⟩ := hi
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hj
  rcases lt_or_ge j.1 i.1 with h | h
  · exact .inl (le_antisymm (b'.trans (by exact_mod_cast h)) a)
  rcases lt_or_ge j.2 i.2 with h' | h'
  · exact .inr (le_antisymm (d'.trans (by exact_mod_cast h')) c)
  exact absurd (Prod.ext (by unfold value at hv; nlinarith) (by unfold value at hv; nlinarith)) hne

/-- A point that a square shares with another one of no smaller value lies on its upper sides. -/
theorem mem_upperSides_of_le_value {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {i j : ℤ × ℤ}
    (hne : i ≠ j) (hv : value p q i ≤ value p q j) {z : ℝ × ℝ} (hi : z ∈ square i)
    (hj : z ∈ square j) : z ∈ upperSides i := by
  refine ⟨hi, ?_⟩
  obtain ⟨⟨a, b⟩, c, d⟩ := hi
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hj
  rcases lt_or_ge i.1 j.1 with h | h
  · exact .inl (le_antisymm b (le_trans (by exact_mod_cast h) a'))
  rcases lt_or_ge i.2 j.2 with h' | h'
  · exact .inr (le_antisymm d (le_trans (by exact_mod_cast h') c'))
  exact absurd (Prod.ext (by unfold value at hv; nlinarith) (by unfold value at hv; nlinarith)) hne

/-- The squares are locally finite. -/
theorem locallyFinite_square : LocallyFinite square := by
  intro z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, Set.Finite.subset
    ((Set.finite_Icc (⌊z.1⌋ - 2) (⌊z.1⌋ + 2)).prod (Set.finite_Icc (⌊z.2⌋ - 2) (⌊z.2⌋ + 2))) ?_⟩
  rintro i ⟨y, ⟨⟨a, b⟩, c, d⟩, hy⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hy
  obtain ⟨⟨e, f⟩, g, k⟩ := hy
  have h1 := Int.floor_le z.1
  have h2 := Int.lt_floor_add_one z.1
  have h3 := Int.floor_le z.2
  have h4 := Int.lt_floor_add_one z.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact Int.cast_le.1 (by push_cast; linarith : ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ))

variable {X : Type*} [TopologicalSpace X] (τ : C(X, ℝ × ℝ))

/-- The preimages of the squares are locally finite. -/
theorem locallyFinite_preimage_square : LocallyFinite fun i => τ ⁻¹' square i :=
  locallyFinite_square.preimage_continuous τ.continuous

/-- The cell of a point in the preimage of a square: its component there. -/
def cell (i : ℤ × ℤ) (x : X) : Set X :=
  connectedComponentIn (τ ⁻¹' square i) x

/-- A cell lies over its square. -/
theorem cell_subset (i : ℤ × ℤ) (x : X) : cell τ i x ⊆ τ ⁻¹' square i :=
  connectedComponentIn_subset _ _

/-- A point over a square lies in its cell. -/
theorem mem_cell {i : ℤ × ℤ} {x : X} (hx : τ x ∈ square i) : x ∈ cell τ i x :=
  mem_connectedComponentIn hx

/-- A cell is the cell of each of its points. -/
theorem cell_eq {i : ℤ × ℤ} {x y : X} (hy : y ∈ cell τ i x) : cell τ i y = cell τ i x :=
  (connectedComponentIn_eq hy).symm

/-- The cells are closed. -/
theorem isClosed_cell (i : ℤ × ℤ) (x : X) : IsClosed (cell τ i x) := by
  unfold cell
  by_cases hx : x ∈ τ ⁻¹' square i
  · rw [connectedComponentIn_eq_image hx]
    exact ((isClosed_square i).preimage τ.continuous).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- Where the preimage of a square is locally connected, a cell is a neighbourhood of each of its
points in it. -/
theorem cell_mem_nhdsWithin {i : ℤ × ℤ} [LocallyConnectedSpace (τ ⁻¹' square i)] {x : X}
    (hx : τ x ∈ square i) : cell τ i x ∈ 𝓝[τ ⁻¹' square i] x := by
  have hx' : x ∈ τ ⁻¹' square i := hx
  rw [cell, connectedComponentIn_eq_image hx', nhdsWithin_eq_map_subtype_coe hx', Filter.mem_map]
  refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) ?_
  exact fun y hy => mem_image_of_mem _ hy

/-- A function that is continuous on every cell of a square is continuous on its preimage. -/
theorem continuousOn_preimage_square {Y : Type*} [TopologicalSpace Y] {i : ℤ × ℤ}
    [LocallyConnectedSpace (τ ⁻¹' square i)] {g : X → Y}
    (h : ∀ x, τ x ∈ square i → ContinuousOn g (cell τ i x)) :
    ContinuousOn g (τ ⁻¹' square i) := fun x hx =>
  (h x hx x (mem_cell τ hx)).mono_of_mem_nhdsWithin (cell_mem_nhdsWithin τ hx)

variable (p q : ℕ) (c : ℤ)

/-- The points over squares of value at least `c`. -/
def upperRegion : Set X :=
  ⋃ i ∈ {i | c ≤ value p q i}, τ ⁻¹' square i

/-- The points over squares of value less than `c`. -/
def lowerRegion : Set X :=
  ⋃ i ∈ {i | value p q i < c}, τ ⁻¹' square i

/-- The staircase: where the squares of value at least `c` meet those of lower value. -/
def staircase : Set X :=
  upperRegion τ p q c ∩ lowerRegion τ p q c

/-- The upper region is closed. -/
theorem isClosed_upperRegion : IsClosed (upperRegion τ p q c) := by
  rw [upperRegion, biUnion_eq_iUnion]
  exact ((locallyFinite_preimage_square τ).comp_injective Subtype.val_injective).isClosed_iUnion
    fun i => (isClosed_square _).preimage τ.continuous

/-- The lower region is closed. -/
theorem isClosed_lowerRegion : IsClosed (lowerRegion τ p q c) := by
  rw [lowerRegion, biUnion_eq_iUnion]
  exact ((locallyFinite_preimage_square τ).comp_injective Subtype.val_injective).isClosed_iUnion
    fun i => (isClosed_square _).preimage τ.continuous

/-- The upper region shrinks as the level grows. -/
theorem upperRegion_anti {c c' : ℤ} (h : c ≤ c') :
    upperRegion τ p q c' ⊆ upperRegion τ p q c :=
  biUnion_subset_biUnion_left fun _ hi => h.trans hi

/-- The lower region grows with the level. -/
theorem lowerRegion_mono {c c' : ℤ} (h : c ≤ c') :
    lowerRegion τ p q c ⊆ lowerRegion τ p q c' :=
  biUnion_subset_biUnion_left fun _ hi => lt_of_lt_of_le hi h

/-- The two regions cover the space. -/
theorem upperRegion_union_lowerRegion : upperRegion τ p q c ∪ lowerRegion τ p q c = univ :=
  eq_univ_of_forall fun x => (le_or_gt c (value p q (⌊(τ x).1⌋, ⌊(τ x).2⌋))).imp
    (fun h => mem_biUnion h (mem_square_floor _)) fun h => mem_biUnion h (mem_square_floor _)

/-- The staircase is closed. -/
theorem isClosed_staircase : IsClosed (staircase τ p q c) :=
  (isClosed_upperRegion τ p q c).inter (isClosed_lowerRegion τ p q c)

end Topology.Grid
