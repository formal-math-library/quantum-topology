/-
The double of a space along a subset, with a collar.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The double of a space along a subset, with a collar

For a subset `Y` of a topological space `X`, the subspace
`X × {-1, 1} ∪ Y × [-1, 1]` of `X × ℝ` consists of two copies of `X` joined by a cylinder on `Y`.
When `X` is a manifold with boundary `Y` this is the boundary of `X × [-1, 1]`, a model of the
double of `X` in which the boundary has an explicit collar on both sides; no collar of `Y` in `X`
is needed to write it down.

## Main definitions and statements

* `TopManifold.collarDouble Y`: the double of `X` along `Y` with a collar, a subset of `X × ℝ`.
* `TopManifold.isClosed_collarDouble`, `TopManifold.compactSpace_collarDouble`: it is closed when
  `Y` is, and compact when moreover `X` is.
* `TopManifold.CollarDouble.reflect`: the reflection `(x, s) ↦ (x, -s)`.
* `TopManifold.CollarDouble.top`: the inclusion `x ↦ (x, 1)` of `X`.
* `TopManifold.CollarDouble.above`, `TopManifold.CollarDouble.below`: the open parts `c < s` and
  `s < c`.
* `TopManifold.CollarDouble.slab`: the part `a < s < b` of the cylinder.
* `TopManifold.CollarDouble.equator`: the inclusion `y ↦ (y, 0)` of `Y`.
* `TopManifold.CollarDouble.slide_mem`: sliding a point with `-1 < s` towards the top stays in
  the double.
-/

open Set

namespace TopManifold

variable {X : Type*}

/-- The **double of `X` along `Y` with a collar**: the subspace `X × {-1, 1} ∪ Y × [-1, 1]` of
`X × ℝ`, two copies of `X` joined by a cylinder on `Y`. -/
def collarDouble (Y : Set X) : Set (X × ℝ) :=
  {z | |z.2| = 1 ∨ z.1 ∈ Y ∧ |z.2| ≤ 1}

section Sets

variable {Y : Set X}

/-- The second coordinate of a point of the double lies in `[-1, 1]`. -/
theorem abs_snd_le_one {z : X × ℝ} (hz : z ∈ collarDouble Y) : |z.2| ≤ 1 :=
  hz.elim (fun h => h.le) fun h => h.2

/-- A point of the double whose second coordinate is not `±1` lies on the cylinder over `Y`. -/
theorem fst_mem_of_abs_snd_ne_one {z : X × ℝ} (hz : z ∈ collarDouble Y) (h : |z.2| ≠ 1) :
    z.1 ∈ Y :=
  hz.elim (fun h' => absurd h' h) fun h' => h'.1

/-- A point of the double whose second coordinate lies strictly between `-1` and `1` lies on the
cylinder over `Y`. -/
theorem fst_mem_of_abs_snd_lt_one {z : X × ℝ} (hz : z ∈ collarDouble Y) (h : |z.2| < 1) :
    z.1 ∈ Y :=
  fst_mem_of_abs_snd_ne_one hz h.ne

/-- The double is invariant under `(x, s) ↦ (x, -s)`. -/
theorem neg_mem_collarDouble {z : X × ℝ} (hz : z ∈ collarDouble Y) :
    (z.1, -z.2) ∈ collarDouble Y := by
  show |-z.2| = 1 ∨ z.1 ∈ Y ∧ |-z.2| ≤ 1
  rw [abs_neg]
  exact hz

namespace CollarDouble

variable (Y)

/-- The inclusion of `X` as the top of the double. -/
def top (x : X) : ↥(collarDouble Y) :=
  ⟨(x, 1), Or.inl abs_one⟩

@[simp]
theorem top_fst (x : X) : (top Y x).1.1 = x :=
  rfl

@[simp]
theorem top_snd (x : X) : (top Y x).1.2 = 1 :=
  rfl

/-- The part of the double above the level `c`: the points `(x, s)` with `c < s`. -/
def above (c : ℝ) : Set ↥(collarDouble Y) :=
  {z | c < z.1.2}

/-- The part of the double below the level `c`: the points `(x, s)` with `s < c`. -/
def below (c : ℝ) : Set ↥(collarDouble Y) :=
  {z | z.1.2 < c}

/-- The top copy of `X` lies above every level `c < 1`. -/
theorem top_mem_above {c : ℝ} (hc : c < 1) (x : X) : top Y x ∈ above Y c :=
  hc

/-- The part of the cylinder over `Y` between the levels `a` and `b`. -/
def slab (a b : ℝ) : Set ↥(collarDouble Y) :=
  {z | a < z.1.2 ∧ z.1.2 < b}

/-- The inclusion of `Y` as the equator of the double, at the level `0` of the cylinder. -/
def equator (y : ↥Y) : ↥(collarDouble Y) :=
  ⟨((y : X), 0), Or.inr ⟨y.2, by rw [abs_zero]; exact zero_le_one⟩⟩

@[simp]
theorem equator_fst (y : ↥Y) : (equator Y y).1.1 = y :=
  rfl

@[simp]
theorem equator_snd (y : ↥Y) : (equator Y y).1.2 = 0 :=
  rfl

/-- The equator lies between any two levels of opposite signs. -/
theorem equator_mem_slab {a b : ℝ} (ha : a < 0) (hb : 0 < b) (y : ↥Y) : equator Y y ∈ slab Y a b :=
  ⟨ha, hb⟩

variable {Y}

/-- The points of the double between two levels in `[-1, 1]` lie over `Y`. -/
theorem fst_mem_of_mem_slab {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) {z : ↥(collarDouble Y)}
    (hz : z ∈ slab Y a b) : z.1.1 ∈ Y :=
  fst_mem_of_abs_snd_lt_one z.2 (abs_lt.2 ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩)

/-- Sliding a point of the double with `-1 < s` towards the top stays in the double, and does not
lower the point. -/
theorem slide_mem {z : X × ℝ} (hz : z ∈ collarDouble Y) (hs : -1 < z.2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (z.1, 1 - t * (1 - z.2)) ∈ collarDouble Y ∧ z.2 ≤ 1 - t * (1 - z.2) := by
  have h1 : z.2 ≤ 1 := (abs_le.1 (abs_snd_le_one hz)).2
  have hv : z.2 ≤ 1 - t * (1 - z.2) := by nlinarith
  have hv' : 1 - t * (1 - z.2) ≤ 1 := by nlinarith
  refine ⟨?_, hv⟩
  rcases hz with h | ⟨hx, -⟩
  · have h2 : z.2 = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h with h | h
      · exact h
      · linarith
    refine Or.inl ?_
    show |1 - t * (1 - z.2)| = 1
    rw [h2, sub_self, mul_zero, sub_zero, abs_one]
  · exact Or.inr ⟨hx, abs_le.2 ⟨by linarith, hv'⟩⟩

end CollarDouble

end Sets

variable [TopologicalSpace X] {Y : Set X}

/-- The double along a closed subset is closed in `X × ℝ`. -/
theorem isClosed_collarDouble (hY : IsClosed Y) : IsClosed (collarDouble Y) :=
  (isClosed_eq (continuous_abs.comp continuous_snd) continuous_const).union
    ((hY.preimage continuous_fst).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))

/-- The double of a compact space along a closed subset is compact. -/
theorem isCompact_collarDouble [CompactSpace X] (hY : IsClosed Y) :
    IsCompact (collarDouble Y) :=
  (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_collarDouble hY) fun _ hz => ⟨mem_univ _, abs_le.1 (abs_snd_le_one hz)⟩

/-- The double of a compact space along a closed subset is a compact space. -/
theorem compactSpace_collarDouble [CompactSpace X] (hY : IsClosed Y) :
    CompactSpace ↥(collarDouble Y) :=
  isCompact_iff_compactSpace.1 (isCompact_collarDouble hY)

namespace CollarDouble

variable (Y)

/-- The first projection of the double onto `X` is continuous. -/
theorem continuous_fst_val : Continuous fun z : ↥(collarDouble Y) => z.1.1 :=
  continuous_fst.comp continuous_subtype_val

/-- The second projection of the double is continuous. -/
theorem continuous_snd_val : Continuous fun z : ↥(collarDouble Y) => z.1.2 :=
  continuous_snd.comp continuous_subtype_val

/-- The reflection `(x, s) ↦ (x, -s)` of the double. -/
def reflect : ↥(collarDouble Y) ≃ₜ ↥(collarDouble Y) where
  toFun z := ⟨(z.1.1, -z.1.2), neg_mem_collarDouble z.2⟩
  invFun z := ⟨(z.1.1, -z.1.2), neg_mem_collarDouble z.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := Continuous.subtype_mk
    ((continuous_fst_val Y).prodMk (continuous_snd_val Y).neg) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_fst_val Y).prodMk (continuous_snd_val Y).neg) _

@[simp]
theorem reflect_fst (z : ↥(collarDouble Y)) : (reflect Y z).1.1 = z.1.1 :=
  rfl

@[simp]
theorem reflect_snd (z : ↥(collarDouble Y)) : (reflect Y z).1.2 = -z.1.2 :=
  rfl

/-- The reflection is an involution. -/
@[simp]
theorem reflect_reflect (z : ↥(collarDouble Y)) : reflect Y (reflect Y z) = z :=
  Subtype.ext (Prod.ext rfl (neg_neg _))

theorem continuous_top : Continuous (top Y) :=
  Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

theorem isOpen_above (c : ℝ) : IsOpen (above Y c) :=
  isOpen_lt continuous_const (continuous_snd_val Y)

theorem continuous_equator : Continuous (equator Y) :=
  Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _

theorem isOpen_slab (a b : ℝ) : IsOpen (slab Y a b) :=
  (isOpen_lt continuous_const (continuous_snd_val Y)).inter
    (isOpen_lt (continuous_snd_val Y) continuous_const)

end CollarDouble

end TopManifold
