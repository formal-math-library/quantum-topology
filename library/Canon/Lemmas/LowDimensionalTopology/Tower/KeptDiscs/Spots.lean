/-
The places on the edges of the kept discs among all discs, and among themselves.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.KeptDiscs.Move
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches

/-!
# Kept discs on the edges

Let some components of the placed discs of numbers `x` be kept and let numbers `y` have one gap
more on each edge than there are kept crossings on it.  A disc lies whole in the kept part or
whole outside, so `y` counts the kept discs of each type, since edge gaps determine the numbers of
triangles and squares.  A kept disc is then renumbered by counting the kept ones before it, and
its crossing of an edge by counting the kept crossings before that, from either end alike.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsKeptPart`: the data.
* `LowDimensionalTopology.Tower.IsKeptPart.count_eq`: the numbers are those of the kept discs.
* `LowDimensionalTopology.Tower.IsKeptPart.discSpot_eq_iff`: renumbering keeps common crossings.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ}

/-- The disc lies in the part `S`. -/
def IsKeptDisc (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (S : Set (Fin N → ℝ)) (t : τ)
    (k : Fin 7) (j : ℕ) : Prop :=
  ∀ z ∈ flatPiece x t k j, placeMap V t z ∈ S

/-- The point number `i` of the edge from `a` to `b` lies in the part `S`. -/
def IsKeptSpot (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (S : Set (Fin N → ℝ)) (t : τ)
    (a b : Fin 4) (i : ℕ) : Prop :=
  placeMap V t (edgePoint a b (((i : ℝ) + 1) / edgeGaps x t a b)) ∈ S

/-- The number of points on an edge before the crossings of a type, from the end on its side. -/
def spotOffset (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (a : Fin 4) : ℕ :=
  if k.val < 4 then 0 else triangles x t a

/-- The numbers `y` have one gap more on each edge than there are kept crossings of `x` on it. -/
structure IsKeptPart (V : τ → Fin 4 → Fin N) (x y : τ × Fin 10 → ℕ) (S : Set (Fin N → ℝ)) :
    Prop where
  /-- The numbers agree on common edges. -/
  labelled : IsLabelledNumbers V x
  /-- The new numbers are of triangles and squares. -/
  numbers : IsDiscNumbers y
  /-- The kept part consists of placed discs. -/
  subset : S ⊆ ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand x t {0}
  /-- The kept part is closed. -/
  isClosed : IsClosed S
  /-- The rest of the discs is closed. -/
  isClosed_rest :
    IsClosed ((⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand x t {0}) \ S)
  /-- The new gaps of an edge. -/
  gaps : ∀ t a b, a ≠ b →
    edgeGaps y t a b = Nat.count (IsKeptSpot V x S t a b) (edgeGaps x t a b - 1) + 1

/-- Counting agrees for predicates that agree. -/
theorem count_eq_of_forall {p q : ℕ → Prop} {n : ℕ} (h : ∀ l < n, p l ↔ q l) :
    Nat.count p n = Nat.count q n := by
  simp only [Nat.count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun l hl => h l (Finset.mem_range.1 hl))

/-- Counting from the other end. -/
theorem count_eq_of_reflect {p q : ℕ → Prop} {n : ℕ} (h : ∀ l < n, p l ↔ q (n - 1 - l)) :
    Nat.count p n = Nat.count q n := by
  simpa using count_reverse h n le_rfl

/-- **Edge gaps determine the numbers.** -/
theorem eq_of_edge_sums {T T' : Fin 4 → ℕ} {Q Q' : Fin 3 → ℕ}
    (hQ : ∀ l l', l ≠ l' → Q l = 0 ∨ Q l' = 0) (hQ' : ∀ l l', l ≠ l' → Q' l = 0 ∨ Q' l' = 0)
    (h : ∀ a b, a ≠ b →
      T a + T b + ∑ l, (if IsNearSide l a ↔ IsNearSide l b then 0 else Q l) =
        T' a + T' b + ∑ l, (if IsNearSide l a ↔ IsNearSide l b then 0 else Q' l)) :
    T = T' ∧ Q = Q' := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  simp +decide [Fin.sum_univ_three, IsNearSide] at h01 h02 h03 h12 h13 h23
  have := hQ 0 1 (by decide)
  have := hQ 0 2 (by decide)
  have := hQ 1 2 (by decide)
  have := hQ' 0 1 (by decide)
  have := hQ' 0 2 (by decide)
  have := hQ' 1 2 (by decide)
  constructor <;> funext l <;> fin_cases l <;> dsimp <;> omega

/-- Inner points of two edges agree when the edges and the ratios do, in either order. -/
theorem placeMap_edgePoint_eq_iff {V : τ → Fin 4 → Fin N} (hV : ∀ t, Injective (V t)) {t u : τ}
    {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') {r r' : ℝ} (hr : r ∈ Ioo 0 1)
    (hr' : r' ∈ Ioo 0 1) :
    placeMap V t (edgePoint a b r) = placeMap V u (edgePoint a' b' r') ↔
      (V t a = V u a' ∧ V t b = V u b' ∧ r = r') ∨
        (V t a = V u b' ∧ V t b = V u a' ∧ r = 1 - r') := by
  have hne : V t a ≠ V t b := fun h => hab (hV t h)
  have hne' : V u a' ≠ V u b' := fun h => hab' (hV u h)
  simp only [placeMap_edgePoint]
  constructor
  · intro h
    have ha := congrFun h (V t a)
    have hb := congrFun h (V t b)
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
      add_zero, zero_add, Pi.single_apply] at ha hb
    have := hr.1; have := hr.2
    by_cases h₁ : V t a = V u a' <;> by_cases h₂ : V t a = V u b' <;>
      by_cases h₃ : V t b = V u a' <;> by_cases h₄ : V t b = V u b' <;>
      simp only [h₁, h₂, h₃, h₄, hne', hne'.symm, if_true, if_false] at ha hb ⊢ <;>
      first
        | exact absurd (h₁.symm.trans h₂) hne'
        | exact absurd (h₁.trans h₃.symm) hne
        | exact absurd (h₂.trans h₄.symm) hne
        | exact absurd (h₃.symm.trans h₄) hne'
        | (left; exact ⟨trivial, trivial, by linarith⟩)
        | (right; exact ⟨trivial, trivial, by linarith⟩)
        | (exfalso; linarith)
  · rintro (⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩)
    · rw [h₁, h₂]
    · rw [h₁, h₂, sub_sub_cancel, add_comm]

variable {V : τ → Fin 4 → Fin N} {x y : τ × Fin 10 → ℕ} {S : Set (Fin N → ℝ)} {t u : τ}
  {k k' : Fin 7} {j j' : ℕ}

/-- The weight of an end on the side of a type. -/
theorem discWeight_eq_neg_spotOffset (x : τ × Fin 10 → ℕ) (t : τ) {a : Fin 4}
    (ha : a ∈ separatedCorners k) : discWeight x t k a = -(spotOffset x t k a : ℝ) := by
  obtain ⟨k, hk7⟩ := k
  by_cases h4 : k < 4
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 4, c.val = k := ⟨⟨k, h4⟩, rfl⟩
    rw [(by decide : ∀ (c : Fin 4) (h : c.val < 7), separatedCorners ⟨c.val, h⟩ = {c}) c hk7,
      Finset.mem_singleton] at ha
    subst ha
    simp [discWeight, spotOffset, h4, edgeGaps_self]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    simp [discWeight, spotOffset, h4, (mem_separatedCorners_square l a).1 ha]

/-- The crossing of a disc is the point of its number after those before its type. -/
theorem discSpot_eq_edgePoint (x : τ × Fin 10 → ℕ) (t : τ) (j : ℕ) (e : CrossingEdge k) :
    discSpot x t k j e = edgePoint e.1.1 e.1.2
      ((((j + spotOffset x t k e.1.1 : ℕ) : ℝ) + 1) / edgeGaps x t e.1.1 e.1.2) := by
  rw [discSpot, discWeight_eq_neg_spotOffset x t e.2.1]
  push_cast
  ring_nf

/-- The crossings of a type come before the last gap. -/
theorem spotOffset_lt (hx : IsDiscNumbers x) (hj : j < x (t, k.castLE (by norm_num)))
    (e : CrossingEdge k) : j + spotOffset x t k e.1.1 + 1 < edgeGaps x t e.1.1 e.1.2 := by
  have hd := discWeight_sub_eq_edgeGaps hx (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) e
  have h := (isLevelSplit_discWeight hx t k).le _ e.2.2
  rw [discWeight_eq_neg_spotOffset x t e.2.1] at hd
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  exact_mod_cast (by push_cast; linarith :
    ((j + spotOffset x t k e.1.1 + 1 : ℕ) : ℝ) < edgeGaps x t e.1.1 e.1.2)

/-- The ratio of a point between the ends. -/
theorem spot_ratio_mem {i g : ℕ} (h : i + 1 < g) : ((i : ℝ) + 1) / g ∈ Ioo (0 : ℝ) 1 := by
  have : (i : ℝ) + 1 < g := by exact_mod_cast h
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 this⟩

/-- A disc is connected. -/
theorem isPreconnected_flatPiece (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (j : ℕ) :
    IsPreconnected (flatPiece x t k j) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rw [show Subtype.val '' flatPiece x t k j =
      stdSimplex ℝ (Fin 4) ∩ {w | ∑ c, w c * discWeight x t k c = j + 1} from ?_]
  · refine (convex_stdSimplex ℝ _).inter fun v hv w hw p q _ _ hpq => ?_
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hv hw ⊢
    rw [hv, hw, ← add_mul, hpq, one_mul]
  ext w
  exact ⟨fun ⟨v, hv, e⟩ => e ▸ ⟨v.2, sum_mul_discWeight hv⟩,
    fun ⟨h₁, h₂⟩ => ⟨⟨w, h₁⟩, mem_flatPiece_iff.2 ((discLevel_eq_sum k _).trans h₂), rfl⟩⟩

namespace IsKeptPart

variable (h : IsKeptPart V x y S)
include h

/-- **A disc lies whole in the kept part or whole outside.** -/
theorem mem_iff (hj : j < x (t, k.castLE (by norm_num))) {z : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ flatPiece x t k j) : placeMap V t z ∈ S ↔ IsKeptDisc V x S t k j := by
  refine ⟨fun hzS => ?_, fun hk => hk z hz⟩
  set B := ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand x t {0}
  have hconv := isPreconnected_flatPiece x t k j
  have hsub : (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatPiece x t k j ⊆ B := by
    refine (image_mono fun w hw => ?_).trans
      (subset_iUnion (fun t => (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
        flatBand x t {0}) t)
    rw [flatBand_singleton]
    exact mem_iUnion₂.2 ⟨k, j, mem_iUnion.2 ⟨hj, hw⟩⟩
  intro w hw
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 (hconv.image _
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn)
    S (B \ S) h.isClosed h.isClosed_rest (hsub.trans ?_) ?_).resolve_right fun h' =>
      (h' ⟨z, hz, rfl⟩).2 hzS) ⟨w, hw, rfl⟩
  · rw [union_sdiff_self]
    exact subset_union_right
  · rw [inter_sdiff_self, inter_empty]

/-- The crossing of a disc is kept when the disc is. -/
theorem isKeptSpot_iff (hj : j < x (t, k.castLE (by norm_num))) (e : CrossingEdge k) :
    IsKeptSpot V x S t e.1.1 e.1.2 (j + spotOffset x t k e.1.1) ↔ IsKeptDisc V x S t k j := by
  obtain ⟨hm, -, -, -, hl⟩ := discSpot_spec h.labelled.numbers hj e
  rw [← h.mem_iff hj (z := ⟨_, hm⟩) (mem_flatPiece_iff.2 ((discLevel_eq_sum k _).trans hl))]
  rw [IsKeptSpot, ← discSpot_eq_edgePoint]
  rfl

omit h in
/-- A kept point, from the other end. -/
theorem isKeptSpot_flip (t : τ) (a b : Fin 4) {i : ℕ} (hi : i + 1 < edgeGaps x t a b) :
    IsKeptSpot V x S t b a (edgeGaps x t a b - 2 - i) ↔ IsKeptSpot V x S t a b i := by
  have hg : (0 : ℝ) < edgeGaps x t a b := Nat.cast_pos.2 (by omega)
  rw [IsKeptSpot, IsKeptSpot, edgeGaps_comm t b a,
    Nat.cast_sub (show i ≤ edgeGaps x t a b - 2 by omega),
    Nat.cast_sub (show 2 ≤ edgeGaps x t a b by omega)]
  rw [show (((edgeGaps x t a b : ℝ) - (2 : ℕ)) - i + 1) / edgeGaps x t a b =
      1 - ((i : ℝ) + 1) / edgeGaps x t a b by push_cast; field_simp; ring, edgePoint_comm]

/-- The count of kept points up to a square crossing, when counted with the kept triangles. -/
theorem count_segment (a b : Fin 4) :
    ∀ l : Fin 3, IsNearSide l a → ¬IsNearSide l b →
      Nat.count (fun i => IsKeptSpot V x S t a b (triangles x t a + i)) (squares x t l) =
        Nat.count (IsKeptDisc V x S t ⟨l.val + 4, by omega⟩) (squares x t l) :=
  fun l ha hb => count_eq_of_forall fun i hi => by
    have := h.isKeptSpot_iff (k := ⟨l.val + 4, by omega⟩) (j := i) (t := t) hi
      ⟨(a, b), (mem_separatedCorners_square l a).2 ha,
        fun hb' => hb ((mem_separatedCorners_square l b).1 hb')⟩
    simpa [spotOffset, show ¬(l.val + 4 < 4) by omega, add_comm i] using this

/-- The kept triangles at an end. -/
theorem count_triangles (a b : Fin 4) (hab : a ≠ b) :
    Nat.count (IsKeptSpot V x S t a b) (triangles x t a) =
      Nat.count (IsKeptDisc V x S t (a.castLE (by norm_num))) (triangles x t a) :=
  count_eq_of_forall fun i hi => by
    have hsep := (by decide : ∀ c : Fin 4,
        separatedCorners (c.castLE (Nat.le_add_right 4 3)) = {c}) a
    have := h.isKeptSpot_iff (k := a.castLE (by norm_num)) (j := i) (t := t) hi
      ⟨(a, b), by simp [hsep], by simp [hsep, hab.symm]⟩
    simpa [spotOffset, a.isLt] using this

/-- **The numbers are those of the kept discs.** -/
theorem count_eq (t : τ) : ∀ k : Fin 7,
    Nat.count (IsKeptDisc V x S t k) (x (t, k.castLE (by norm_num))) =
      y (t, k.castLE (by norm_num)) := by
  set T : Fin 4 → ℕ := fun a =>
    Nat.count (IsKeptDisc V x S t (a.castLE (by norm_num))) (triangles x t a)
  set Q : Fin 3 → ℕ := fun l =>
    Nat.count (IsKeptDisc V x S t ⟨l.val + 4, by omega⟩) (squares x t l)
  have hc : ∀ (z : τ × Fin 10 → ℕ), IsDiscNumbers z → ∀ l l' : Fin 3, l ≠ l' →
      squares z t l = 0 ∨ squares z t l' = 0 := fun z hz l l' hne =>
    hz.compatible t ⟨l.val + 4, by omega⟩ ⟨l'.val + 4, by omega⟩
      (show 4 ≤ l.val + 4 by omega) (show 4 ≤ l'.val + 4 by omega)
      fun e => hne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val e)))
  have key : ∀ a b, a ≠ b →
      T a + T b + ∑ l, (if IsNearSide l a ↔ IsNearSide l b then 0 else Q l) =
        triangles y t a + triangles y t b +
          ∑ l, (if IsNearSide l a ↔ IsNearSide l b then 0 else squares y t l) := by
    intro a b hab
    have hg : edgeGaps x t a b = triangles x t a + triangles x t b + 1 +
        ∑ l : Fin 3, if IsNearSide l a ↔ IsNearSide l b then 0 else squares x t l :=
      h.labelled.numbers.isFlatCoordinates.edgeGaps_eq (t := (t, false)) hab
    have hg' : edgeGaps y t a b = triangles y t a + triangles y t b + 1 +
        ∑ l : Fin 3, if IsNearSide l a ↔ IsNearSide l b then 0 else squares y t l :=
      h.numbers.isFlatCoordinates.edgeGaps_eq (t := (t, false)) hab
    have hgaps := h.gaps t a b hab
    set q := ∑ l : Fin 3, if IsNearSide l a ↔ IsNearSide l b then 0 else squares x t l
    rw [show edgeGaps x t a b - 1 = triangles x t a + q + triangles x t b by omega,
      Nat.count_add, Nat.count_add, h.count_triangles a b hab] at hgaps
    have hlast : Nat.count (fun i => IsKeptSpot V x S t a b (triangles x t a + q + i))
        (triangles x t b) = T b := by
      rw [show T b = _ from (h.count_triangles b a hab.symm).symm]
      refine count_eq_of_reflect fun i hi => ?_
      rw [← isKeptSpot_flip t a b (show triangles x t a + q + i + 1 < _ by omega),
        show edgeGaps x t a b - 2 - (triangles x t a + q + i) = triangles x t b - 1 - i by omega]
    have hmid : Nat.count (fun i => IsKeptSpot V x S t a b (triangles x t a + i)) q =
        ∑ l, (if IsNearSide l a ↔ IsNearSide l b then 0 else Q l) := by
      by_cases hl : ∃ l, ¬(IsNearSide l a ↔ IsNearSide l b) ∧ squares x t l ≠ 0
      · obtain ⟨l, hl, hl0⟩ := hl
        have hz : ∀ l', l' ≠ l → squares x t l' = 0 := fun l' hne =>
          (hc x h.labelled.numbers l' l hne).resolve_right hl0
        have hq : q = squares x t l :=
          (Finset.sum_eq_single l (fun l' _ hne => by simp [hz l' hne]) (by simp)).trans (if_neg hl)
        rw [Finset.sum_eq_single l (fun l' _ hne => by simp [Q, hz l' hne]) (by simp), if_neg hl,
          hq]
        simp only [Q]
        by_cases ha : IsNearSide l a
        · exact h.count_segment a b l ha fun hb => hl (iff_of_true ha hb)
        · have hb : IsNearSide l b := by
            by_contra hb
            exact hl (iff_of_false ha hb)
          rw [← h.count_segment b a l hb ha]
          refine count_eq_of_reflect fun i hi => ?_
          rw [← isKeptSpot_flip t a b (show triangles x t a + i + 1 < _ by omega),
            show edgeGaps x t a b - 2 - (triangles x t a + i) =
              triangles x t b + (squares x t l - 1 - i) by omega]
      · replace hl : ∀ l, ¬(IsNearSide l a ↔ IsNearSide l b) → squares x t l = 0 :=
          fun l e => by_contra fun h0 => hl ⟨l, e, h0⟩
        have hq : q = 0 := Finset.sum_eq_zero fun l _ => by
          by_cases e : IsNearSide l a ↔ IsNearSide l b
          · rw [if_pos e]
          · rw [if_neg e, hl l e]
        rw [hq, Nat.count_zero]
        refine (Finset.sum_eq_zero fun l _ => ?_).symm
        by_cases e : IsNearSide l a ↔ IsNearSide l b
        · rw [if_pos e]
        · simp [Q, hl l e]
    simp only [T] at hlast ⊢
    omega
  obtain ⟨hT, hQ⟩ := eq_of_edge_sums (T := T) (Q := Q) (T' := triangles y t)
    (Q' := squares y t) (fun l l' hne => (hc x h.labelled.numbers l l' hne).imp
      (fun e => by simp [Q, e]) fun e => by simp [Q, e]) (hc y h.numbers) key
  intro k
  rcases (by decide : ∀ k : Fin 7, (∃ a : Fin 4, k = a.castLE (Nat.le_add_right 4 3)) ∨
    ∃ l : Fin 3, k = ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩) k with ⟨a, rfl⟩ | ⟨l, rfl⟩
  · exact congrFun hT a
  · exact congrFun hQ l

/-- The renumbered crossing of a kept disc counts the kept points before it. -/
theorem count_spot (hj : j < x (t, k.castLE (by norm_num))) (e : CrossingEdge k) :
    Nat.count (IsKeptDisc V x S t k) j + spotOffset y t k e.1.1 =
      Nat.count (IsKeptSpot V x S t e.1.1 e.1.2) (j + spotOffset x t k e.1.1) := by
  by_cases hk : k.val < 4
  · simp only [spotOffset, if_pos hk, add_zero]
    refine (count_eq_of_forall fun i hi => ?_).symm
    have := h.isKeptSpot_iff (hi.trans hj) e
    simpa [spotOffset, hk] using this
  · simp only [spotOffset, if_neg hk]
    rw [add_comm j, Nat.count_add, h.count_triangles _ _ e.ne,
      show triangles y t e.1.1 = _ from (h.count_eq t (e.1.1.castLE (by norm_num))).symm, add_comm]
    refine congrArg₂ (· + ·) rfl (count_eq_of_forall fun i hi => ?_)
    have := h.isKeptSpot_iff (hi.trans hj) e
    simpa [spotOffset, hk, add_comm i] using this.symm

omit h in
/-- The ranks of a kept point from the two ends. -/
theorem count_flip (t : τ) (a b : Fin 4) {i : ℕ} (hi : i + 1 < edgeGaps x t a b)
    (hS : IsKeptSpot V x S t a b i) :
    Nat.count (IsKeptSpot V x S t b a) (edgeGaps x t a b - 2 - i) +
      Nat.count (IsKeptSpot V x S t a b) i + 1 =
        Nat.count (IsKeptSpot V x S t a b) (edgeGaps x t a b - 1) := by
  rw [show edgeGaps x t a b - 1 = i + 1 + (edgeGaps x t a b - 2 - i) by omega, Nat.count_add,
    Nat.count_succ, if_pos hS]
  have : Nat.count (IsKeptSpot V x S t b a) (edgeGaps x t a b - 2 - i) =
      Nat.count (fun l => IsKeptSpot V x S t a b (i + 1 + l)) (edgeGaps x t a b - 2 - i) :=
    (count_eq_of_reflect fun l hl => by
      rw [← isKeptSpot_flip t a b (show i + 1 + l + 1 < _ by omega),
        show edgeGaps x t a b - 2 - (i + 1 + l) = edgeGaps x t a b - 2 - i - 1 - l by omega]).symm
  omega

/-- Two kept points of edges are one exactly when their ranks name one point. -/
theorem spot_eq_iff {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') {i i' : ℕ}
    (hi : i + 1 < edgeGaps x t a b) (hi' : i' + 1 < edgeGaps x u a' b')
    (hS : IsKeptSpot V x S t a b i) (hS' : IsKeptSpot V x S u a' b' i') :
    placeMap V t (edgePoint a b (((i : ℝ) + 1) / edgeGaps x t a b)) =
        placeMap V u (edgePoint a' b' (((i' : ℝ) + 1) / edgeGaps x u a' b')) ↔
      placeMap V t (edgePoint a b (((Nat.count (IsKeptSpot V x S t a b) i : ℝ) + 1) /
          edgeGaps y t a b)) =
        placeMap V u (edgePoint a' b' (((Nat.count (IsKeptSpot V x S u a' b') i' : ℝ) + 1) /
          edgeGaps y u a' b')) := by
  have hV := h.labelled.label_injective
  have rank : ∀ {t a b i}, i + 1 < edgeGaps x t a b → IsKeptSpot V x S t a b i → a ≠ b →
      Nat.count (IsKeptSpot V x S t a b) i + 1 < edgeGaps y t a b := fun {t a b i} hi hS hab => by
    rw [h.gaps t a b hab]
    have := Nat.count_monotone (IsKeptSpot V x S t a b)
      (show i + 1 ≤ edgeGaps x t a b - 1 by omega)
    rw [Nat.count_succ, if_pos hS] at this
    omega
  rw [placeMap_edgePoint_eq_iff hV hab hab' (spot_ratio_mem hi) (spot_ratio_mem hi'),
    placeMap_edgePoint_eq_iff hV hab hab' (spot_ratio_mem (rank hi hS hab))
      (spot_ratio_mem (rank hi' hS' hab'))]
  have sameGaps : ∀ {a b a' b'}, a ≠ b → a' ≠ b' → V t a = V u a' → V t b = V u b' →
      edgeGaps x t a b = edgeGaps x u a' b' ∧ edgeGaps y t a b = edgeGaps y u a' b' ∧
        IsKeptSpot V x S t a b = IsKeptSpot V x S u a' b' := by
    intro a b a' b' hab hab' ha hb
    have hg := h.labelled.edgeGaps_eq t u a b a' b' ha hb
    have hP : IsKeptSpot V x S t a b = IsKeptSpot V x S u a' b' := by
      funext l
      simp only [IsKeptSpot, placeMap_edgePoint, ha, hb, hg]
    exact ⟨hg, by rw [h.gaps t a b hab, h.gaps u a' b' hab', hP, hg], hP⟩
  refine or_congr (and_congr_right fun ha => and_congr_right fun hb => ?_)
    (and_congr_right fun ha => and_congr_right fun hb => ?_)
  · obtain ⟨hg, hgy, hP⟩ := sameGaps hab hab' ha hb
    have g0 : ((edgeGaps x u a' b' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have gy0 : ((edgeGaps y u a' b' : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (edgeGaps_pos hab').ne'
    rw [hg, hgy, div_left_inj' g0, div_left_inj' gy0, add_left_inj, add_left_inj, Nat.cast_inj,
      Nat.cast_inj, hP]
    rw [hP] at hS
    exact ⟨fun e => by rw [e], fun e => Nat.count_injective hS hS' e⟩
  · obtain ⟨hg, hgy, hP⟩ := sameGaps hab hab'.symm ha hb
    rw [edgeGaps_comm u b' a'] at hg hgy
    have hfl := count_flip u a' b' hi' hS'
    have hey := h.gaps u a' b' hab'
    have hS'' : IsKeptSpot V x S u b' a' (edgeGaps x u a' b' - 2 - i') :=
      (isKeptSpot_flip u a' b' hi').2 hS'
    have flip : ∀ {m m' g : ℕ}, m' + 2 ≤ g →
        (((m : ℝ) + 1) / g = 1 - ((m' : ℝ) + 1) / g ↔ m = g - 2 - m') := by
      intro m m' g hg
      have g0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq g0]
      constructor
      · intro e
        have : m + 1 + (m' + 1) = g := by exact_mod_cast e
        omega
      · intro e
        exact_mod_cast (show m + 1 + (m' + 1) = g by omega)
    rw [hg, hgy, flip (by omega), flip (by omega), hP]
    rw [hP] at hS
    constructor
    · intro e; subst e; omega
    · intro e
      exact Nat.count_injective hS hS'' (by omega)

/-- **Kept crossings are one exactly when the renumbered ones are.** -/
theorem discSpot_eq_iff (hj : j < x (t, k.castLE (by norm_num)))
    (hj' : j' < x (u, k'.castLE (by norm_num))) (hk : IsKeptDisc V x S t k j)
    (hk' : IsKeptDisc V x S u k' j') (e : CrossingEdge k) (e' : CrossingEdge k') :
    placeMap V t (discSpot x t k j e) = placeMap V u (discSpot x u k' j' e') ↔
      placeMap V t (discSpot y t k (Nat.count (IsKeptDisc V x S t k) j) e) =
        placeMap V u (discSpot y u k' (Nat.count (IsKeptDisc V x S u k') j') e') := by
  simp only [discSpot_eq_edgePoint]
  rw [h.count_spot hj e, h.count_spot hj' e']
  exact h.spot_eq_iff e.ne e'.ne (spotOffset_lt h.labelled.numbers hj e)
    (spotOffset_lt h.labelled.numbers hj' e') ((h.isKeptSpot_iff hj e).2 hk)
    ((h.isKeptSpot_iff hj' e').2 hk')

end IsKeptPart

end LowDimensionalTopology.Tower
