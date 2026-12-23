/-
The surface and the boundary of a tangle cobordism.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Topology.FinitePieces
import Canon.Models.FurtherTheorems.TangleMovie.Trace

/-!
# Surfaces and boundaries of tangle cobordisms

The boundary of a cobordism consists of its two tangles and the end points times the interval.  This
gives the parity of a cobordism between tangles whose arcs join the same end points.  The surface
swept out by a motion is a disjoint union of squares and annuli.

## Main results

* `FurtherTheorems.TangleMovie.TangleCobordism.mem_boundary_iff`: the boundary.
* `FurtherTheorems.TangleMovie.TangleCobordism.parityShift_eq`: the parity.
* `FurtherTheorems.TangleMovie.TangleCobordism.eulerCharacteristic_ofMotion`: the Euler characteristic
  of the surface swept out by a motion is the number of arcs.
-/

open Set AlgebraicTopology
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

variable {k l k' l' : ℕ}

section Box

/-- The closed box. -/
theorem closure_openBox (T : TangleB k l) : closure (TangleB.openBox T.width T.height) =
    Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
  have h : TangleB.openBox T.width T.height = Ioo 0 T.width ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 T.height := by
    ext x
    simp [TangleB.openBox, and_assoc]
  rw [h, closure_prod_eq, closure_prod_eq, closure_Ioo T.width_pos.ne, closure_Ioo T.height_pos.ne,
    closure_Ioo (by norm_num)]

/-- The points of the end lines lie in the closed box. -/
theorem endLines_subset_closure (T : TangleB k l) :
    TangleB.endLines T.width T.height ⊆ closure (TangleB.openBox T.width T.height) := by
  rintro x ⟨h0, h1, hy, hz⟩
  rw [closure_openBox]
  refine ⟨⟨h0.le, h1.le⟩, ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩, ?_⟩
  rcases hz with hz | hz <;> rw [hz]
  · exact ⟨le_rfl, T.height_pos.le⟩
  · exact ⟨T.height_pos.le, le_rfl⟩

/-- The points of the end lines lie outside the open box. -/
theorem notMem_openBox_of_mem_endLines {w h : ℝ} {x : ℝ × ℝ × ℝ} (hx : x ∈ TangleB.endLines w h) :
    x ∉ TangleB.openBox w h := by
  rintro ⟨-, -, -, -, h1, h2⟩
  rcases hx.2.2.2 with h | h
  · exact h1.ne' h
  · exact h2.ne h

/-- The part of a prolonged tangle in the closed box is the tangle. -/
theorem HasStraightEnds.mem_carrier_iff {T : TangleB k l} (hT : HasStraightEnds T)
    {x : ℝ × ℝ × ℝ} : x ∈ T.carrier ↔
      x ∈ longCarrier T ∧ x ∈ closure (TangleB.openBox T.width T.height) := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h
      refine ⟨mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact endLines_subset_closure T (T.arc_zero_mem i)
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact endLines_subset_closure T (T.arc_one_mem i)
      · exact subset_closure (T.arc_mem_openBox i s ⟨h0, h1⟩)
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
      exact ⟨mem_iUnion.2 ⟨Sum.inr j, s, rfl⟩, subset_closure (T.circle_mem_openBox j s)⟩
  · rintro ⟨h, hb⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    rcases i with i | j
    · refine Or.inl (mem_iUnion.2 ⟨i, s, ?_, rfl⟩)
      by_contra hs
      rw [closure_openBox] at hb
      exact hT.notMem_Icc i hs hb.2.2
    · exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)

/-- The part of a tangle outside the open box are its end points. -/
theorem notMem_openBox_iff {T : TangleB k l} {x : ℝ × ℝ × ℝ} (hx : x ∈ T.carrier) :
    x ∉ TangleB.openBox T.width T.height ↔ ∃ i, x = T.arc i 0 ∨ x = T.arc i 1 := by
  constructor
  · intro hn
    rcases hx with h | h
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h
      refine ⟨i, ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact Or.inl rfl
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact Or.inr rfl
      · exact (hn (T.arc_mem_openBox i s ⟨h0, h1⟩)).elim
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
      exact (hn (T.circle_mem_openBox j s)).elim
  · rintro ⟨i, rfl | rfl⟩
    · exact notMem_openBox_of_mem_endLines (T.arc_zero_mem i)
    · exact notMem_openBox_of_mem_endLines (T.arc_one_mem i)

end Box

namespace TangleCobordism

variable {T₀ : TangleB k l} {T₁ : TangleB k' l'}

/-- The first tangle of a cobordism has straight ends. -/
theorem hasStraightEnds_bottom (S : TangleCobordism T₀ T₁) : HasStraightEnds T₀ := by
  obtain ⟨δ, hδ, h⟩ := S.bottom'
  exact (h 0 hδ).2.2.1

/-- The last tangle of a cobordism has straight ends. -/
theorem hasStraightEnds_top (S : TangleCobordism T₀ T₁) : HasStraightEnds T₁ := by
  obtain ⟨δ, hδ, h⟩ := S.top'
  exact (h 1 (by linarith)).2.2.1

/-- The boundary of a cobordism consists of the two tangles at the times `0` and `1` and of the end
points at the times between. -/
theorem mem_boundary_iff (S : TangleCobordism T₀ T₁) {p : (ℝ × ℝ × ℝ) × ℝ} :
    p ∈ S.boundary ↔ p.2 = 0 ∧ p.1 ∈ T₀.carrier ∨ p.2 = 1 ∧ p.1 ∈ T₁.carrier ∨
      p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ i, p.1 = T₀.arc i 0 ∨ p.1 = T₀.arc i 1 := by
  obtain ⟨δ, hδ, h0⟩ := S.bottom'
  obtain ⟨δ', hδ', h1⟩ := S.top'
  obtain ⟨K, hK, -, hs⟩ := S.side'
  have h0' := h0 0 hδ
  have h1' := h1 1 (by linarith)
  have hc0 : ∀ x, x ∈ T₀.carrier ↔ (x, (0 : ℝ)) ∈ S.carrier ∧
      x ∈ closure (TangleB.openBox T₀.width T₀.height) := fun x => by
    rw [h0'.2.2.1.mem_carrier_iff, h0'.2.2.2.1]
  have hc1 : ∀ x, x ∈ T₁.carrier ↔ (x, (1 : ℝ)) ∈ S.carrier ∧
      x ∈ closure (TangleB.openBox T₀.width T₀.height) := fun x => by
    rw [h1'.2.2.1.mem_carrier_iff, h1'.2.2.2.1, h1'.1, h1'.2.1]
  obtain ⟨x, t⟩ := p
  constructor
  · rintro ⟨⟨hp, hb, ht⟩, hn⟩
    change x ∈ _ at hb
    change t ∈ _ at ht
    rcases eq_or_lt_of_le ht.1 with h | ht0
    · subst h
      exact Or.inl ⟨rfl, (hc0 x).2 ⟨hp, hb⟩⟩
    rcases eq_or_lt_of_le ht.2 with h | ht1
    · subst h
      exact Or.inr (Or.inl ⟨rfl, (hc1 x).2 ⟨hp, hb⟩⟩)
    · have hx : x ∉ TangleB.openBox T₀.width T₀.height := fun hx => hn ⟨hx, ht0, ht1⟩
      have hl := (hs x (fun h => hx (hK h)) t).1 hp
      exact Or.inr (Or.inr ⟨ht, (notMem_openBox_iff (h0'.2.2.1.mem_carrier_iff.2 ⟨hl, hb⟩)).1 hx⟩)
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩ | ⟨ht, i, hi⟩)
    · change t = 0 at h
      subst h
      obtain ⟨hp, hb⟩ := (hc0 x).1 hx
      exact ⟨⟨hp, hb, left_mem_Icc.2 zero_le_one⟩, fun h => lt_irrefl _ h.2.1⟩
    · change t = 1 at h
      subst h
      obtain ⟨hp, hb⟩ := (hc1 x).1 hx
      exact ⟨⟨hp, hb, right_mem_Icc.2 zero_le_one⟩, fun h => lt_irrefl _ h.2.2⟩
    · have hx : x ∈ TangleB.endLines T₀.width T₀.height := by
        rcases hi with hi | hi
        · exact (show x = _ from hi) ▸ T₀.arc_zero_mem i
        · exact (show x = _ from hi) ▸ T₀.arc_one_mem i
      have hn := notMem_openBox_of_mem_endLines hx
      refine ⟨⟨(hs x (fun h => hn (hK h)) t).2 ?_, endLines_subset_closure T₀ hx, ht⟩,
        fun h => hn h.1⟩
      rcases hi with hi | hi
      · exact mem_iUnion.2 ⟨Sum.inl i, 0, hi.symm⟩
      · exact mem_iUnion.2 ⟨Sum.inl i, 1, hi.symm⟩

/-- If the prolonged surface is the product of a prolonged tangle with the times, then the surface
is the product of the tangle with the interval. -/
theorem surface_eq_of_product {T : TangleB k l} {S : TangleCobordism T T}
    (h : S.carrier = {p | p.1 ∈ longCarrier T}) : S.surface = T.carrier ×ˢ Icc 0 1 := by
  ext p
  rw [surface, h, mem_prod, S.hasStraightEnds_bottom.mem_carrier_iff, and_assoc]
  exact Iff.rfl

end TangleCobordism

section Parity

variable {T₀ : TangleB k l} {T₁ : TangleB k l'}

/-- The circles of the boundary of a cobordism between two tangles whose arcs join the same end
points: one for every arc, and one for every circle of either tangle. -/
def boundaryCircle (T₀ : TangleB k l) (T₁ : TangleB k l') :
    Fin k ⊕ Fin l ⊕ Fin l' → Set ((ℝ × ℝ × ℝ) × ℝ) :=
  Sum.elim (fun i => ((T₀.arc i '' Icc 0 1) ×ˢ {0} ∪ {T₀.arc i 0} ×ˢ Icc 0 1) ∪
      ({T₀.arc i 1} ×ˢ Icc 0 1 ∪ (T₁.arc i '' Icc 0 1) ×ˢ {1}))
    (Sum.elim (fun j => range (T₀.circle j) ×ˢ {0}) fun j => range (T₁.circle j) ×ˢ {1})

theorem isConnected_range_circle (T : TangleB k l) (j : Fin l) : IsConnected (range (T.circle j)) :=
  isConnected_range (T.circle_contDiff j).continuous

theorem isConnected_boundaryCircle (h : ∀ i, T₁.arc i 0 = T₀.arc i 0 ∧ T₁.arc i 1 = T₀.arc i 1)
    (c : Fin k ⊕ Fin l ⊕ Fin l') : IsConnected (boundaryCircle T₀ T₁ c) := by
  have hI : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rcases c with i | j | j
  · have hA : ∀ {l : ℕ} (T : TangleB k l), IsConnected (T.arc i '' Icc 0 1) := fun T =>
      hI.image _ (T.arc_contDiff i).continuous.continuousOn
    refine IsConnected.union ⟨(T₀.arc i 1, 0), Or.inl ⟨mem_image_of_mem _ h1, rfl⟩,
      Or.inl ⟨rfl, h0⟩⟩ (IsConnected.union ⟨(T₀.arc i 0, 0), ⟨mem_image_of_mem _ h0, rfl⟩, rfl, h0⟩
        ((hA T₀).prod isConnected_singleton) (isConnected_singleton.prod hI))
      (IsConnected.union ⟨(T₀.arc i 1, 1), ⟨rfl, h1⟩, ⟨1, h1, (h i).2⟩, rfl⟩
        (isConnected_singleton.prod hI) ((hA T₁).prod isConnected_singleton))
  · exact (isConnected_range_circle T₀ j).prod isConnected_singleton
  · exact (isConnected_range_circle T₁ j).prod isConnected_singleton

theorem isClosed_boundaryCircle (c : Fin k ⊕ Fin l ⊕ Fin l') :
    IsClosed (boundaryCircle T₀ T₁ c) := by
  have hC : ∀ {k l : ℕ} (T : TangleB k l) (j : Fin l), IsCompact (range (T.circle j)) := by
    intro k l T j
    rw [← (T.circle_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (T.circle_contDiff j).continuous
  rcases c with i | j | j
  · have hA : ∀ {l : ℕ} (T : TangleB k l), IsCompact (T.arc i '' Icc 0 1) := fun T =>
      isCompact_Icc.image (T.arc_contDiff i).continuous
    exact ((((hA T₀).prod isCompact_singleton).union (isCompact_singleton.prod isCompact_Icc)).union
      ((isCompact_singleton.prod isCompact_Icc).union
        ((hA T₁).prod isCompact_singleton))).isClosed
  · exact ((hC T₀ j).prod isCompact_singleton).isClosed
  · exact ((hC T₁ j).prod isCompact_singleton).isClosed

/-- Every point of a circle of the boundary lies, before the time `1`, on the curve of the first
tangle that belongs to it, and at the time `1` on that of the second. -/
theorem exists_of_mem_boundaryCircle
    (h : ∀ i, T₁.arc i 0 = T₀.arc i 0 ∧ T₁.arc i 1 = T₀.arc i 1) {c : Fin k ⊕ Fin l ⊕ Fin l'}
    {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ boundaryCircle T₀ T₁ c) :
    p.2 ≠ 1 ∧ (∃ i s, T₀.curve i s = p.1 ∧ c = Sum.map id Sum.inl i) ∨
      p.2 = 1 ∧ ∃ i s, T₁.curve i s = p.1 ∧ c = Sum.map id Sum.inr i := by
  rcases c with i | j | j
  · by_cases h1 : p.2 = 1
    · refine Or.inr ⟨h1, Sum.inl i, ?_⟩
      rcases hp with (⟨-, h2⟩ | ⟨h2, -⟩) | ⟨h2, -⟩ | ⟨⟨s, -, hs⟩, -⟩
      · rw [h1] at h2
        exact absurd h2 one_ne_zero
      · exact ⟨0, (h i).1.trans h2.symm, rfl⟩
      · exact ⟨1, (h i).2.trans h2.symm, rfl⟩
      · exact ⟨s, hs, rfl⟩
    · refine Or.inl ⟨h1, Sum.inl i, ?_⟩
      rcases hp with (⟨⟨s, -, hs⟩, -⟩ | ⟨h2, -⟩) | ⟨h2, -⟩ | ⟨-, h2⟩
      · exact ⟨s, hs, rfl⟩
      · exact ⟨0, h2.symm, rfl⟩
      · exact ⟨1, h2.symm, rfl⟩
      · exact absurd h2 h1
  · obtain ⟨⟨s, hs⟩, h0⟩ := hp
    exact Or.inl ⟨by rw [show p.2 = 0 from h0]; exact zero_ne_one, Sum.inr j, s, hs, rfl⟩
  · obtain ⟨⟨s, hs⟩, h1⟩ := hp
    exact Or.inr ⟨h1, Sum.inr j, s, hs, rfl⟩

/-- The parity of a cobordism between two tangles whose arcs join the same end points is the number
of their circles. -/
theorem TangleCobordism.parityShift_eq (S : TangleCobordism T₀ T₁)
    (h : ∀ i, T₁.arc i 0 = T₀.arc i 0 ∧ T₁.arc i 1 = T₀.arc i 1) :
    S.parityShift = l + l' := by
  have hd : Pairwise (Function.onFun Disjoint (boundaryCircle T₀ T₁)) := by
    intro c c' hne
    refine disjoint_left.2 fun p hp hp' => hne ?_
    rcases exists_of_mem_boundaryCircle h hp with ⟨h1, i, s, hs, rfl⟩ | ⟨h1, i, s, hs, rfl⟩ <;>
    rcases exists_of_mem_boundaryCircle h hp' with ⟨h1', i', s', hs', rfl⟩ | ⟨h1', i', s', hs', rfl⟩
    · rw [(S.hasStraightEnds_bottom.curve_injective (hs.trans hs'.symm)).1]
    · exact absurd h1' h1
    · exact absurd h1 h1'
    · rw [(S.hasStraightEnds_top.curve_injective (hs.trans hs'.symm)).1]
  have hb : S.boundary = ⋃ c, boundaryCircle T₀ T₁ c := by
    ext p
    rw [S.mem_boundary_iff, mem_iUnion]
    constructor
    · rintro (⟨h0, hx | hx⟩ | ⟨h1, hx | hx⟩ | ⟨ht, i, hi | hi⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inl i, Or.inl (Or.inl ⟨hi, h0⟩)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inr (Sum.inl j), hj, h0⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inl i, Or.inr (Or.inr ⟨hi, h1⟩)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inr (Sum.inr j), hj, h1⟩
      · exact ⟨Sum.inl i, Or.inl (Or.inr ⟨hi, ht⟩)⟩
      · exact ⟨Sum.inl i, Or.inr (Or.inl ⟨hi, ht⟩)⟩
    · rintro ⟨i | j | j, hp⟩
      · rcases hp with (⟨hx, h0⟩ | ⟨hx, ht⟩) | ⟨hx, ht⟩ | ⟨hx, h1⟩
        · exact Or.inl ⟨h0, Or.inl (mem_iUnion.2 ⟨i, hx⟩)⟩
        · exact Or.inr (Or.inr ⟨ht, i, Or.inl hx⟩)
        · exact Or.inr (Or.inr ⟨ht, i, Or.inr hx⟩)
        · exact Or.inr (Or.inl ⟨h1, Or.inl (mem_iUnion.2 ⟨i, hx⟩)⟩)
      · exact Or.inl ⟨hp.2, Or.inr (mem_iUnion.2 ⟨j, hp.1⟩)⟩
      · exact Or.inr (Or.inl ⟨hp.2, Or.inr (mem_iUnion.2 ⟨j, hp.1⟩)⟩)
  rw [TangleCobordism.parityShift, hb, FinitePieces.card_connectedComponents
    (isConnected_boundaryCircle h) isClosed_boundaryCircle hd]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  linear_combination CharTwo.add_self_eq_zero (k : ZMod 2)

end Parity

end FurtherTheorems.TangleMovie
