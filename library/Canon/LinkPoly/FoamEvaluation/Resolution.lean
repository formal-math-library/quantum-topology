/-
The webs obtained from a coloured link diagram by resolving its crossings into ladders.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.LinkPoly.FoamEvaluation.Web
import Canon.LinkPoly.FoamEvaluation.Ladder
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderGeometry
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Resolutions of a drawn diagram

At a crossing the two segments are seen as pointing up.  The strand from the lower left has
colour `a` and that from the lower right colour `b`, and the crossing is replaced, inside its
quadrilateral, by one of the ladders with lower rung `s`, where `max (0, b - a) ≤ s ≤ b`.

## Main definitions

* `GlFoam.DrawnDiagram.State`: a choice of a ladder at every crossing.
* `GlFoam.DrawnDiagram.resolution`: the web of such a choice.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram)

open Classical in
/-- The segment of a crossing that starts at the lower left when both point up: the over segment
at a positive crossing, the under segment at a negative one. -/
noncomputable def leftStrand (c : Fin D.numCrossings) : Fin D.numEdges :=
  if D.IsPositive c then D.overEdge c else D.underEdge c

open Classical in
/-- The segment of a crossing that starts at the lower right when both point up. -/
noncomputable def rightStrand (c : Fin D.numCrossings) : Fin D.numEdges :=
  if D.IsPositive c then D.underEdge c else D.overEdge c

/-- The colour of the strand from the lower left. -/
noncomputable def leftColour (c : Fin D.numCrossings) : ℕ :=
  D.colour (D.leftStrand c)

/-- The colour of the strand from the lower right. -/
noncomputable def rightColour (c : Fin D.numCrossings) : ℕ :=
  D.colour (D.rightStrand c)

/-- The points of the ladders at a crossing: its corners and the four points inside. -/
noncomputable def node (c : Fin D.numCrossings) : Fin 8 → ℝ × ℝ :=
  ladderNode (D.tail (D.leftStrand c)) (D.tail (D.rightStrand c)) (D.head (D.leftStrand c))
    (D.head (D.rightStrand c))

/-- A choice of a resolution at each crossing: one of `min (a, b) + 1` ladders, where `a` and `b`
are the colours that cross. -/
abbrev State : Type :=
  ∀ c : Fin D.numCrossings, Fin (min (D.leftColour c) (D.rightColour c) + 1)

/-- The thickness of the lower rung of the chosen ladder: `max (0, b - a)` and the choice. -/
noncomputable def rung (r : D.State) (c : Fin D.numCrossings) : ℕ :=
  (D.rightColour c - D.leftColour c) + r c

/-- The possible pieces of a resolution: the segments of the diagram, then eight segments for
each crossing. -/
abbrev Piece : Type :=
  Fin D.numEdges ⊕ Fin D.numCrossings × Fin 8

/-- Where a piece starts. -/
noncomputable def pieceTail : D.Piece → ℝ × ℝ :=
  Sum.elim D.tail fun x => D.node x.1 (ladderSource x.2)

/-- Where a piece ends. -/
noncomputable def pieceHead : D.Piece → ℝ × ℝ :=
  Sum.elim D.head fun x => D.node x.1 (ladderTarget x.2)

open Classical in
/-- The thickness of a piece in a resolution, `0` for a piece that is absent: a segment of the
diagram stays, with its colour, if it takes part in no crossing. -/
noncomputable def pieceThickness (r : D.State) : D.Piece → ℕ :=
  Sum.elim (fun e => if D.IsPlain e then D.colour e else 0) fun x =>
    ladderLabel (D.leftColour x.1) (D.rightColour x.1) (D.rung r x.1) x.2

/-- The pieces numbered: segments of the diagram first, then the crossings in their order. -/
def pieceNumber : D.Piece ≃ Fin (D.numEdges + D.numCrossings * 8) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- The numbers of the pieces present in a resolution. -/
noncomputable def present (r : D.State) : Finset (Fin (D.numEdges + D.numCrossings * 8)) :=
  Finset.univ.filter fun k => D.pieceThickness r (D.pieceNumber.symm k) ≠ 0

/-- The pieces present in a resolution, in their order. -/
noncomputable def pieceAt (r : D.State) (i : Fin (D.present r).card) : D.Piece :=
  D.pieceNumber.symm ((D.present r).orderEmbOfFin rfl i)

section Facts

theorem pieceThickness_pieceAt (r : D.State) (i : Fin (D.present r).card) :
    D.pieceThickness r (D.pieceAt r i) ≠ 0 :=
  (Finset.mem_filter.1 ((D.present r).orderEmbOfFin_mem rfl i)).2

theorem pieceAt_injective (r : D.State) : Function.Injective (D.pieceAt r) :=
  D.pieceNumber.symm.injective.comp ((D.present r).orderEmbOfFin rfl).injective

/-- A sum over the segments of a resolution is a sum over the pieces present. -/
theorem sum_pieceAt (r : D.State) (F : D.Piece → ℕ) :
    ∑ i, F (D.pieceAt r i) = ∑ x, if D.pieceThickness r x ≠ 0 then F x else 0 := by
  have h : ∑ i, F (D.pieceAt r i) = ∑ k ∈ D.present r, F (D.pieceNumber.symm k) := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ (D.present r) rfl, Finset.sum_map]
    rfl
  rw [h, present, Finset.sum_filter]
  exact D.pieceNumber.symm.sum_comp fun x => if D.pieceThickness r x ≠ 0 then F x else 0

theorem strands (c : Fin D.numCrossings) :
    D.IsPositive c ∧ D.leftStrand c = D.overEdge c ∧ D.rightStrand c = D.underEdge c ∨
      ¬ D.IsPositive c ∧ D.leftStrand c = D.underEdge c ∧ D.rightStrand c = D.overEdge c := by
  by_cases h : D.IsPositive c <;> simp [leftStrand, rightStrand, h]

theorem strands_injective : Function.Injective (Sum.elim D.leftStrand D.rightStrand) := by
  have key : ∀ x, ∃ y, Sum.elim D.overEdge D.underEdge y = Sum.elim D.leftStrand D.rightStrand x ∧
      Sum.elim id id y = Sum.elim id id x ∧
      (y.isLeft = x.isLeft ↔ D.IsPositive (Sum.elim id id x)) := by
    rintro (c | c) <;> rcases D.strands c with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩
    · exact ⟨.inl c, by simp [hl], rfl, by simp [h]⟩
    · exact ⟨.inr c, by simp [hl], rfl, by simp [h]⟩
    · exact ⟨.inr c, by simp [hr], rfl, by simp [h]⟩
    · exact ⟨.inl c, by simp [hr], rfl, by simp [h]⟩
  intro x y h
  obtain ⟨x', hx, hxc, hxs⟩ := key x
  obtain ⟨y', hy, hyc, hys⟩ := key y
  obtain rfl := D.crossing_injective (hx.trans (h.trans hy.symm))
  have hc : Sum.elim id id x = Sum.elim id id y := hxc.symm.trans hyc
  rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hc <;>
    subst hc
  all_goals first
    | rfl
    | (cases x' <;> simp at hxs hys <;> contradiction)

theorem isPlain_iff (e : Fin D.numEdges) :
    D.IsPlain e ↔ ∀ x, Sum.elim D.leftStrand D.rightStrand x ≠ e := by
  constructor
  · rintro h (c | c) <;> rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;>
      simp [hl, hr, (h c).1, (h c).2]
  · intro h c
    rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;>
      have h1 := h (.inl c) <;> have h2 := h (.inr c) <;> simp [hl, hr] at h1 h2
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩

theorem leftColour_pos (c : Fin D.numCrossings) : 0 < D.leftColour c := D.colour_pos _

theorem rightColour_pos (c : Fin D.numCrossings) : 0 < D.rightColour c := D.colour_pos _

theorem rung_le (r : D.State) (c : Fin D.numCrossings) : D.rung r c ≤ D.rightColour c := by
  have := (r c).isLt
  unfold rung
  omega

theorem le_rung (r : D.State) (c : Fin D.numCrossings) :
    D.rightColour c ≤ D.leftColour c + D.rung r c := by
  unfold rung
  omega

/-- The four corners of a crossing are the ends of its two segments. -/
theorem corner_set (c : Fin D.numCrossings) :
    ({D.tail (D.leftStrand c), D.tail (D.rightStrand c), D.head (D.leftStrand c),
      D.head (D.rightStrand c)} : Set (ℝ × ℝ)) =
    {D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} := by
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] <;> ext x <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto

theorem strands_cross (c : Fin D.numCrossings) :
    ((D.head (D.leftStrand c)).1 - (D.tail (D.leftStrand c)).1) *
        ((D.head (D.rightStrand c)).2 - (D.tail (D.rightStrand c)).2) -
      ((D.head (D.leftStrand c)).2 - (D.tail (D.leftStrand c)).2) *
        ((D.head (D.rightStrand c)).1 - (D.tail (D.rightStrand c)).1) ≠ 0 ∧
    (openSegment ℝ (D.tail (D.leftStrand c)) (D.head (D.leftStrand c)) ∩
      openSegment ℝ (D.tail (D.rightStrand c)) (D.head (D.rightStrand c))).Nonempty := by
  obtain ⟨h1, h2⟩ := D.crosses c
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at h1
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr]
  · exact ⟨h1, h2⟩
  · refine ⟨fun e => h1 (by linarith), ?_⟩
    rwa [Set.inter_comm]

theorem node_injective (c : Fin D.numCrossings) : Function.Injective (D.node c) :=
  ladderNode_injective (D.strands_cross c).1 (D.strands_cross c).2

theorem node_mem_hull (c : Fin D.numCrossings) (k : Fin 8) :
    D.node c k ∈ convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
  rw [← D.corner_set c]
  exact ladderNode_mem_convexHull k

theorem exists_corner (c : Fin D.numCrossings) {x : ℝ × ℝ}
    (h : x ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ))) : ∃ k : Fin 8, k < 4 ∧ D.node c k = x := by
  rw [← D.corner_set c] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩

/-- A point inside the quadrilateral of a crossing is no end of a segment of the diagram. -/
theorem inner_ne_end (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) (e : Fin D.numEdges) :
    D.node c k ≠ D.tail e ∧ D.node c k ≠ D.head e := by
  suffices h : ∀ x, (x = D.tail e ∨ x = D.head e) → D.node c k ≠ x from
    ⟨h _ (.inl rfl), h _ (.inr rfl)⟩
  intro x hx he
  have hcorner : x ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
      D.head (D.underEdge c)} : Set (ℝ × ℝ)) := by
    by_cases h1 : e = D.overEdge c
    · subst h1
      rcases hx with rfl | rfl <;> simp
    by_cases h2 : e = D.underEdge c
    · subst h2
      rcases hx with rfl | rfl <;> simp
    refine (D.quad_edge c e h1 h2 ⟨he ▸ D.node_mem_hull c k, ?_⟩).1
    rcases hx with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  obtain ⟨j, hj, hje⟩ := D.exists_corner c hcorner
  obtain rfl := D.node_injective c (hje.trans he.symm)
  exact absurd (lt_of_lt_of_le hj hk) (lt_irrefl _)

theorem inner_inj {c c' : Fin D.numCrossings} {k k' : Fin 8} (hk : 4 ≤ k)
    (h : D.node c k = D.node c' k') : c = c' ∧ k = k' := by
  by_cases hc : c = c'
  · subst hc
    exact ⟨rfl, D.node_injective c h⟩
  · obtain ⟨j, hj, hje⟩ := D.exists_corner c
      (D.quad_quad c c' hc ⟨D.node_mem_hull c k, h ▸ D.node_mem_hull c' k'⟩).1
    obtain rfl := D.node_injective c hje
    exact absurd (lt_of_lt_of_le hj hk) (lt_irrefl _)

theorem pieceTail_ne_pieceHead (x : D.Piece) : D.pieceTail x ≠ D.pieceHead x := by
  rcases x with e | ⟨c, i⟩
  · exact D.tail_ne_head e
  · intro h
    have := D.node_injective c h
    revert this
    fin_cases i <;> decide

theorem isPlain_of_present (r : D.State) {e : Fin D.numEdges}
    (h : D.pieceThickness r (.inl e) ≠ 0) : D.IsPlain e := by
  by_contra hp
  simp [pieceThickness, hp] at h

/-- Pieces present meet only at common ends. -/
theorem piece_meet (r : D.State) {x y : D.Piece} (hxy : x ≠ y) (hx : D.pieceThickness r x ≠ 0)
    (hy : D.pieceThickness r y ≠ 0) :
    segment ℝ (D.pieceTail x) (D.pieceHead x) ∩ segment ℝ (D.pieceTail y) (D.pieceHead y) ⊆
      ({D.pieceTail x, D.pieceHead x} : Set (ℝ × ℝ)) ∩ {D.pieceTail y, D.pieceHead y} := by
  have hull : ∀ (c : Fin D.numCrossings) (i : Fin 8),
      segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i)) ⊆
        convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
          D.head (D.underEdge c)} : Set (ℝ × ℝ)) := fun c i =>
    (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _)
  have endOfCorner : ∀ (c : Fin D.numCrossings) (i : Fin 8) (z : ℝ × ℝ),
      z ∈ ({D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c),
        D.head (D.underEdge c)} : Set (ℝ × ℝ)) →
      z ∈ segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i)) →
      z ∈ ({D.node c (ladderSource i), D.node c (ladderTarget i)} : Set (ℝ × ℝ)) := by
    intro c i z hz hs
    obtain ⟨k, hk, rfl⟩ := D.exists_corner c hz
    exact ladder_corner (D.strands_cross c).1 (D.strands_cross c).2 hk hs
  rcases x with e | ⟨c, i⟩ <;> rcases y with e' | ⟨c', i'⟩
  · have he := D.isPlain_of_present r hx
    exact D.meet e e' (by simpa using hxy) fun c =>
      ⟨fun h => (he c).1 h.1, fun h => (he c).2 h.2⟩
  · rintro z ⟨hz, hz'⟩
    have he := D.isPlain_of_present r hx
    obtain ⟨h1, h2⟩ := D.quad_edge c' e (Ne.symm (he c').1) (Ne.symm (he c').2)
      ⟨hull c' i' hz', hz⟩
    exact ⟨h2, endOfCorner c' i' z h1 hz'⟩
  · rintro z ⟨hz, hz'⟩
    have he := D.isPlain_of_present r hy
    obtain ⟨h1, h2⟩ := D.quad_edge c e' (Ne.symm (he c).1) (Ne.symm (he c).2)
      ⟨hull c i hz, hz'⟩
    exact ⟨endOfCorner c i z h1 hz, h2⟩
  · by_cases hc : c = c'
    · subst hc
      exact ladder_meet (D.strands_cross c).1 (D.strands_cross c).2 (by simpa using hxy)
    · rintro z ⟨hz, hz'⟩
      obtain ⟨h1, h2⟩ := D.quad_quad c c' hc ⟨hull c i hz, hull c' i' hz'⟩
      exact ⟨endOfCorner c i z h1 hz, endOfCorner c' i' z h2 hz'⟩

open Classical in
/-- The weighted number of pieces that end at `p`, or start there. -/
noncomputable def endWeight (r : D.State) (f : D.Piece → ℝ × ℝ) (g : ℕ → ℕ) (p : ℝ × ℝ) : ℕ :=
  ∑ x, if f x = p then g (D.pieceThickness r x) else 0

open Classical in
theorem sum_strands (F : Fin D.numEdges → ℕ) :
    ∑ e, F e = (∑ e, if D.IsPlain e then F e else 0) +
      ∑ c, (F (D.leftStrand c) + F (D.rightStrand c)) := by
  have h : ∑ e ∈ Finset.univ.filter (fun e => ¬ D.IsPlain e), F e =
      ∑ x : Fin D.numCrossings ⊕ Fin D.numCrossings, F (Sum.elim D.leftStrand D.rightStrand x) := by
    rw [← Finset.sum_image fun a _ b _ h => D.strands_injective h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [D.isPlain_iff e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      not_forall, ne_eq, not_not]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.IsPlain F, Finset.sum_filter, h,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp

open Classical in
theorem endWeight_eq (r : D.State) (f : D.Piece → ℝ × ℝ) {g : ℕ → ℕ} (hg : g 0 = 0) (p : ℝ × ℝ) :
    D.endWeight r f g p = (∑ e, if D.IsPlain e then (if f (.inl e) = p then g (D.colour e) else 0)
      else 0) + ∑ c, ∑ i, if f (.inr (c, i)) = p then
        g (ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) i) else 0 := by
  rw [endWeight, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : D.IsPlain e <;> simp [pieceThickness, h, hg]

open Classical in
/-- Away from the insides of the quadrilaterals the pieces end as the diagram does. -/
theorem endWeight_outside (r : D.State) {g : ℕ → ℕ} (hg : g 0 = 0) {p : ℝ × ℝ}
    (hp : ∀ c, ∀ k : Fin 8, 4 ≤ k → D.node c k ≠ p) :
    D.endWeight r D.pieceHead g p = (∑ e, if D.head e = p then g (D.colour e) else 0) ∧
      D.endWeight r D.pieceTail g p = ∑ e, if D.tail e = p then g (D.colour e) else 0 := by
  have h4 := fun c => hp c 4 (by decide)
  have h5 := fun c => hp c 5 (by decide)
  have h6 := fun c => hp c 6 (by decide)
  have h7 := fun c => hp c 7 (by decide)
  rw [D.endWeight_eq r _ hg, D.endWeight_eq r _ hg,
    D.sum_strands fun e => if D.head e = p then g (D.colour e) else 0,
    D.sum_strands fun e => if D.tail e = p then g (D.colour e) else 0]
  constructor <;> congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_
  · rw [Fin.sum_univ_eight]
    simp [pieceHead, ladderTarget, ladderLabel, h4, h5, h6, h7]
    rfl
  · rw [Fin.sum_univ_eight]
    simp [pieceTail, ladderSource, ladderLabel, h4, h5, h6, h7]
    rfl

open Classical in
/-- Inside a quadrilateral only the ladder there has ends. -/
theorem endWeight_inside (r : D.State) {g : ℕ → ℕ} (hg : g 0 = 0) (c : Fin D.numCrossings)
    {k : Fin 8} (hk : 4 ≤ k) (s : Fin 8 → Fin 8)
    (f : D.Piece → ℝ × ℝ) (hf : ∀ c' i, f (.inr (c', i)) = D.node c' (s i))
    (hf' : ∀ e, f (.inl e) = D.tail e ∨ f (.inl e) = D.head e) :
    D.endWeight r f g (D.node c k) = ∑ i, if s i = k then
      g (ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) i) else 0 := by
  rw [D.endWeight_eq r _ hg, Finset.sum_eq_zero, zero_add, Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, (D.node_injective c).eq_iff]
  · intro c' _ hc
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => hc ?_
    rw [hf] at h
    exact ((D.inner_inj hk h.symm).1).symm
  · simp
  · intro e _
    split_ifs with h1 h2
    · rcases hf' e with h | h <;> rw [h] at h2
      · exact absurd h2.symm (D.inner_ne_end c hk e).1
      · exact absurd h2.symm (D.inner_ne_end c hk e).2
    · rfl
    · rfl

open Classical in
theorem diagram_flow (g : ℕ → ℕ) (p : ℝ × ℝ) :
    (∑ e, if D.head e = p then g (D.colour e) else 0) =
      ∑ e, if D.tail e = p then g (D.colour e) else 0 := by
  by_cases h : ∃ e, D.head e = p
  · obtain ⟨e₀, rfl⟩ := h
    obtain ⟨e₁, h₁, hu⟩ := D.existsUnique_next e₀
    rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₁, if_pos rfl, if_pos h₁,
      D.colour_next e₀ e₁ h₁]
    · exact fun e _ he => if_neg fun h => he (hu e h)
    · simp
    · exact fun e _ he => if_neg fun h =>
        he ((D.existsUnique_prev e₁).unique (h.trans h₁.symm) h₁.symm)
    · simp
  · simp only [not_exists] at h
    rw [Finset.sum_eq_zero fun e _ => if_neg (h e), Finset.sum_eq_zero fun e _ => if_neg ?_]
    intro he
    obtain ⟨e', he', -⟩ := D.existsUnique_prev e
    exact h e' (he'.trans he)

/-- What ends at a point starts there, and the number of segments at an end is two or three. -/
theorem piece_flow (r : D.State) (p : ℝ × ℝ) :
    D.endWeight r D.pieceHead id p = D.endWeight r D.pieceTail id p ∧
      (D.endWeight r D.pieceHead (fun n => min n 1) p +
        D.endWeight r D.pieceTail (fun n => min n 1) p ∈ ({0, 2, 3} : Finset ℕ)) := by
  by_cases h : ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p
  · obtain ⟨c, k, hk, rfl⟩ := h
    have ha := D.leftColour_pos c
    have hb := D.rightColour_pos c
    have h1 := D.rung_le r c
    have h2 := D.le_rung r c
    constructor <;>
      rw [D.endWeight_inside r (by simp) c hk ladderTarget D.pieceHead (fun _ _ => rfl)
          (fun _ => .inr rfl),
        D.endWeight_inside r (by simp) c hk ladderSource D.pieceTail (fun _ _ => rfl)
          (fun _ => .inl rfl)] <;>
      simp only [Fin.sum_univ_eight] <;> fin_cases k <;>
      first
        | exact absurd hk (by decide)
        | (simp [ladderTarget, ladderSource, ladderLabel] <;> omega)
  · simp only [not_exists, not_and] at h
    rw [(D.endWeight_outside r (g := id) rfl h).1, (D.endWeight_outside r (g := id) rfl h).2,
      (D.endWeight_outside r (g := fun n => min n 1) rfl h).1,
      (D.endWeight_outside r (g := fun n => min n 1) rfl h).2]
    refine ⟨D.diagram_flow id p, ?_⟩
    rw [← D.diagram_flow (fun n => min n 1) p]
    classical
    by_cases he : ∃ e, D.head e = p
    · obtain ⟨e₀, rfl⟩ := he
      rw [Finset.sum_eq_single e₀]
      · have := D.colour_pos e₀
        simp [Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 this.ne')]
      · exact fun e _ hne => if_neg fun hh => hne (by
          obtain ⟨e₁, h₁, -⟩ := D.existsUnique_next e₀
          exact (D.existsUnique_prev e₁).unique (hh.trans h₁.symm) h₁.symm)
      · simp
    · simp only [not_exists] at he
      rw [Finset.sum_eq_zero fun e _ => if_neg (he e)]
      simp

end Facts

/-- The web of a choice of resolutions: the segments in no crossing keep their colours, and each
crossing is replaced inside its quadrilateral by the ladder with lower rung `max (0, b - a) + r`,
rungs and uprights of thickness `0` being left out.  For two strands of colour `1` the choice `0`
gives the oriented smoothing and `1` the web with a middle edge of thickness `2`.

See more: khovanov-rozansky-matrix-factorizations-i p.104
See more: Murakami, Ohtsuki, Yamada, Homfly polynomial via an invariant of colored plane graphs, §5
Convention: with both strands pointing up the lower rung runs from right to left and the upper one from left to right; segments are numbered by the diagram. -/
noncomputable def resolution (r : D.State) : PlaneWeb where
  numEdges := (D.present r).card
  tail i := D.pieceTail (D.pieceAt r i)
  head i := D.pieceHead (D.pieceAt r i)
  thickness i := D.pieceThickness r (D.pieceAt r i)
  thickness_pos i := Nat.pos_of_ne_zero (D.pieceThickness_pieceAt r i)
  tail_ne_head i := D.pieceTail_ne_pieceHead _
  meet i j h := D.piece_meet r (fun e => h (D.pieceAt_injective r e))
    (D.pieceThickness_pieceAt r i) (D.pieceThickness_pieceAt r j)
  flow p := by
    classical
    have e : ∀ f : D.Piece → ℝ × ℝ,
        ∑ i ∈ Finset.univ.filter (fun i => f (D.pieceAt r i) = p),
          D.pieceThickness r (D.pieceAt r i) = D.endWeight r f id p := by
      intro f
      rw [Finset.sum_filter,
        D.sum_pieceAt r fun x => if f x = p then D.pieceThickness r x else 0]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
    convert (e D.pieceHead).trans ((D.piece_flow r p).1.trans (e D.pieceTail).symm) using 2
  degree p hp := by
    classical
    have e : ∀ f : D.Piece → ℝ × ℝ,
        (∑ i, if f (D.pieceAt r i) = p then 1 else 0) =
          D.endWeight r f (fun n => min n 1) p := by
      intro f
      rw [D.sum_pieceAt r fun x => if f x = p then 1 else 0]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : D.pieceThickness r x = 0
      · simp [h]
      · simp [h, Nat.min_eq_right (Nat.one_le_iff_ne_zero.2 h)]
    have hc : (Finset.univ.filter fun i =>
        D.pieceTail (D.pieceAt r i) = p ∨ D.pieceHead (D.pieceAt r i) = p).card =
        D.endWeight r D.pieceHead (fun n => min n 1) p +
          D.endWeight r D.pieceTail (fun n => min n 1) p := by
      rw [← e, ← e, ← Finset.sum_add_distrib, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := D.pieceTail_ne_pieceHead (D.pieceAt r i)
      split_ifs <;> simp_all
    have hne : (Finset.univ.filter fun i =>
        D.pieceTail (D.pieceAt r i) = p ∨ D.pieceHead (D.pieceAt r i) = p).card ≠ 0 := by
      rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩ <;> refine Finset.card_ne_zero.2 ⟨i, ?_⟩ <;> simp [hi]
    have hm := (D.piece_flow r p).2
    rw [← hc] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    convert hm.resolve_left hne using 3

end DrawnDiagram

end GlFoam
