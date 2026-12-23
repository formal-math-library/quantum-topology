import Canon.Lemmas.Links5.Proofs.SliceWord.Calm
import Canon.Lemmas.Links5.Proofs.SliceWord.CouponPiece
import Canon.Lemmas.Links5.Proofs.SliceWord.Events

/-!
# The slices of a polygonal ribbon graph in general position

## Main statements

* `Links5.SliceWord.reads_of_isEvent`: a slab of the figure of a layout where one thing happens
  reads as a word.
-/

noncomputable section

open CategoryTheory Set

namespace Links5.SliceWord

universe u v

open Canon Canon.Skein.RibbonLevel Published5 Autonomous.WordCat
open RibbonGraphB (unitSquare)

section Chart

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
  (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L) (hC : IsStrandChart L C strand)
include hL hreg hG hC

/-- The strands through a vertex or coupon are those of the segments that end there. -/
theorem mem_through_iff {a : S.EventNode} {i : Fin C.size} :
    i ∈ through C (L.height a) (L.pos (Shape.eventNode a) 0) ↔
      ∃ k b, strand k = i ∧ S.node k b = Shape.eventNode a := by
  have hs := hL.hasSlopes hreg
  constructor
  · rintro ⟨hi, hx⟩
    obtain ⟨k, rfl, hk⟩ := hC.exists_segment i _ hi
    rcases crossing_or_node hk with ⟨l, rfl⟩ | ⟨b, hb⟩
    · refine absurd ?_ ((hG.event a).2 l)
      change L.point l.1 _ 0 = _
      rw [hC.place _ _ hk, hx]
    · refine ⟨k, b, rfl, eq_of_pos hL hreg hG (hb.trans (L.height_eq a)) ?_⟩
      rw [← hx, ← hb, hC.place_node hs]
  · rintro ⟨k, b, rfl, hk⟩
    have hp := hC.place_node hs (k := k) (b := b)
    rw [hk, ← L.height_eq] at hp
    refine ⟨hC.toIsRead.mem_strand ⟨?_, hs k⟩, by rw [hp]⟩
    rw [L.height_eq, ← hk]
    cases b <;> simp

/-- A segment that goes upwards from a vertex where no other one arrives from below begins a
strand. -/
theorem lo_strand_eq {k : Fin S.numSegments} {a : S.EventNode}
    (hk : L.lowNode k = Shape.eventNode a) (h : ∀ k', L.highNode k' ≠ Shape.eventNode a) :
    C.lo (strand k) = L.height a := by
  have hs := hL.hasSlopes hreg
  have hlow := congrArg (fun n => L.pos n 1) hk
  dsimp only at hlow
  rw [← L.height_eq] at hlow
  refine ((hC.lo_le k).trans_eq hlow).eq_of_not_lt fun hlt => ?_
  have hhi := (L.pos_lowNode_lt_highNode (hs k)).le.trans (hC.le_hi k)
  obtain ⟨k', hk', h₁, h₂⟩ := hC.exists_down hs (i := strand k) ⟨hlt, hlow.symm.trans_le hhi⟩
  have hp : C.place (strand k) (L.height a) = L.pos (Shape.eventNode a) := by
    have := hC.place_node hs (k := k) (b := decide (L.dir k 1 < 0))
    rwa [show S.node k (decide (L.dir k 1 < 0)) = _ from hk, ← L.height_eq] at this
  rcases h₂.lt_or_eq with h₂ | h₂
  · have hcr := (L.crossing_iff (hs k')).2 ⟨h₁, h₂⟩
    refine (hG.event a).2 ⟨k', hcr⟩ ?_
    change L.point k' _ 0 = _
    rw [hC.place _ _ (L.reaches_of_crossing ⟨k', hcr⟩), hk', hp]
  · refine h k' (eq_of_pos hL hreg hG (h₂.symm.trans (L.height_eq a)) ?_)
    have := hC.place_node hs (k := k') (b := decide (0 < L.dir k' 1))
    rw [show S.node k' (decide (0 < L.dir k' 1)) = L.highNode k' from rfl, ← h₂, hk', hp] at this
    rw [this]

/-- A segment that arrives from below at a vertex where no other one goes on upwards finishes a
strand. -/
theorem hi_strand_eq {k : Fin S.numSegments} {a : S.EventNode}
    (hk : L.highNode k = Shape.eventNode a) (h : ∀ k', L.lowNode k' ≠ Shape.eventNode a) :
    C.hi (strand k) = L.height a := by
  have hs := hL.hasSlopes hreg
  have hlow := congrArg (fun n => L.pos n 1) hk
  dsimp only at hlow
  rw [← L.height_eq] at hlow
  refine (hlow.symm.trans_le (hC.le_hi k)).eq_of_not_lt' fun hlt => ?_
  have hlo := (hC.lo_le k).trans (L.pos_lowNode_lt_highNode (hs k)).le
  obtain ⟨k', hk', h₁, h₂⟩ := hC.exists_up hs (i := strand k) ⟨hlo.trans_eq hlow, hlt⟩
  have hp : C.place (strand k) (L.height a) = L.pos (Shape.eventNode a) := by
    have := hC.place_node hs (k := k) (b := decide (0 < L.dir k 1))
    rwa [show S.node k (decide (0 < L.dir k 1)) = _ from hk, ← L.height_eq] at this
  rcases h₁.lt_or_eq with h₁ | h₁
  · have hcr := (L.crossing_iff (hs k')).2 ⟨h₁, h₂⟩
    refine (hG.event a).2 ⟨k', hcr⟩ ?_
    change L.point k' _ 0 = _
    rw [hC.place _ _ (L.reaches_of_crossing ⟨k', hcr⟩), hk', hp]
  · refine h k' (eq_of_pos hL hreg hG (h₁.trans (L.height_eq a)) ?_)
    have := hC.place_node hs (k := k') (b := decide (L.dir k' 1 < 0))
    rw [show S.node k' (decide (L.dir k' 1 < 0)) = L.lowNode k' from rfl, h₁, hk', hp] at this
    rw [this]

end Chart

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S : Shape V (CouponColour V)} {L : Layout S}
  {κ : Fin S.numCoupons → unitSquare → ℝ × ℝ × ℝ} {ε : ℝ} {C : Chart V}
  {strand : Fin S.numSegments → Fin C.size}
  (hL : L.IsAdmissible) (hreg : L.IsRegular) (hG : IsGeneral L) (hC : IsStrandChart L C strand)
  (hκ : IsThickening L κ ε)
  (hup : ∀ c, IsUprightSquare (κ c) (L.coupon c 1 - ε) (L.coupon c 1 + ε)) {s e t : ℝ}
  (hS : IsSlab C s e t) (hε : ∀ b, L.coupon b 1 ≠ e → ∀ y ∈ Icc s t, ε < |y - L.coupon b 1|)
include hL hreg hG hC hκ hup hS hε

/-- A slab with one vertex reads as a word. -/
theorem reads_of_vertex {v : Fin S.numVertices} (he : L.height (.inl v) = e) :
    Reads L κ ε C s t := by
  subst he
  have hs := hL.hasSlopes hreg
  have hc : ∀ b, L.coupon b 1 ≠ L.height (.inl v) := fun b h =>
    Sum.inr_ne_inl (hreg (a₁ := .inr b) h)
  have hN := isPiece_height hL hreg hG hC (.inl v)
  have hmem : through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0) =
      {strand (S.segmentAt v true), strand (S.segmentAt v false)} := by
    ext i
    rw [mem_through_iff hL hreg hG hC]
    constructor
    · rintro ⟨k, b, rfl, hk⟩
      have := S.node_eq_inl_iff.1 hk
      cases b <;> simp [← this]
    · rintro (rfl | rfl)
      exacts [⟨_, true, rfl, S.node_segmentAt v true⟩, ⟨_, false, rfl, S.node_segmentAt v false⟩]
  have hlow : ∀ k, L.lowNode k = .inl v ↔ k = S.segmentAt v true ∧ L.dir k 1 < 0 ∨
      k = S.segmentAt v false ∧ 0 < L.dir k 1 := fun k => by
    rw [L.lowNode_eq_iff (hs k), S.node_eq_inl_iff, S.node_eq_inl_iff]
    tauto
  have hhigh : ∀ k, L.highNode k = .inl v ↔ k = S.segmentAt v true ∧ 0 < L.dir k 1 ∨
      k = S.segmentAt v false ∧ L.dir k 1 < 0 := fun k => by
    rw [L.highNode_eq_iff (hs k), S.node_eq_inl_iff, S.node_eq_inl_iff]
    tauto
  have hplace : ∀ b, C.place (strand (S.segmentAt v b)) (L.height (.inl v)) =
      L.pos (Shape.eventNode (.inl v)) := fun b => by
    have := hC.place_node hs (k := S.segmentAt v b) (b := b)
    rwa [S.node_segmentAt v b] at this
  have hp := (hplace true).trans (hplace false).symm
  have hcol : S.colour (S.segmentAt v false) = S.colour (S.segmentAt v true) := S.colour_vertex v
  have hpass : ∀ k k', L.highNode k = .inl v → L.lowNode k' = .inl v →
      through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0) = {strand k, strand k'} →
      C.place (strand k) (L.height (.inl v)) = C.place (strand k') (L.height (.inl v)) →
      Reads L κ ε C s t := fun k k' hk hk' hkk' hp => by
    have h₁ : C.lo (strand k) < L.height (.inl v) := by
      have := L.pos_lowNode_lt_highNode (hs k)
      rw [hk] at this
      exact (hC.lo_le k).trans_lt this
    have h₂ : L.height (.inl v) < C.hi (strand k') := by
      have := L.pos_lowNode_lt_highNode (hs k')
      rw [hk'] at this
      exact this.trans_le (hC.le_hi k')
    have hi : strand k ∈ through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0) := by
      simp [hkk']
    have hj : strand k' ∈ through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0) := by
      simp [hkk']
    have heq : strand k = strand k' := by
      rcases hC.apart hi.1 hj.1 hp with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨c, h⟩
      · exact h
      · exact absurd h h₁.ne'
      · exact absurd h h₂.ne
      · exact absurd (by rw [← h]; exact (hC.isGraphs _).2.2 _ hi.1) (hc c)
    rw [← heq, pair_eq_singleton] at hkk'
    rw [← heq] at h₂
    refine reads_of_calm hs hC hκ hup (hS.lt.trans hS.gt) (fun i hi => ?_) (fun i hi => ?_)
      (fun y hy => ?_) fun b => hε b (hc b)
    · have h := hS.lo i hi
      have := hN.of_end i (.inl h)
      rw [hkk', mem_singleton_iff] at this
      exact h₁.ne (this ▸ h)
    · have h := hS.hi i hi
      have := hN.of_end i (.inr h)
      rw [hkk', mem_singleton_iff] at this
      exact h₂.ne' (this ▸ h)
    · by_cases hye : y = L.height (.inl v)
      · subst hye
        intro i j hi hj hij
        by_cases hi' : i ∈ through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0)
        · have hj' : j ∈ through C (L.height (.inl v)) (L.pos (Shape.eventNode (.inl v)) 0) :=
            ⟨hj, hij.symm.trans hi'.2⟩
          rw [hkk', mem_singleton_iff] at hi' hj'
          rw [hi', hj']
        · exact hN.apart i j hi' hi hj hij
      · exact hS.apart y hy hye
  rcases (hs (S.segmentAt v true)).lt_or_gt with d₀ | d₀ <;>
    rcases (hs (S.segmentAt v false)).lt_or_gt with d₁ | d₁
  · exact hpass _ _ ((hhigh _).2 (.inr ⟨rfl, d₁⟩)) ((hlow _).2 (.inl ⟨rfl, d₀⟩))
      (hmem.trans (pair_comm _ _)) hp.symm
  · have hno : ∀ k, L.highNode k ≠ .inl v := fun k hk => by
      rcases (hhigh k).1 hk with ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [h.not_gt d₀, h.not_gt d₁]
    refine reads_of_minimum hs hC hκ hup hS hN hε hc hmem
      (lo_strand_eq hL hreg hG hC ((hlow _).2 (.inl ⟨rfl, d₀⟩)) hno)
      (lo_strand_eq hL hreg hG hC ((hlow _).2 (.inr ⟨rfl, d₁⟩)) hno) hp ?_
    rw [hC.strandEnd, hC.strandEnd]
    simp [Layout.segmentEnd, hcol, d₀.not_gt, d₁]
  · have hno : ∀ k, L.lowNode k ≠ .inl v := fun k hk => by
      rcases (hlow k).1 hk with ⟨rfl, h⟩ | ⟨rfl, h⟩
      exacts [h.not_gt d₀, h.not_gt d₁]
    refine reads_of_maximum hs hC hκ hup hS hN hε hc hmem
      (hi_strand_eq hL hreg hG hC ((hhigh _).2 (.inl ⟨rfl, d₀⟩)) hno)
      (hi_strand_eq hL hreg hG hC ((hhigh _).2 (.inr ⟨rfl, d₁⟩)) hno) hp ?_
    rw [hC.strandEnd, hC.strandEnd]
    simp [Layout.segmentEnd, hcol, d₀, d₁.not_gt]
  · exact hpass _ _ ((hhigh _).2 (.inl ⟨rfl, d₀⟩)) ((hlow _).2 (.inr ⟨rfl, d₁⟩)) hmem hp

end Links5.SliceWord
