/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.RibbonSurgery.Defs
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension

/-!
# The pieces of a matched system of cut bands

The closed bands and the rectangles of a matched system of bands cut along a wall
(`Skein.IsMatchedCutBandSystem`) form a system of pieces (`Skein.RibbonSurgery.IsPieceSystem`).
The two ends of a closed band are mated to each other, an end of a rectangle over the wall is
mated to the other end at the same segment, and the ends on the boundary have no mates.  Beyond
an end over the wall a rectangle is continued by the rectangle at the other end, read from that
end: the two fit smoothly, being the two halves of the collar of the segment.

## Main definitions

* `Skein.IsEndMatching W A π`: the map `π` sends every end over the wall of the rectangles `A k`
  to the other end at the same segment, with a collar.
* `Skein.gluePiece c A π`, `Skein.glueMate W A π`: the pieces and the mating of their ends.

## Main statements

* `Skein.IsMatchedCutBandSystem.exists_isEndMatching`: the ends over the wall of a matched
  system of cut bands have a matching.
* `Skein.IsMatchedCutBandSystem.isPieceSystem`: the pieces of a matched system of cut bands
  form a system of pieces, of length `1` and margin `1 / 8`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KRel RibbonSurgery

/-! ### The pieces and their mating -/

section Defs

variable {S : Type*} {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {A : Fin m → ℝ × ℝ → S × ℝ} {π : Fin m × Bool → Fin m × Bool}

/-- The pieces of a system of closed bands `c i` and rectangles `A k` whose ends are matched by
`π`: the closed bands, and the rectangles, each continued beyond its two ends by the rectangles
at the matched ends, read from these ends. -/
def gluePiece (c : Fin n → ℝ × ℝ → S × ℝ) (A : Fin m → ℝ × ℝ → S × ℝ)
    (π : Fin m × Bool → Fin m × Bool) : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ :=
  Sum.elim c fun k q =>
    if q.1 < 0 then A (π (k, false)).1 (fromEnd (π (k, false)).2 (-q.1), q.2)
    else if 1 < q.1 then A (π (k, true)).1 (fromEnd (π (k, true)).2 (q.1 - 1), q.2)
    else A k q

open scoped Classical in
/-- The mating of the ends of the pieces `Skein.gluePiece c A π`: the two ends of a closed band
are mated to each other, an end of a rectangle whose middle lies over the wall `W` is mated to
its image under `π`, and the other ends of the rectangles have no mates. -/
def glueMate (W : Set S) (A : Fin m → ℝ × ℝ → S × ℝ) (π : Fin m × Bool → Fin m × Bool) :
    (Fin n ⊕ Fin m) × Bool → Option ((Fin n ⊕ Fin m) × Bool)
  | (Sum.inl i, β) => some (Sum.inl i, !β)
  | (Sum.inr k, e) =>
    if (A k (fromEnd e 0, 0)).1 ∈ W then some (Sum.inr (π (k, e)).1, (π (k, e)).2) else none

@[simp]
theorem gluePiece_inl (i : Fin n) : gluePiece c A π (Sum.inl i) = c i :=
  rfl

/-- On its own length a piece of a rectangle is the rectangle. -/
theorem gluePiece_inr_of_mem (k : Fin m) {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    gluePiece c A π (Sum.inr k) q = A k q := by
  simp only [gluePiece, Sum.elim_inr]
  rw [if_neg (not_lt.2 hq.1), if_neg (not_lt.2 hq.2)]

/-- Beyond its end `e` a piece of a rectangle is the rectangle at the matched end, read from
that end. -/
theorem gluePiece_inr_fromEnd_of_neg (k : Fin m) (e : Bool) {y : ℝ} (hy : y < 0) (s : ℝ) :
    gluePiece c A π (Sum.inr k) (fromEnd e y, s) =
      A (π (k, e)).1 (fromEnd (π (k, e)).2 (-y), s) := by
  cases e
  · simp only [gluePiece, Sum.elim_inr, fromEnd_false]
    rw [if_pos hy]
  · simp only [gluePiece, Sum.elim_inr, fromEnd_true]
    rw [if_neg (by linarith), if_pos (by linarith), show 1 - y - 1 = -y by ring]

@[simp]
theorem glueMate_inl (i : Fin n) (β : Bool) :
    glueMate W A π (Sum.inl i, β) = some (Sum.inl i, !β) :=
  rfl

/-- An end of a rectangle over the wall is mated to its image under the matching. -/
theorem glueMate_inr_of_mem {k : Fin m} {e : Bool} (hx : (A k (fromEnd e 0, 0)).1 ∈ W) :
    glueMate (n := n) W A π (Sum.inr k, e) = some (Sum.inr (π (k, e)).1, (π (k, e)).2) :=
  if_pos hx

/-- An end of a rectangle off the wall has no mate. -/
theorem glueMate_inr_of_notMem {k : Fin m} {e : Bool} (hx : (A k (fromEnd e 0, 0)).1 ∉ W) :
    glueMate (n := n) W A π (Sum.inr k, e) = none :=
  if_neg hx

/-- The ends without mates are the ends of the rectangles off the wall. -/
theorem glueMate_eq_none_iff {p : Fin n ⊕ Fin m} {β : Bool} :
    glueMate W A π (p, β) = none ↔ ∃ k, p = Sum.inr k ∧ (A k (fromEnd β 0, 0)).1 ∉ W := by
  rcases p with i | k
  · simp
  · by_cases hx : (A k (fromEnd β 0, 0)).1 ∈ W
    · simp [glueMate_inr_of_mem hx, hx]
    · simp [glueMate_inr_of_notMem hx, hx]

/-- A piece of length `1` read from an end. -/
theorem endChart_one {M P : Type*} (R : P → ℝ × ℝ → M) (p : P) (β : Bool) (q : ℝ × ℝ) :
    endChart R (fun _ => 1) (p, β) q = R p (fromEnd β q.1, q.2) := by
  cases β <;> rfl

/-- The lengthwise position of an end of a piece of length `1`. -/
theorem endPos_one {P : Type*} (p : P) (β : Bool) :
    endPos (fun _ : P => (1 : ℝ)) (p, β) = fromEnd β 0 := by
  cases β <;> simp [endPos]

end Defs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {A : Fin m → ℝ × ℝ → S × ℝ}
  {π : Fin m × Bool → Fin m × Bool}

/-! ### Matchings of the ends over the wall -/

/-- The map `π` of the ends of the rectangles `A k` is a *matching over the wall* `W`: it sends
every end `x` whose middle lies over the wall to another such end and exchanges the two, and the
two rectangles are, near these ends, the two halves of one smooth collar `Q` of their common
segment, both run through at speed one, the curves `y ↦ Q (y, s)` across the segment crossing
the wall. -/
def IsEndMatching (W : Set S) (A : Fin m → ℝ × ℝ → S × ℝ) (π : Fin m × Bool → Fin m × Bool) :
    Prop :=
  ∀ x : Fin m × Bool, (A x.1 (fromEnd x.2 0, 0)).1 ∈ W →
    π x ≠ x ∧ π (π x) = x ∧ (A (π x).1 (fromEnd (π x).2 0, 0)).1 ∈ W ∧
    ∃ Q : ℝ × ℝ → S × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
        (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
        A x.1 (fromEnd x.2 t, s) = Q (-t, s) ∧ A (π x).1 (fromEnd (π x).2 t, s) = Q (t, s)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0

/-- The ends over the wall of a matched system of cut bands have a matching: an end is sent to
the other end at its segment, which is unique because at most two ends lie on one segment. -/
theorem IsMatchedCutBandSystem.exists_isEndMatching (h : IsMatchedCutBandSystem W c A) :
    ∃ π : Fin m × Bool → Fin m × Bool, IsEndMatching W A π := by
  have key : ∀ x : Fin m × Bool, ∃ y : Fin m × Bool, (A x.1 (fromEnd x.2 0, 0)).1 ∈ W →
      y ≠ x ∧ ∃ Q : ℝ × ℝ → S × ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
          (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
          A x.1 (fromEnd x.2 t, s) = Q (-t, s) ∧ A y.1 (fromEnd y.2 t, s) = Q (t, s)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0 := by
    intro x
    by_cases hx : (A x.1 (fromEnd x.2 0, 0)).1 ∈ W
    · obtain ⟨k', e', Q, hne, hQ, hAQ, hcr⟩ := h.exists_collar x.1 x.2 hx
      exact ⟨(k', e'), fun _ => ⟨hne, Q, hQ, hAQ, hcr⟩⟩
    · exact ⟨x, fun hx' => absurd hx' hx⟩
  choose π hπ using key
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- an end over the wall and its image are the same segment
  have hsame : ∀ x, (A x.1 (fromEnd x.2 0, 0)).1 ∈ W →
      A x.1 (fromEnd x.2 0, 0) = A (π x).1 (fromEnd (π x).2 0, 0) := by
    intro x hx
    obtain ⟨-, Q, -, hAQ, -⟩ := hπ x hx
    obtain ⟨h1, h2⟩ := hAQ 0 h0 0 h0'
    rw [h1, h2, neg_zero]
  refine ⟨π, fun x hx => ?_⟩
  have hx' : (A (π x).1 (fromEnd (π x).2 0, 0)).1 ∈ W := hsame x hx ▸ hx
  obtain ⟨hne, Q, hQ, hAQ, hcr⟩ := hπ x hx
  refine ⟨hne, ?_, hx', Q, hQ, hAQ, hcr⟩
  rcases h.eq_or_eq x.1 (π x).1 (π (π x)).1 x.2 (π x).2 (π (π x)).2 hx (hsame x hx)
    (hsame (π x) hx') with h1 | h1 | h1
  · exact absurd h1.symm hne
  · exact absurd h1.symm (hπ (π x) hx').1
  · exact h1.symm

/-- **The collar of a matched end.**  Near an end `x` over the wall, on both sides of it, the
piece of the rectangle of `x` and the piece of the rectangle of the matched end `π x`, read from
their ends, are the two directions of one smooth collar, whose curves across the segment cross
the wall. -/
theorem IsEndMatching.exists_collar (hπ : IsEndMatching W A π) (c : Fin n → ℝ × ℝ → S × ℝ)
    {x : Fin m × Bool} (hx : (A x.1 (fromEnd x.2 0, 0)).1 ∈ W) :
    ∃ Q : ℝ × ℝ → S × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
        (Icc (-(1 / 8) : ℝ) (1 / 8) ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ y ∈ Icc (-(1 / 8) : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
        gluePiece c A π (Sum.inr x.1) (fromEnd x.2 y, s) = Q (-y, s) ∧
        gluePiece c A π (Sum.inr (π x).1) (fromEnd (π x).2 y, s) = Q (y, s)) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0 := by
  obtain ⟨-, hinv, -, Q, hQ, hAQ, hcr⟩ := hπ x hx
  refine ⟨Q, hQ, fun y hy s hs => ?_, hcr⟩
  rcases le_or_gt 0 y with h0 | h0
  · have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨h0, hy.2.trans (by norm_num)⟩
    rw [gluePiece_inr_of_mem _ (fromEnd_mem_Icc _ hy1),
      gluePiece_inr_of_mem _ (fromEnd_mem_Icc _ hy1)]
    exact hAQ y ⟨h0, hy.2⟩ s hs
  · have h1 := hAQ (-y) ⟨by linarith, by linarith [hy.1]⟩ s hs
    rw [neg_neg] at h1
    rw [gluePiece_inr_fromEnd_of_neg _ _ h0, gluePiece_inr_fromEnd_of_neg _ _ h0]
    refine ⟨h1.2, ?_⟩
    rw [show π ((π x).1, (π x).2) = x from hinv]
    exact h1.1

/-! ### Points of the rectangles of a system of cut bands -/

namespace IsCutBandSystem

/-- The end segments of the rectangles of a system of cut bands are vertical. -/
theorem fst_fromEnd_zero (hc : IsCutBandSystem W c A) (k : Fin m) (e : Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (A k (fromEnd e 0, s)).1 = (A k (fromEnd e 0, 0)).1 :=
  hc.vertical k _ (by cases e <;> simp) s hs

/-- A point over the wall of a rectangle of a system of cut bands lies on an end whose middle
lies over the wall. -/
theorem exists_fromEnd_of_mem_wall (hc : IsCutBandSystem W c A) {k : Fin m} {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hw : (A k p).1 ∈ W) :
    ∃ e, p.1 = fromEnd e 0 ∧ (A k (fromEnd e 0, 0)).1 ∈ W := by
  have key : ∀ e, p.1 = fromEnd e 0 → (A k (fromEnd e 0, 0)).1 ∈ W := fun e he => by
    rw [← hc.fst_fromEnd_zero k e hp.2, ← he]
    exact hw
  rcases (hc.mem_iff k p hp).1 (Or.inr hw) with h0 | h1
  · exact ⟨false, h0, key false h0⟩
  · have h1' : p.1 = fromEnd true 0 := by simpa using h1
    exact ⟨true, h1', key true h1'⟩

/-- A point of a rectangle of a system of cut bands is a boundary point exactly when it lies on
an end whose middle does not lie over the wall. -/
theorem mem_boundary_iff_exists_fromEnd (hc : IsCutBandSystem W c A)
    (hW : IsWallCurve (𝓡∂ 2) W) {k : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    A k p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      ∃ e, (A k (fromEnd e 0, 0)).1 ∉ W ∧ p.1 = fromEnd e 0 := by
  rw [TangleStack.mem_boundary_prod_real_iff]
  have hv : ∀ e, p.1 = fromEnd e 0 → (A k (fromEnd e 0, 0)).1 = (A k p).1 := fun e he => by
    rw [← hc.fst_fromEnd_zero k e hp.2, ← he]
  constructor
  · intro hbd
    have hnw : (A k p).1 ∉ W := fun hw => disjoint_left.1 hW.disjoint_boundary hw hbd
    rcases (hc.mem_iff k p hp).1 (Or.inl hbd) with h0 | h1
    · exact ⟨false, by rwa [hv false h0], h0⟩
    · have h1' : p.1 = fromEnd true 0 := by simpa using h1
      exact ⟨true, by rwa [hv true h1'], h1'⟩
  · rintro ⟨e, hnw, he⟩
    have h01 : p.1 = 0 ∨ p.1 = 1 := by
      cases e
      · exact Or.inl he
      · exact Or.inr (by simpa using he)
    rcases (hc.mem_iff k p hp).2 h01 with hbd | hw
    · exact hbd
    · exact absurd (by rwa [hv e he]) hnw

end IsCutBandSystem

/-! ### The system of pieces -/

namespace IsMatchedCutBandSystem

/-- Two points of the rectangles of a matched system of cut bands coincide only if they are the
same point of one rectangle, or lie on two mated ends; they have the same transversal
variable. -/
theorem glueMate_of_eq (h : IsMatchedCutBandSystem W c A) (hπ : IsEndMatching W A π)
    {k k' : Fin m} {p p' : ℝ × ℝ} (hp : p ∈ bandRect) (hp' : p' ∈ bandRect)
    (he : A k p = A k' p') :
    p.2 = p'.2 ∧ ((k = k' ∧ p.1 = p'.1) ∨ ∃ β γ,
      glueMate (n := n) W A π (Sum.inr k, β) = some (Sum.inr k', γ) ∧
        p.1 = fromEnd β 0 ∧ p'.1 = fromEnd γ 0) := by
  have hc := h.isCutBandSystem
  rcases hc.eq_of_eq k k' p hp p' hp' he with ⟨rfl, rfl⟩ | ⟨hw, h2, hs⟩
  · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨h2, ?_⟩
  obtain ⟨β, hβ, hwβ⟩ := hc.exists_fromEnd_of_mem_wall hp hw
  obtain ⟨γ, hγ, hwγ⟩ := hc.exists_fromEnd_of_mem_wall hp' (he ▸ hw)
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : A k (fromEnd β 0, 0) = A k' (fromEnd γ 0, 0) := by
    rw [← hβ, ← hγ]
    exact hs 0 h0'
  by_cases hxy : (k, β) = (k', γ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact Or.inl ⟨rfl, hβ.trans hγ.symm⟩
  · right
    refine ⟨β, γ, ?_, hβ, hγ⟩
    rw [glueMate_inr_of_mem hwβ]
    obtain ⟨hne, -, -, Q, -, hAQ, -⟩ := hπ (k, β) hwβ
    obtain ⟨h1, h2'⟩ := hAQ 0 ⟨le_rfl, by norm_num⟩ 0 h0'
    have hπmid : A k (fromEnd β 0, 0) = A (π (k, β)).1 (fromEnd (π (k, β)).2 0, 0) := by
      rw [h1, h2', neg_zero]
    rcases h.eq_or_eq k' k (π (k, β)).1 γ β (π (k, β)).2 hwγ hmid.symm hπmid with h3 | h3 | h3
    · exact absurd h3.symm hxy
    · exact absurd h3.symm hne
    · obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      rw [← h4, ← h5]

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Off the boundary the pieces of the rectangles of a matched system of cut bands extend
smoothly beyond their long edges: at the points off the ends the rectangles do, and at an end
over the wall the collar of the segment does. -/
theorem exists_extension_gluePiece (h : IsMatchedCutBandSystem W c A)
    (hπ : IsEndMatching W A π) (k : Fin m) {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hb : A k (x, t) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → S × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ R' O ∧
      ∀ q ∈ O, |q.2| ≤ 1 → gluePiece c A π (Sum.inr k) q = R' q := by
  have hc := h.isCutBandSystem
  have hint : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (A k (x, t)) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb
  -- it is enough to extend a map which is the piece near the point
  have key : ∀ (f : ℝ × ℝ → S × ℝ) (δ : ℝ), 0 < δ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f
        (Icc (x - δ) (x + δ) ×ˢ Icc (-1) 1) →
      (∀ q : ℝ × ℝ, q.1 ∈ Icc (x - δ) (x + δ) → q.2 ∈ Icc (-1 : ℝ) 1 →
        gluePiece c A π (Sum.inr k) q = f q) →
      ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → S × ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ R' O ∧
        ∀ q ∈ O, |q.2| ≤ 1 → gluePiece c A π (Sum.inr k) q = R' q := by
    intro f δ hδ hf hfe
    have hxδ : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
    have hfx : f (x, t) = A k (x, t) := by
      rw [← hfe (x, t) ⟨hxδ.1.le, hxδ.2.le⟩ ht, gluePiece_inr_of_mem k hx]
    obtain ⟨O, hO, R', hR', hfR⟩ :=
      exists_extension_of_contMDiffOn_rect hf hxδ ht (hfx ▸ hint)
    refine ⟨O ∩ {q : ℝ × ℝ | q.1 ∈ Ioo (x - δ) (x + δ)}, Filter.inter_mem hO ?_, R',
      hR'.mono inter_subset_left, fun q hq hq2 => ?_⟩
    · exact (isOpen_Ioo.preimage continuous_fst).mem_nhds hxδ
    · rw [hfe q ⟨hq.2.1.le, hq.2.2.le⟩ (abs_le.1 hq2)]
      exact hfR q hq.1 hq2
  by_cases hx01 : x = 0 ∨ x = 1
  · -- an end, which lies over the wall: the collar
    obtain ⟨e, rfl⟩ : ∃ e, x = fromEnd e 0 := by
      rcases hx01 with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, by simpa using h1⟩
    have hw : (A k (fromEnd e 0, 0)).1 ∈ W := by
      rcases (hc.mem_iff k (fromEnd e 0, t) ⟨hx, ht⟩).2 hx01 with hbd | hw
      · exact absurd (TangleStack.mem_boundary_prod_real_iff.2 hbd) hb
      · rwa [← hc.fst_fromEnd_zero k e ht]
    obtain ⟨Q, hQ, hQe, -⟩ := hπ.exists_collar c (x := (k, e)) hw
    have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (-fromEnd e q.1, q.2)) := by
      cases e
      · simp only [fromEnd_false]
        fun_prop
      · simp only [fromEnd_true]
        fun_prop
    have hmem : ∀ y ∈ Icc (fromEnd e 0 - 1 / 8) (fromEnd e 0 + 1 / 8),
        fromEnd e y ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := by
      intro y hy
      cases e
      · simp only [fromEnd_false] at hy ⊢
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · simp only [fromEnd_true] at hy ⊢
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine key (fun q => Q (-fromEnd e q.1, q.2)) (1 / 8) (by norm_num)
      (hQ.comp hg.contMDiff.contMDiffOn fun q hq => ⟨?_, hq.2⟩) fun q hq1 hq2 => ?_
    · have := hmem q.1 hq.1
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · have h1 := (hQe (fromEnd e q.1) (hmem q.1 hq1) q.2 hq2).1
      rwa [fromEnd_fromEnd] at h1
  · -- a point off the ends: the rectangle
    push Not at hx01
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx01.1)
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hx01.2
    obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ 0 ≤ x - δ ∧ x + δ ≤ 1 :=
      ⟨min x (1 - x), lt_min hx0 (by linarith), by linarith [min_le_left x (1 - x)],
        by linarith [min_le_right x (1 - x)]⟩
    refine key (A k) δ hδ ((hc.contMDiffOn k).mono fun q hq => ⟨⟨?_, ?_⟩, hq.2⟩)
      fun q hq1 _ => gluePiece_inr_of_mem k ⟨?_, ?_⟩
    · exact hδ0.trans hq.1.1
    · exact hq.1.2.trans hδ1
    · exact hδ0.trans hq1.1
    · exact hq1.2.trans hδ1

/-- **The pieces of a matched system of cut bands.**  The closed bands and the rectangles of a
matched system of bands cut along a wall, the rectangles continued beyond their ends over the
wall by the rectangles at the matched ends, form a system of pieces of length `1` with the
margin `1 / 8`: the two ends of a closed band are mated to each other, the ends of the
rectangles over the wall are mated by the matching, and the ends on the boundary have no
mates. -/
theorem isPieceSystem (h : IsMatchedCutBandSystem W c A) (hW : IsWallCurve (𝓡∂ 2) W)
    (hπ : IsEndMatching W A π) :
    IsPieceSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (gluePiece c A π) (fun _ => 1) (glueMate W A π)
      (1 / 8) where
  rho_pos := by norm_num
  rho_lt := fun _ => by norm_num
  mate_ne := by
    rintro ⟨i | k, β⟩ e' he
    · rw [glueMate_inl, Option.some.injEq] at he
      subst he
      simp
    · by_cases hx : (A k (fromEnd β 0, 0)).1 ∈ W
      · rw [glueMate_inr_of_mem hx, Option.some.injEq] at he
        subst he
        intro heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact (hπ (k, β) hx).1 (Prod.ext (Sum.inr_injective h1) h2)
      · rw [glueMate_inr_of_notMem hx] at he
        exact absurd he (by simp)
  mate_symm := by
    rintro ⟨i | k, β⟩ e' he
    · rw [glueMate_inl, Option.some.injEq] at he
      subst he
      simp
    · by_cases hx : (A k (fromEnd β 0, 0)).1 ∈ W
      · rw [glueMate_inr_of_mem hx, Option.some.injEq] at he
        subst he
        obtain ⟨-, hinv, hx', -⟩ := hπ (k, β) hx
        rw [glueMate_inr_of_mem hx', show π ((π (k, β)).1, (π (k, β)).2) = (k, β) from hinv]
      · rw [glueMate_inr_of_notMem hx] at he
        exact absurd he (by simp)
  contMDiffOn := by
    rintro (i | k)
    · exact (h.isCutBandSystem.isBandFamily.1 i).contMDiffOn
    · exact (h.isCutBandSystem.contMDiffOn k).congr fun q hq => gluePiece_inr_of_mem k hq.1
  contMDiffOn_endChart := by
    rintro ⟨i | k, β⟩ e' he
    · have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (fromEnd β q.1, q.2)) := by
        cases β
        · simp only [fromEnd_false]
          fun_prop
        · simp only [fromEnd_true]
          fun_prop
      exact ((h.isCutBandSystem.isBandFamily.1 i).comp hg.contMDiff).contMDiffOn.congr
        fun q _ => endChart_one _ _ _ _
    · by_cases hx : (A k (fromEnd β 0, 0)).1 ∈ W
      · obtain ⟨Q, hQ, hQe, -⟩ := hπ.exists_collar c (x := (k, β)) hx
        have hg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (-q.1, q.2)) := by fun_prop
        refine (hQ.comp hg.contMDiff.contMDiffOn fun q hq => ⟨⟨?_, ?_⟩, hq.2⟩).congr
          fun q hq => ?_
        · linarith [hq.1.2]
        · linarith [hq.1.1]
        · rw [endChart_one]
          exact (hQe q.1 ⟨hq.1.1.le, hq.1.2.le⟩ q.2 hq.2).1
      · rw [glueMate_inr_of_notMem hx] at he
        exact absurd he (by simp)
  join := by
    rintro ⟨i | k, β⟩ e' he x t hx ht
    · rw [glueMate_inl, Option.some.injEq] at he
      subst he
      rw [endChart_one, endChart_one]
      have hper := h.isCutBandSystem.isBandFamily.2.1 i
      cases β
      · simp only [gluePiece_inl, Bool.not_false, fromEnd_true, fromEnd_false]
        rw [← hper (-x) t, show -x + 1 = 1 - x by ring]
      · simp only [gluePiece_inl, Bool.not_true, fromEnd_true, fromEnd_false]
        rw [← hper x t, show x + 1 = 1 - -x by ring]
    · by_cases hx' : (A k (fromEnd β 0, 0)).1 ∈ W
      · rw [glueMate_inr_of_mem hx', Option.some.injEq] at he
        subst he
        obtain ⟨Q, -, hQe, -⟩ := hπ.exists_collar c (x := (k, β)) hx'
        have hx8 := abs_lt.1 hx
        rw [endChart_one, endChart_one, (hQe x ⟨hx8.1.le, hx8.2.le⟩ t (abs_le.1 ht)).2,
          (hQe (-x) ⟨by linarith, by linarith⟩ t (abs_le.1 ht)).1, neg_neg]
      · rw [glueMate_inr_of_notMem hx'] at he
        exact absurd he (by simp)
  injective_mfderivWithin := by
    rintro (i | k) z hz
    · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) z :=
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn
          z hz
      rw [gluePiece_inl, mfderivWithin_eq_mfderiv hu
        ((h.isCutBandSystem.isBandFamily.1 i).mdifferentiableAt (by simp))]
      exact h.isCutBandSystem.isBandFamily.2.2.1 i z.1 z.2 (abs_le.2 hz.2)
    · rw [mfderivWithin_congr (f := A k) (f₁ := gluePiece c A π (Sum.inr k))
        (fun q hq => gluePiece_inr_of_mem k hq.1) (gluePiece_inr_of_mem k hz.1)]
      exact h.isCutBandSystem.injective_mfderivWithin k z hz
  inj := by
    rintro (i | k) (i' | k') x y t t' hx hy ht ht' he
    · simp only [gluePiece_inl] at he
      obtain ⟨rfl, rfl, z, hz⟩ := h.isCutBandSystem.isBandFamily.2.2.2.1 i i' x t y t'
        (abs_le.2 ht) (abs_le.2 ht') he
      refine ⟨rfl, ?_⟩
      have hz1 : z ≤ 1 := by
        have : (z : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
        exact_mod_cast this
      have hz2 : -1 ≤ z := by
        have : (-1 : ℝ) ≤ z := by linarith [hx.2, hy.1]
        exact_mod_cast this
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      · push_cast at hz
        have hx1 : x = 1 := by linarith [hx.2, hy.1]
        have hy0 : y = 0 := by linarith [hx.2, hy.1]
        exact Or.inr ⟨true, false, rfl, by simp [endPos, hx1], by simp [endPos, hy0]⟩
      · exact Or.inl ⟨rfl, by simpa using hz.symm⟩
      · push_cast at hz
        have hx0 : x = 0 := by linarith [hx.1, hy.2]
        have hy1 : y = 1 := by linarith [hx.1, hy.2]
        exact Or.inr ⟨false, true, rfl, by simp [endPos, hx0], by simp [endPos, hy1]⟩
    · rw [gluePiece_inl, gluePiece_inr_of_mem k' hy] at he
      exact (disjoint_left.1 h.isCutBandSystem.disjoint ⟨i, x, t, abs_le.2 ht, rfl⟩
        (mem_iUnion.2 ⟨k', (y, t'), ⟨hy, ht'⟩, he.symm⟩)).elim
    · rw [gluePiece_inl, gluePiece_inr_of_mem k hx] at he
      exact (disjoint_left.1 h.isCutBandSystem.disjoint ⟨i', y, t', abs_le.2 ht', rfl⟩
        (mem_iUnion.2 ⟨k, (x, t), ⟨hx, ht⟩, he⟩)).elim
    · rw [gluePiece_inr_of_mem k hx, gluePiece_inr_of_mem k' hy] at he
      obtain ⟨h1, h2⟩ := h.glueMate_of_eq (n := n) hπ (p := (x, t)) (p' := (y, t')) ⟨hx, ht⟩
        ⟨hy, ht'⟩ he
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨rfl, h3⟩ | ⟨β, γ, h3, h4, h5⟩
      · exact Or.inl ⟨rfl, h3⟩
      · exact Or.inr ⟨β, γ, h3, by rw [endPos_one]; exact h4, by rw [endPos_one]; exact h5⟩
  mem_boundary_iff := by
    rintro (i | k) x hx t ht
    · constructor
      · intro hb
        exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (h.isCutBandSystem.isBandFamily.2.2.2.2 i x t (abs_le.2 ht)))
      · rintro ⟨β, hβ, -⟩
        exact absurd hβ (by simp)
    · rw [gluePiece_inr_of_mem k hx, h.isCutBandSystem.mem_boundary_iff_exists_fromEnd hW
        ⟨hx, ht⟩]
      refine exists_congr fun β => and_congr ?_ (by rw [endPos_one])
      rw [glueMate_eq_none_iff]
      simp
  exists_extension := by
    rintro (i | k) x hx t ht hb
    · exact ⟨univ, Filter.univ_mem, c i, (h.isCutBandSystem.isBandFamily.1 i).contMDiffOn,
        fun q _ _ => rfl⟩
    · rw [gluePiece_inr_of_mem k hx] at hb
      exact h.exists_extension_gluePiece hπ k hx ht hb

end IsMatchedCutBandSystem

end Skein
