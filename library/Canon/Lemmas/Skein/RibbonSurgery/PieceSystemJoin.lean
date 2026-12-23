/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystemBase
import Canon.Lemmas.Skein.RibbonSurgery.Window

/-!
# Joining two mated pieces of a system of pieces

If an end of a piece of a system of pieces is mated with an end of a different piece, the two
pieces continue each other and form one longer piece.  This file replaces the two pieces by the
joined piece: the new system has one piece less, sweeps out the same set and has the same ends
without mates, and every old piece is a lengthwise window of a new one.  This is the inductive
step of the gluing of a system of pieces to a system of bands.

The join is made in two steps.  First some pieces are reversed (`flipPiece`, `flipMate`), so
that the two mated ends are the second end of a piece `p` and the first end of a piece `q`.
Then `q` is appended to `p` (`joinStrip`, `joinPiece`, `joinMate`): the pieces of the new system
are indexed by the pieces other than `q`.  The relation of an old system to a new one is kept
in `IsSubdivision`, which is transitive.

## Main statements

* `Skein.RibbonSurgery.IsPieceSystem.flip`: a system of pieces, some of them reversed, is a
  system of pieces.
* `Skein.RibbonSurgery.IsPieceSystem.isPieceSystem_joinPiece`: appending a piece to the piece
  which it continues gives a system of pieces.
* `Skein.RibbonSurgery.IsPieceSystem.exists_join`: two different mated pieces of a finite system
  of pieces can be joined.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

universe u

/-! ### Reversing pieces -/

section Reverse

variable {M : Type*} {P : Type*}

/-- The end of a system of pieces which becomes the end `e` when the pieces `p` with
`f p = true` are reversed. -/
def flipEnd (f : P → Bool) (e : P × Bool) : P × Bool :=
  (e.1, xor e.2 (f e.1))

/-- Exchanging the ends of some pieces twice gives back the ends. -/
theorem flipEnd_flipEnd (f : P → Bool) (e : P × Bool) : flipEnd f (flipEnd f e) = e := by
  rcases e with ⟨p, δ⟩
  cases δ <;> cases hf : f p <;> simp [flipEnd, hf]

/-- The mating of the ends of a system of pieces after the pieces `p` with `f p = true` are
reversed. -/
def flipMate (f : P → Bool) (mate : P × Bool → Option (P × Bool)) (e : P × Bool) :
    Option (P × Bool) :=
  (mate (flipEnd f e)).map (flipEnd f)

/-- The pieces of a system, those with `f p = true` reversed: `(x, t) ↦ R p (ℓ p - x, t)`. -/
def flipPiece (f : P → Bool) (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (p : P) : ℝ × ℝ → M :=
  endChart R ℓ (p, f p)

/-- The value of a piece which may be reversed. -/
theorem flipPiece_apply (f : P → Bool) (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (p : P) (x t : ℝ) :
    flipPiece f R ℓ p (x, t) = R p (if f p then ℓ p - x else x, t) := by
  cases hf : f p <;> simp [flipPiece, endChart, hf]

/-- Read from an end, the reversed pieces are the pieces read from the corresponding end. -/
theorem endChart_flipPiece (f : P → Bool) (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (e : P × Bool) :
    endChart (flipPiece f R ℓ) ℓ e = endChart R ℓ (flipEnd f e) := by
  rcases e with ⟨p, δ⟩
  funext q
  cases δ <;> cases hf : f p <;> simp [flipPiece, endChart, flipEnd, hf]

/-- The position of the end of the pieces which becomes the end `e` when pieces are reversed. -/
theorem endPos_flipEnd (f : P → Bool) (ℓ : P → ℝ) (e : P × Bool) :
    endPos ℓ (flipEnd f e) = if f e.1 then ℓ e.1 - endPos ℓ e else endPos ℓ e := by
  rcases e with ⟨p, δ⟩
  cases δ <;> cases hf : f p <;> simp [endPos, flipEnd, hf]

end Reverse

/-! ### Appending a strip to another: the combinatorics -/

section Append

variable {M : Type*} {P : Type*}

open Classical in
/-- Two strips joined: the strip `R p` where `x ≤ ℓ p`, continued by the strip `R q`. -/
def joinStrip (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (p q : P) (z : ℝ × ℝ) : M :=
  if z.1 ≤ ℓ p then R p z else R q (z.1 - ℓ p, z.2)

open Classical in
/-- The strips of a system after the strip `q` is appended to the strip `p`: the strips other
than `q`, the strip `p` being replaced by the joined strip. -/
def joinPiece (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (p q : P) (r : {r : P // r ≠ q}) : ℝ × ℝ → M :=
  if r.1 = p then joinStrip R ℓ p q else R r.1

open Classical in
/-- The lengths of the strips after the strip `q` is appended to the strip `p`. -/
def joinLen (ℓ : P → ℝ) (p q : P) (r : {r : P // r ≠ q}) : ℝ :=
  if r.1 = p then ℓ p + ℓ q else ℓ r.1

open Classical in
/-- The end of the strips which is the end `e` of the strips after `q` is appended to `p`: the
second end of the joined strip is the second end of `q`. -/
def joinEndOld (p q : P) (e : {r : P // r ≠ q} × Bool) : P × Bool :=
  if e.1.1 = p ∧ e.2 = true then (q, true) else (e.1.1, e.2)

open Classical in
/-- The end of the strips after `q` is appended to `p` which is the end `e` of the strips, for
the ends `e` other than the two joined ones. -/
def joinEndNew {p q : P} (hpq : p ≠ q) (e : P × Bool) : {r : P // r ≠ q} × Bool :=
  if h : e.1 = q then (⟨p, hpq⟩, true) else (⟨e.1, h⟩, e.2)

/-- The mating of the ends of the strips after `q` is appended to `p`. -/
def joinMate (mate : P × Bool → Option (P × Bool)) {p q : P} (hpq : p ≠ q)
    (e : {r : P // r ≠ q} × Bool) : Option ({r : P // r ≠ q} × Bool) :=
  (mate (joinEndOld p q e)).map (joinEndNew hpq)

open Classical in
/-- The strip, and the lengthwise position on it, of the point at the position `x` of the strip
`r` after `q` is appended to `p`. -/
def joinLift (ℓ : P → ℝ) (p q : P) (r : {r : P // r ≠ q}) (x : ℝ) : P × ℝ :=
  if r.1 = p then (if x ≤ ℓ p then (p, x) else (q, x - ℓ p)) else (r.1, x)

variable {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {p q : P}

/-- An end other than the two joined ones is the old end of its new end. -/
theorem joinEndOld_joinEndNew (hpq : p ≠ q) {e : P × Bool} (h1 : e ≠ (p, true))
    (h2 : e ≠ (q, false)) : joinEndOld p q (joinEndNew hpq e) = e := by
  rcases e with ⟨r, δ⟩
  by_cases hr : r = q
  · subst hr
    have hδ : δ = true := by
      cases δ
      · exact absurd rfl h2
      · rfl
    subst hδ
    simp [joinEndNew, joinEndOld]
  · have hc : ¬ (r = p ∧ δ = true) := by
      rintro ⟨rfl, rfl⟩
      exact h1 rfl
    simp [joinEndNew, joinEndOld, hr, hc]

/-- An end of the new strips is the new end of its old end. -/
theorem joinEndNew_joinEndOld (hpq : p ≠ q) (e : {r : P // r ≠ q} × Bool) :
    joinEndNew hpq (joinEndOld p q e) = e := by
  rcases e with ⟨⟨r, hr⟩, δ⟩
  by_cases hc : r = p ∧ δ = true
  · obtain ⟨rfl, rfl⟩ := hc
    simp [joinEndNew, joinEndOld]
  · simp [joinEndNew, joinEndOld, hc, hr]

/-- The old end of an end of the new strips is none of the two joined ends. -/
theorem joinEndOld_ne (hpq : p ≠ q) (e : {r : P // r ≠ q} × Bool) :
    joinEndOld p q e ≠ (p, true) ∧ joinEndOld p q e ≠ (q, false) := by
  rcases e with ⟨⟨r, hr⟩, δ⟩
  by_cases hc : r = p ∧ δ = true
  · have e1 : joinEndOld p q (⟨r, hr⟩, δ) = (q, true) := if_pos hc
    rw [e1]
    exact ⟨fun h => hpq (congrArg Prod.fst h).symm, fun h => by simp at h⟩
  · have e1 : joinEndOld p q (⟨r, hr⟩, δ) = (r, δ) := if_neg hc
    rw [e1]
    exact ⟨fun h => hc ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => hr (congrArg Prod.fst h)⟩

/-- A point of a new strip is the point of an old strip given by `joinLift`. -/
theorem joinPiece_apply (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (p q : P) (r : {r : P // r ≠ q})
    (x t : ℝ) :
    joinPiece R ℓ p q r (x, t) = R (joinLift ℓ p q r x).1 ((joinLift ℓ p q r x).2, t) := by
  by_cases h1 : r.1 = p
  · by_cases h2 : x ≤ ℓ p
    · simp [joinPiece, joinLift, joinStrip, h1, h2]
    · simp [joinPiece, joinLift, joinStrip, h1, h2]
  · simp [joinPiece, joinLift, h1]

/-- A position on a new strip is lifted to a position on the old strip. -/
theorem joinLift_mem {r : {r : P // r ≠ q}} {x : ℝ} (hx : x ∈ Icc 0 (joinLen ℓ p q r)) :
    (joinLift ℓ p q r x).2 ∈ Icc 0 (ℓ (joinLift ℓ p q r x).1) := by
  unfold joinLen at hx
  unfold joinLift
  split_ifs with h1 h2
  · exact ⟨hx.1, h2⟩
  · rw [if_pos h1] at hx
    exact ⟨by linarith [not_le.1 h2], by linarith [hx.2]⟩
  · rw [if_neg h1] at hx
    exact hx

/-- Different positions on the new strips are lifted to different positions on the old ones. -/
theorem joinLift_injective (hpq : p ≠ q) {r r' : {r : P // r ≠ q}} {x y : ℝ}
    (h : joinLift ℓ p q r x = joinLift ℓ p q r' y) : r = r' ∧ x = y := by
  unfold joinLift at h
  by_cases h1 : r.1 = p
  · rw [if_pos h1] at h
    by_cases h3 : r'.1 = p
    · rw [if_pos h3] at h
      by_cases h2 : x ≤ ℓ p
      · rw [if_pos h2] at h
        by_cases h4 : y ≤ ℓ p
        · rw [if_pos h4] at h
          exact ⟨Subtype.ext (h1.trans h3.symm), (Prod.mk.inj h).2⟩
        · rw [if_neg h4] at h
          exact absurd (Prod.mk.inj h).1 hpq
      · rw [if_neg h2] at h
        by_cases h4 : y ≤ ℓ p
        · rw [if_pos h4] at h
          exact absurd (Prod.mk.inj h).1.symm hpq
        · rw [if_neg h4] at h
          exact ⟨Subtype.ext (h1.trans h3.symm), by linarith [(Prod.mk.inj h).2]⟩
    · rw [if_neg h3] at h
      by_cases h2 : x ≤ ℓ p
      · rw [if_pos h2] at h
        exact absurd (Prod.mk.inj h).1.symm h3
      · rw [if_neg h2] at h
        exact absurd (Prod.mk.inj h).1.symm r'.2
  · rw [if_neg h1] at h
    by_cases h3 : r'.1 = p
    · rw [if_pos h3] at h
      by_cases h4 : y ≤ ℓ p
      · rw [if_pos h4] at h
        exact absurd (Prod.mk.inj h).1 h1
      · rw [if_neg h4] at h
        exact absurd (Prod.mk.inj h).1 r.2
    · rw [if_neg h3] at h
      exact ⟨Subtype.ext (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/-- A position which is lifted to the appended strip is lifted beyond its first end. -/
theorem joinLift_snd_pos {r : {r : P // r ≠ q}} {x : ℝ} (hpq : p ≠ q)
    (h : (joinLift ℓ p q r x).1 = q) : 0 < (joinLift ℓ p q r x).2 := by
  unfold joinLift at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact absurd h hpq
  · exact sub_pos.2 (not_le.1 h2)
  · exact absurd h r.2

/-- A position which is lifted to an end of the old strips other than the two joined ones is
the corresponding end of the new strips. -/
theorem joinEndNew_of_joinLift (hpq : p ≠ q) {r : {r : P // r ≠ q}} {x : ℝ} {e : P × Bool}
    (h1 : e ≠ (p, true)) (h2 : e ≠ (q, false))
    (h : joinLift ℓ p q r x = (e.1, endPos ℓ e)) :
    (joinEndNew hpq e).1 = r ∧ x = endPos (joinLen ℓ p q) (joinEndNew hpq e) := by
  rcases e with ⟨p₁, β⟩
  unfold joinLift at h
  split_ifs at h with h3 h4
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hx⟩ := h
    have hβ : β = false := by
      cases β
      · rfl
      · exact absurd rfl h1
    subst hβ
    refine ⟨?_, ?_⟩
    · simp only [joinEndNew, hpq, dite_false]
      exact Subtype.ext h3.symm
    · rw [hx]
      simp [joinEndNew, hpq, endPos]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hx⟩ := h
    have hβ : β = true := by
      cases β
      · exact absurd rfl h2
      · rfl
    subst hβ
    refine ⟨?_, ?_⟩
    · simp only [joinEndNew, dite_true]
      exact Subtype.ext h3.symm
    · have hx' : x = ℓ p + ℓ q := by
        simp only [endPos, if_true] at hx
        linarith
      rw [hx']
      simp [joinEndNew, endPos, joinLen]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hx⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [joinEndNew, r.2, dite_false]
    · rw [hx]
      simp [joinEndNew, r.2, endPos, joinLen, h3]

/-- The position of an end of the new strips is lifted to the position of its old end. -/
theorem joinLift_endPos (hp : 0 ≤ ℓ p) (hq : 0 < ℓ q) (e : {r : P // r ≠ q} × Bool) :
    joinLift ℓ p q e.1 (endPos (joinLen ℓ p q) e) =
      ((joinEndOld p q e).1, endPos ℓ (joinEndOld p q e)) := by
  rcases e with ⟨⟨r, hr⟩, δ⟩
  by_cases hrp : r = p
  · subst hrp
    cases δ
    · simp [joinLift, joinEndOld, endPos, hp]
    · have h1 : ¬ (ℓ r + ℓ q ≤ ℓ r) := by linarith
      simp [joinLift, joinEndOld, endPos, joinLen, h1]
  · simp [joinLift, joinEndOld, endPos, joinLen, hrp]

/-- Read from an end, within the margin, the new strips are the old strips read from the old
end. -/
theorem endChart_joinPiece {ρ : ℝ} (hρp : ρ < ℓ p) (hρq : ρ < ℓ q)
    (e : {r : P // r ≠ q} × Bool) {x : ℝ} (hx : x < ρ) (t : ℝ) :
    endChart (joinPiece R ℓ p q) (joinLen ℓ p q) e (x, t) =
      endChart R ℓ (joinEndOld p q e) (x, t) := by
  rcases e with ⟨⟨r, hr⟩, δ⟩
  by_cases hrp : r = p
  · subst hrp
    cases δ
    · have h1 : x ≤ ℓ r := by linarith
      simp [endChart, joinPiece, joinEndOld, joinStrip, h1]
    · have h1 : ¬ (ℓ r + ℓ q - x ≤ ℓ r) := by linarith
      have h2 : ℓ r + ℓ q - x - ℓ r = ℓ q - x := by ring
      simp [endChart, joinPiece, joinEndOld, joinStrip, joinLen, h1, h2]
  · simp [endChart, joinPiece, joinEndOld, joinLen, hrp]

end Append

/-! ### Subdivisions of systems of strips -/

section Subdivision

variable {M : Type*} {P : Type*} {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
  {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}

/-- The strips `R`, `ℓ`, `mate` *subdivide* the strips `R'`, `ℓ'`, `mate'`: the two systems
sweep out the same set; every strip of the first is a lengthwise piece, run through at speed
`±1` with the same transversals, of a strip of the second, on its whole length and, at its
mated ends, on the margin `ρ` beyond; and the ends without mates of the two systems are the
same. -/
def IsSubdivision (ρ : ℝ) (R : P → ℝ × ℝ → M) (ℓ : P → ℝ)
    (mate : P × Bool → Option (P × Bool)) {P' : Type*} (R' : P' → ℝ × ℝ → M) (ℓ' : P' → ℝ)
    (mate' : P' × Bool → Option (P' × Bool)) : Prop :=
  (⋃ p, R' p '' (Icc 0 (ℓ' p) ×ˢ Icc (-1) 1)) = (⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1)) ∧
  (∀ p, ∃ (p' : P') (x₀ w : ℝ), |w| = 1 ∧
    ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
      (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
      (0 ≤ x₀ + w * x ∨ (mate' (p', false) ≠ none ∧ -ρ < x₀ + w * x)) ∧
      (x₀ + w * x ≤ ℓ' p' ∨ (mate' (p', true) ≠ none ∧ x₀ + w * x < ℓ' p' + ρ)) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, R' p' (x₀ + w * x, t) = R p (x, t)) ∧
  (∀ e', mate' e' = none → ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    R' e'.1 (endPos ℓ' e', t) = R e.1 (endPos ℓ e, t)) ∧
  ∀ e, mate e = none → ∃ e', mate' e' = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    R' e'.1 (endPos ℓ' e', t) = R e.1 (endPos ℓ e, t)

/-- A subdivision of a subdivision is a subdivision. -/
theorem IsSubdivision.trans {P' P'' : Type*} {R' : P' → ℝ × ℝ → M} {ℓ' : P' → ℝ}
    {mate' : P' × Bool → Option (P' × Bool)} {R'' : P'' → ℝ × ℝ → M} {ℓ'' : P'' → ℝ}
    {mate'' : P'' × Bool → Option (P'' × Bool)} (h₁ : IsSubdivision ρ R ℓ mate R' ℓ' mate')
    (h₂ : IsSubdivision ρ R' ℓ' mate' R'' ℓ'' mate'') :
    IsSubdivision ρ R ℓ mate R'' ℓ'' mate'' := by
  obtain ⟨hs₁, hw₁, hf₁, hg₁⟩ := h₁
  obtain ⟨hs₂, hw₂, hf₂, hg₂⟩ := h₂
  refine ⟨hs₂.trans hs₁, fun p => ?_, fun e'' he'' => ?_, fun e he => ?_⟩
  · obtain ⟨p', x₁, w₁, hw1, hp'⟩ := hw₁ p
    obtain ⟨p'', x₂, w₂, hw2, hp''⟩ := hw₂ p'
    refine ⟨p'', x₂ + w₂ * x₁, w₂ * w₁, by rw [abs_mul, hw1, hw2, mul_one],
      fun x hx1 hx2 => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp' x hx1 hx2
    obtain ⟨h4, h5, h6⟩ := hp'' _ h1 h2
    have e : x₂ + w₂ * x₁ + w₂ * w₁ * x = x₂ + w₂ * (x₁ + w₁ * x) := by ring
    rw [e]
    exact ⟨h4, h5, fun t ht => (h6 t ht).trans (h3 t ht)⟩
  · obtain ⟨e', he', h1⟩ := hf₂ e'' he''
    obtain ⟨e, he, h2⟩ := hf₁ e' he'
    exact ⟨e, he, fun t ht => (h1 t ht).trans (h2 t ht)⟩
  · obtain ⟨e', he', h1⟩ := hg₁ e he
    obtain ⟨e'', he'', h2⟩ := hg₂ e' he'
    exact ⟨e'', he'', fun t ht => (h2 t ht).trans (h1 t ht)⟩

/-- A system of strips subdivides the system in which some of the strips are reversed. -/
theorem isSubdivision_flipPiece (f : P → Bool) :
    IsSubdivision ρ R ℓ mate (flipPiece f R ℓ) ℓ (flipMate f mate) := by
  have hmate : ∀ e, flipMate f mate e ≠ none ↔ mate (flipEnd f e) ≠ none := fun e =>
    not_congr Option.map_eq_none_iff
  refine ⟨?_, fun p => ?_, fun e' he' => ?_, fun e he => ?_⟩
  · refine iUnion_congr fun p => ?_
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [flipPiece_apply]
      refine ⟨(if f p then ℓ p - x else x, t), ⟨?_, ht⟩, rfl⟩
      split_ifs
      · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · exact hx
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(if f p then ℓ p - x else x, t), ⟨?_, ht⟩, ?_⟩
      · split_ifs
        · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
        · exact hx
      · rw [flipPiece_apply]
        cases hp : f p <;> simp
  · cases hp : f p
    · refine ⟨p, 0, 1, abs_one, fun x hx1 hx2 => ?_⟩
      have e1 : flipEnd f (p, false) = (p, false) := by simp [flipEnd, hp]
      have e2 : flipEnd f (p, true) = (p, true) := by simp [flipEnd, hp]
      rw [hmate, hmate, e1, e2, zero_add, one_mul]
      refine ⟨hx1, hx2, fun t _ => ?_⟩
      rw [flipPiece_apply]
      simp [hp]
    · refine ⟨p, ℓ p, -1, by rw [abs_neg, abs_one], fun x hx1 hx2 => ?_⟩
      have e1 : flipEnd f (p, false) = (p, true) := by simp [flipEnd, hp]
      have e2 : flipEnd f (p, true) = (p, false) := by simp [flipEnd, hp]
      rw [hmate, hmate, e1, e2]
      refine ⟨?_, ?_, fun t _ => ?_⟩
      · rcases hx2 with h | ⟨h, h'⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h, by linarith⟩
      · rcases hx1 with h | ⟨h, h'⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h, by linarith⟩
      · rw [flipPiece_apply]
        simp [hp]
  · refine ⟨flipEnd f e', Option.map_eq_none_iff.1 he', fun t _ => ?_⟩
    rw [flipPiece_apply, endPos_flipEnd]
    rfl
  · refine ⟨flipEnd f e, ?_, fun t _ => ?_⟩
    · show (mate (flipEnd f (flipEnd f e))).map (flipEnd f) = none
      rw [flipEnd_flipEnd, he]
      rfl
    · rw [flipPiece_apply, endPos_flipEnd]
      show R e.1 (if f e.1 then ℓ e.1 - (if f e.1 then ℓ e.1 - endPos ℓ e else endPos ℓ e)
        else (if f e.1 then ℓ e.1 - endPos ℓ e else endPos ℓ e), t) = _
      cases hp : f e.1 <;> simp

end Subdivision

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {P : Type*} {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
  {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}

/-! ### Reversed pieces form a system of pieces -/

/-- A system of pieces, some of them reversed, is a system of pieces. -/
theorem IsPieceSystem.flip (h : IsPieceSystem J R ℓ mate ρ) (f : P → Bool) :
    IsPieceSystem J (flipPiece f R ℓ) ℓ (flipMate f mate) ρ := by
  -- the reflection of a rectangle
  have hrefl : ∀ p, MapsTo (windowMap (ℓ p) (-1))
      (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) := by
    rintro p q ⟨⟨h0, h1⟩, hq2⟩
    exact ⟨⟨by show 0 ≤ ℓ p + -1 * q.1; linarith, by show ℓ p + -1 * q.1 ≤ ℓ p; linarith⟩, hq2⟩
  have hpiece : ∀ p, f p = true → flipPiece f R ℓ p = R p ∘ windowMap (ℓ p) (-1) := by
    intro p hp
    funext q
    rw [← Prod.mk.eta (p := q), flipPiece_apply, if_pos hp]
    show R p (ℓ p - q.1, q.2) = R p (ℓ p + -1 * q.1, q.2)
    congr 2
    ring
  have hpiece' : ∀ p, f p = false → flipPiece f R ℓ p = R p := by
    intro p hp
    funext q
    rw [← Prod.mk.eta (p := q), flipPiece_apply]
    simp [hp]
  have hmate : ∀ e e', flipMate f mate e = some e' →
      mate (flipEnd f e) = some (flipEnd f e') := by
    intro e e' he
    obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.1 he
    rw [flipEnd_flipEnd]
    exact he₂
  have hpos : ∀ p x, x ∈ Icc 0 (ℓ p) → (if f p then ℓ p - x else x) ∈ Icc 0 (ℓ p) := by
    intro p x hx
    split_ifs
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · exact hx
  have hend : ∀ p β x, (if f p then ℓ p - x else x) = endPos ℓ (p, β) →
      x = endPos ℓ (p, xor β (f p)) := by
    intro p β x hx
    have h2 : endPos ℓ (p, xor β (f p)) =
        if f p then ℓ p - endPos ℓ (p, β) else endPos ℓ (p, β) := endPos_flipEnd f ℓ (p, β)
    rw [h2, ← hx]
    split_ifs <;> ring
  have hfe : ∀ p β, flipEnd f (p, xor β (f p)) = (p, β) := fun p β => flipEnd_flipEnd f (p, β)
  refine ⟨h.rho_pos, h.rho_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' he hc
    have h1 := h.mate_ne _ _ (hmate e e' he)
    rw [hc] at h1
    exact h1 rfl
  · intro e e' he
    have h1 := h.mate_symm _ _ (hmate e e' he)
    show (mate (flipEnd f e')).map (flipEnd f) = some e
    rw [h1, Option.map_some, flipEnd_flipEnd]
  · intro p
    cases hp : f p
    · rw [hpiece' p hp]
      exact h.contMDiffOn p
    · rw [hpiece p hp]
      exact (h.contMDiffOn p).comp (contDiff_windowMap _ _).contMDiff.contMDiffOn (hrefl p)
  · intro e e' he
    rw [endChart_flipPiece]
    exact h.contMDiffOn_endChart _ _ (hmate e e' he)
  · intro e e' he x t hx ht
    rw [endChart_flipPiece, endChart_flipPiece]
    exact h.join _ _ (hmate e e' he) x t hx ht
  · intro p z hz
    cases hp : f p
    · rw [hpiece' p hp]
      exact h.injective_mfderivWithin p z hz
    · rw [hpiece p hp]
      exact injective_mfderivWithin_of_eventuallyEq_window (τ := ℓ p) (w := -1) (by norm_num)
        (uniqueMDiffWithinAt_rect (h.len_pos p) hz) Filter.EventuallyEq.rfl rfl
        ((h.contMDiffOn p _ (hrefl p hz)).mdifferentiableWithinAt (by simp))
        (eventually_mem_nhdsWithin.mono fun q hq => hrefl p hq) eventually_mem_nhdsWithin
        (uniqueMDiffWithinAt_rect (h.len_pos p) (hrefl p hz))
        (h.injective_mfderivWithin p _ (hrefl p hz))
  · intro p q x y t t' hx hy ht ht' heq
    rw [flipPiece_apply, flipPiece_apply] at heq
    obtain ⟨htt, hcase⟩ := h.inj p q _ _ t t' (hpos p x hx) (hpos q y hy) ht ht' heq
    refine ⟨htt, ?_⟩
    rcases hcase with ⟨rfl, hxy⟩ | ⟨β, γ, hm, hxβ, hyγ⟩
    · refine Or.inl ⟨rfl, ?_⟩
      split_ifs at hxy <;> linarith
    · refine Or.inr ⟨xor β (f p), xor γ (f q), ?_, hend p β x hxβ, hend q γ y hyγ⟩
      show (mate (flipEnd f (p, xor β (f p)))).map (flipEnd f) = some (q, xor γ (f q))
      rw [hfe, hm]
      rfl
  · intro p x hx t ht
    rw [flipPiece_apply, h.mem_boundary_iff p _ (hpos p x hx) t ht]
    constructor
    · rintro ⟨β, hm, hxβ⟩
      refine ⟨xor β (f p), ?_, hend p β x hxβ⟩
      show (mate (flipEnd f (p, xor β (f p)))).map (flipEnd f) = none
      rw [hfe, hm]
      rfl
    · rintro ⟨β, hm, hxβ⟩
      have hm' : mate (p, xor β (f p)) = none := Option.map_eq_none_iff.1 hm
      refine ⟨xor β (f p), hm', ?_⟩
      have h2 : endPos ℓ (p, xor β (f p)) =
          if f p then ℓ p - endPos ℓ (p, β) else endPos ℓ (p, β) := endPos_flipEnd f ℓ (p, β)
      rw [h2, ← hxβ]
  · intro p x hx t ht hnb
    rw [flipPiece_apply] at hnb
    obtain ⟨O, hO, R', hR', hRR'⟩ := h.exists_extension p _ (hpos p x hx) t ht hnb
    cases hp : f p
    · rw [hp] at hO
      refine ⟨O, hO, R', hR', fun q hq hq2 => ?_⟩
      rw [hpiece' p hp]
      exact hRR' q hq hq2
    · rw [hp] at hO
      refine ⟨windowMap (ℓ p) (-1) ⁻¹' O, ?_, R' ∘ windowMap (ℓ p) (-1),
        hR'.comp (contDiff_windowMap _ _).contMDiff.contMDiffOn (mapsTo_preimage _ O),
        fun q hq hq2 => ?_⟩
      · refine (contDiff_windowMap _ _).continuous.continuousAt.preimage_mem_nhds ?_
        have e : windowMap (ℓ p) (-1) (x, t) = (ℓ p - x, t) := by
          show ((ℓ p + -1 * x, t) : ℝ × ℝ) = (ℓ p - x, t)
          congr 1
          ring
        rw [e]
        simpa using hO
      · rw [hpiece p hp]
        exact hRR' _ hq hq2

/-! ### Appending a piece gives a system of pieces -/

/-- A map which, near a point of a set and on the set, agrees with a map that is smooth on a set
containing this part of the set, is smooth within the set at the point. -/
theorem contMDiffWithinAt_of_eqOn {f g : ℝ × ℝ → M} {s s' U : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hU : IsOpen U) (hz : z ∈ U) (hzs : z ∈ s) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ g s')
    (hss : s ∩ U ⊆ s') (heq : ∀ y ∈ s ∩ U, f y = g y) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ f s z := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ g (s ∩ U) z := (hg z (hss ⟨hzs, hz⟩)).mono hss
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J ∞ f (s ∩ U) z := h1.congr heq (heq z ⟨hzs, hz⟩)
  exact (contMDiffWithinAt_inter (hU.mem_nhds hz)).1 h2

/-- The joined strip beyond the junction, and on the margin before it, is the second strip. -/
theorem IsPieceSystem.joinStrip_eq_right (h : IsPieceSystem J R ℓ mate ρ) {p q : P}
    (hm : mate (p, true) = some (q, false)) {x t : ℝ} (hx : ℓ p - ρ < x) (ht : |t| ≤ 1) :
    joinStrip R ℓ p q (x, t) = R q (x - ℓ p, t) := by
  unfold joinStrip
  split_ifs with h1
  · have h2 := h.join _ _ hm (x - ℓ p) t (abs_lt.2 ⟨by linarith, by linarith⟩) ht
    have h3 : R q (x - ℓ p, t) = R p (ℓ p + (x - ℓ p), t) := by
      simpa [endChart, sub_neg_eq_add] using h2
    rw [h3]
    congr 2
    ring
  · rfl

/-- The joined strip before the junction, and on the margin beyond it, is the first strip. -/
theorem IsPieceSystem.joinStrip_eq_left (h : IsPieceSystem J R ℓ mate ρ) {p q : P}
    (hm : mate (p, true) = some (q, false)) {x t : ℝ} (hx : x < ℓ p + ρ) (ht : |t| ≤ 1) :
    joinStrip R ℓ p q (x, t) = R p (x, t) := by
  unfold joinStrip
  split_ifs with h1
  · rfl
  · have h2 := h.join _ _ hm (x - ℓ p) t (abs_lt.2 ⟨by linarith, by linarith⟩) ht
    have h3 : R q (x - ℓ p, t) = R p (ℓ p + (x - ℓ p), t) := by
      simpa [endChart, sub_neg_eq_add] using h2
    rw [h3]
    congr 2
    ring

/-- **Appending a piece.**  If the second end of the strip `p` of a system of pieces is mated
with the first end of another strip `q`, then the system in which the two strips are replaced by
the joined strip is a system of pieces. -/
theorem IsPieceSystem.isPieceSystem_joinPiece (h : IsPieceSystem J R ℓ mate ρ) {p q : P}
    (hpq : p ≠ q) (hm : mate (p, true) = some (q, false)) :
    IsPieceSystem J (joinPiece R ℓ p q) (joinLen ℓ p q) (joinMate mate hpq) ρ := by
  have hm' : mate (q, false) = some (p, true) := h.mate_symm _ _ hm
  have hρ := h.rho_pos
  have hρp := h.rho_lt p
  have hρq := h.rho_lt q
  -- the joined strip near the junction
  have hJq : ∀ x t, ℓ p - ρ < x → |t| ≤ 1 → joinStrip R ℓ p q (x, t) = R q (x - ℓ p, t) :=
    fun x t hx ht => h.joinStrip_eq_right hm hx ht
  -- the translation of the second strip
  have hwin : ∀ y : ℝ × ℝ, windowMap (-ℓ p) 1 y = (y.1 - ℓ p, y.2) := by
    intro y
    show ((-ℓ p + 1 * y.1, y.2) : ℝ × ℝ) = (y.1 - ℓ p, y.2)
    congr 1
    ring
  -- the mating
  have hmate : ∀ e e', joinMate mate hpq e = some e' →
      mate (joinEndOld p q e) = some (joinEndOld p q e') := by
    intro e e' he
    obtain ⟨e₂, he₂, rfl⟩ := Option.map_eq_some_iff.1 he
    have hne := joinEndOld_ne hpq e
    have hs := h.mate_symm _ _ he₂
    have h2 : e₂ ≠ (p, true) ∧ e₂ ≠ (q, false) := by
      refine ⟨fun hc => hne.2 ?_, fun hc => hne.1 ?_⟩
      · rw [hc, hm] at hs
        exact (Option.some.inj hs).symm
      · rw [hc, hm'] at hs
        exact (Option.some.inj hs).symm
    rw [joinEndOld_joinEndNew hpq h2.1 h2.2]
    exact he₂
  have hP1 : ∀ r : {r : P // r ≠ q}, r.1 = p →
      joinPiece R ℓ p q r = joinStrip R ℓ p q ∧ joinLen ℓ p q r = ℓ p + ℓ q :=
    fun r hr => ⟨if_pos hr, if_pos hr⟩
  have hP2 : ∀ r : {r : P // r ≠ q}, r.1 ≠ p →
      joinPiece R ℓ p q r = R r.1 ∧ joinLen ℓ p q r = ℓ r.1 :=
    fun r hr => ⟨if_neg hr, if_neg hr⟩
  -- smoothness of the joined strip
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (joinStrip R ℓ p q)
      (Icc 0 (ℓ p + ℓ q) ×ˢ Icc (-1) 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases lt_trichotomy x (ℓ p) with hlt | hxe | hgt
    · refine contMDiffWithinAt_of_eqOn (U := {y | y.1 < ℓ p})
        (isOpen_lt continuous_fst continuous_const) hlt ⟨hx, ht⟩ (h.contMDiffOn p) ?_ ?_
      · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
        exact ⟨⟨hy1.1, le_of_lt hy3⟩, hy2⟩
      · rintro y ⟨-, hy3⟩
        exact if_pos (le_of_lt hy3)
    · have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (endChart R ℓ (q, false) ∘ windowMap (-ℓ p) 1)
          (windowMap (-ℓ p) 1 ⁻¹' (Ioo (-ρ) ρ ×ˢ Icc (-1) 1)) :=
        (h.contMDiffOn_endChart _ _ hm').comp (contDiff_windowMap _ _).contMDiff.contMDiffOn
          (mapsTo_preimage _ _)
      refine contMDiffWithinAt_of_eqOn (U := {y | ℓ p - ρ < y.1 ∧ y.1 < ℓ p + ρ})
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))
        ⟨by show ℓ p - ρ < x; linarith, by show x < ℓ p + ρ; linarith⟩ ⟨hx, ht⟩ hg ?_ ?_
      · rintro y ⟨⟨hy1, hy2⟩, hy3, hy4⟩
        show windowMap (-ℓ p) 1 y ∈ Ioo (-ρ) ρ ×ˢ Icc (-1 : ℝ) 1
        rw [hwin]
        exact ⟨⟨by show -ρ < y.1 - ℓ p; linarith, by show y.1 - ℓ p < ρ; linarith⟩, hy2⟩
      · rintro ⟨y1, y2⟩ ⟨⟨hy1, hy2⟩, hy3, hy4⟩
        rw [hJq y1 y2 hy3 (abs_le.2 hy2)]
        show R q (y1 - ℓ p, y2) = endChart R ℓ (q, false) (windowMap (-ℓ p) 1 (y1, y2))
        rw [hwin]
        rfl
    · have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (R q ∘ windowMap (-ℓ p) 1)
          (windowMap (-ℓ p) 1 ⁻¹' (Icc 0 (ℓ q) ×ˢ Icc (-1) 1)) :=
        (h.contMDiffOn q).comp (contDiff_windowMap _ _).contMDiff.contMDiffOn
          (mapsTo_preimage _ _)
      refine contMDiffWithinAt_of_eqOn (U := {y | ℓ p < y.1})
        (isOpen_lt continuous_const continuous_fst) hgt ⟨hx, ht⟩ hg ?_ ?_
      · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
        show windowMap (-ℓ p) 1 y ∈ Icc 0 (ℓ q) ×ˢ Icc (-1 : ℝ) 1
        rw [hwin]
        exact ⟨⟨by show 0 ≤ y.1 - ℓ p; linarith [hy3.out],
          by show y.1 - ℓ p ≤ ℓ q; linarith [hy1.2]⟩, hy2⟩
      · rintro ⟨y1, y2⟩ ⟨-, hy3⟩
        show joinStrip R ℓ p q (y1, y2) = R q (windowMap (-ℓ p) 1 (y1, y2))
        rw [hwin, joinStrip, if_neg (not_le.2 hy3)]
  refine ⟨hρ, fun r => ?_, ?_, ?_, fun r => ?_, ?_, ?_, fun r z hz => ?_, ?_, ?_, ?_⟩
  · by_cases hr : r.1 = p
    · rw [(hP1 r hr).2]
      linarith
    · rw [(hP2 r hr).2]
      exact h.rho_lt _
  · intro e e' he hc
    have h1 := h.mate_ne _ _ (hmate e e' he)
    rw [hc] at h1
    exact h1 rfl
  · intro e e' he
    have h1 := h.mate_symm _ _ (hmate e e' he)
    show (mate (joinEndOld p q e')).map (joinEndNew hpq) = some e
    rw [h1, Option.map_some, joinEndNew_joinEndOld]
  · by_cases hr : r.1 = p
    · rw [(hP1 r hr).1, (hP1 r hr).2]
      exact hsm
    · rw [(hP2 r hr).1, (hP2 r hr).2]
      exact h.contMDiffOn _
  · intro e e' he
    refine (h.contMDiffOn_endChart _ _ (hmate e e' he)).congr ?_
    rintro ⟨x, t⟩ ⟨hx, -⟩
    exact endChart_joinPiece hρp hρq e hx.2 t
  · intro e e' he x t hx ht
    rw [endChart_joinPiece hρp hρq e' (abs_lt.1 hx).2 t,
      endChart_joinPiece hρp hρq e (by linarith [(abs_lt.1 hx).1]) t]
    exact h.join _ _ (hmate e e' he) x t hx ht
  · by_cases hr : r.1 = p
    · rw [(hP1 r hr).2] at hz ⊢
      rw [(hP1 r hr).1]
      obtain ⟨x, t⟩ := z
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (joinStrip R ℓ p q)
          (Icc 0 (ℓ p + ℓ q) ×ˢ Icc (-1) 1) (x, t) :=
        (hsm _ hz).mdifferentiableWithinAt (by simp)
      by_cases hx : x ≤ ℓ p
      · have hz1 : (x, t) ∈ Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hz.1.1, hx⟩, hz.2⟩
        have hu := uniqueMDiffWithinAt_rect (h.len_pos p) hz1
        have hsub : Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc 0 (ℓ p + ℓ q) ×ˢ Icc (-1) 1 :=
          prod_mono (Icc_subset_Icc le_rfl (by linarith [h.len_pos q])) Subset.rfl
        have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (joinStrip R ℓ p q)
            (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) (x, t) =
            mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (R p) (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) (x, t) :=
          mfderivWithin_congr (fun y hy => if_pos hy.1.2) (if_pos hx)
        rw [← hmd.mfderivWithin_mono hu hsub, hc]
        exact h.injective_mfderivWithin p _ hz1
      · have hx' : ℓ p < x := not_le.1 hx
        have hz2 : (x, t) ∈ Icc (ℓ p) (ℓ p + ℓ q) ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hx'.le, hz.1.2⟩, hz.2⟩
        have hu := uniqueMDiffWithinAt_rect (show ℓ p < ℓ p + ℓ q by linarith [h.len_pos q]) hz2
        have hsub : Icc (ℓ p) (ℓ p + ℓ q) ×ˢ Icc (-1 : ℝ) 1 ⊆
            Icc 0 (ℓ p + ℓ q) ×ˢ Icc (-1) 1 :=
          prod_mono (Icc_subset_Icc (h.len_pos p).le le_rfl) Subset.rfl
        have hmaps : MapsTo (windowMap (-ℓ p) 1)
            (Icc (ℓ p) (ℓ p + ℓ q) ×ˢ Icc (-1 : ℝ) 1) (Icc 0 (ℓ q) ×ˢ Icc (-1) 1) := by
          rintro y ⟨hy1, hy2⟩
          rw [hwin]
          exact ⟨⟨by show 0 ≤ y.1 - ℓ p; linarith [hy1.1],
            by show y.1 - ℓ p ≤ ℓ q; linarith [hy1.2]⟩, hy2⟩
        have heq : ∀ y ∈ Icc (ℓ p) (ℓ p + ℓ q) ×ˢ Icc (-1 : ℝ) 1,
            joinStrip R ℓ p q y = R q (-ℓ p + 1 * y.1, y.2) := by
          rintro ⟨y1, y2⟩ ⟨hy1, hy2⟩
          rw [hJq y1 y2 (by linarith [hy1.1]) (abs_le.2 hy2)]
          exact congrArg (R q) (hwin (y1, y2)).symm
        rw [← hmd.mfderivWithin_mono hu hsub]
        exact injective_mfderivWithin_of_eventuallyEq_window (τ := -ℓ p) (w := 1) one_ne_zero hu
          (eventually_mem_nhdsWithin.mono heq) (heq _ hz2)
          ((h.contMDiffOn q _ (hmaps hz2)).mdifferentiableWithinAt (by simp))
          (eventually_mem_nhdsWithin.mono fun y hy => hmaps hy) eventually_mem_nhdsWithin
          (uniqueMDiffWithinAt_rect (h.len_pos q) (hmaps hz2))
          (h.injective_mfderivWithin q _ (hmaps hz2))
    · rw [(hP2 r hr).2] at hz ⊢
      rw [(hP2 r hr).1]
      exact h.injective_mfderivWithin _ z hz
  · intro r r' x y t t' hx hy ht ht' heq
    rw [joinPiece_apply, joinPiece_apply] at heq
    obtain ⟨htt, hcase⟩ := h.inj _ _ _ _ t t' (joinLift_mem hx) (joinLift_mem hy) ht ht' heq
    refine ⟨htt, ?_⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨β, γ, hmβ, hxβ, hyγ⟩
    · exact Or.inl (joinLift_injective hpq (Prod.ext h1 h2))
    · have hx1 : joinLift ℓ p q r x = (((joinLift ℓ p q r x).1, β).1,
          endPos ℓ ((joinLift ℓ p q r x).1, β)) := Prod.ext rfl hxβ
      have hy1 : joinLift ℓ p q r' y = (((joinLift ℓ p q r' y).1, γ).1,
          endPos ℓ ((joinLift ℓ p q r' y).1, γ)) := Prod.ext rfl hyγ
      have hq0 : ∀ (r : {r : P // r ≠ q}) (x : ℝ) (β : Bool),
          (joinLift ℓ p q r x).2 = endPos ℓ ((joinLift ℓ p q r x).1, β) →
          ((joinLift ℓ p q r x).1, β) ≠ (q, false) := by
        intro r x β hxβ hc
        have h3 := joinLift_snd_pos hpq
          (show (joinLift ℓ p q r x).1 = q from congrArg Prod.fst hc)
        rw [hxβ, hc] at h3
        exact lt_irrefl _ h3
      have hne1 : ((joinLift ℓ p q r x).1, β) ≠ (p, true) ∧
          ((joinLift ℓ p q r x).1, β) ≠ (q, false) := by
        refine ⟨fun hc => hq0 r' y γ hyγ ?_, hq0 r x β hxβ⟩
        rw [hc, hm] at hmβ
        exact (Option.some.inj hmβ).symm
      have hne2 : ((joinLift ℓ p q r' y).1, γ) ≠ (p, true) ∧
          ((joinLift ℓ p q r' y).1, γ) ≠ (q, false) := by
        refine ⟨fun hc => hq0 r x β hxβ ?_, hq0 r' y γ hyγ⟩
        have hs := h.mate_symm _ _ hmβ
        rw [hc, hm] at hs
        exact (Option.some.inj hs).symm
      obtain ⟨hr1, hx2⟩ := joinEndNew_of_joinLift hpq hne1.1 hne1.2 hx1
      obtain ⟨hr2, hy2⟩ := joinEndNew_of_joinLift hpq hne2.1 hne2.2 hy1
      have e1 : (r, (joinEndNew hpq ((joinLift ℓ p q r x).1, β)).2) =
          joinEndNew hpq ((joinLift ℓ p q r x).1, β) := Prod.ext hr1.symm rfl
      have e2 : (r', (joinEndNew hpq ((joinLift ℓ p q r' y).1, γ)).2) =
          joinEndNew hpq ((joinLift ℓ p q r' y).1, γ) := Prod.ext hr2.symm rfl
      refine Or.inr ⟨(joinEndNew hpq ((joinLift ℓ p q r x).1, β)).2,
        (joinEndNew hpq ((joinLift ℓ p q r' y).1, γ)).2, ?_, ?_, ?_⟩
      · rw [e1, e2]
        show (mate (joinEndOld p q (joinEndNew hpq ((joinLift ℓ p q r x).1, β)))).map
          (joinEndNew hpq) = _
        rw [joinEndOld_joinEndNew hpq hne1.1 hne1.2, hmβ]
        rfl
      · rw [e1]
        exact hx2
      · rw [e2]
        exact hy2
  · intro r x hx t ht
    rw [joinPiece_apply, h.mem_boundary_iff _ _ (joinLift_mem hx) t ht]
    constructor
    · rintro ⟨β, hmβ, hxβ⟩
      have hne : ((joinLift ℓ p q r x).1, β) ≠ (p, true) ∧
          ((joinLift ℓ p q r x).1, β) ≠ (q, false) := by
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · rw [hc, hm] at hmβ
          cases hmβ
        · rw [hc, hm'] at hmβ
          cases hmβ
      obtain ⟨hr1, hx2⟩ := joinEndNew_of_joinLift hpq hne.1 hne.2
        (Prod.ext rfl hxβ : joinLift ℓ p q r x = (((joinLift ℓ p q r x).1, β).1,
          endPos ℓ ((joinLift ℓ p q r x).1, β)))
      have e1 : (r, (joinEndNew hpq ((joinLift ℓ p q r x).1, β)).2) =
          joinEndNew hpq ((joinLift ℓ p q r x).1, β) := Prod.ext hr1.symm rfl
      refine ⟨(joinEndNew hpq ((joinLift ℓ p q r x).1, β)).2, ?_, ?_⟩
      · rw [e1]
        show (mate (joinEndOld p q (joinEndNew hpq ((joinLift ℓ p q r x).1, β)))).map
          (joinEndNew hpq) = none
        rw [joinEndOld_joinEndNew hpq hne.1 hne.2, hmβ]
        rfl
      · rw [e1]
        exact hx2
    · rintro ⟨β', hmβ', hxβ'⟩
      have h1 : mate (joinEndOld p q (r, β')) = none := Option.map_eq_none_iff.1 hmβ'
      have h2 := joinLift_endPos (h.len_pos p).le (h.len_pos q) (r, β')
      rw [← hxβ'] at h2
      refine ⟨(joinEndOld p q (r, β')).2, ?_, ?_⟩
      · rw [h2]
        exact h1
      · rw [h2]
  · intro r x hx t ht hnb
    by_cases hr : r.1 = p
    · rw [(hP1 r hr).1] at hnb ⊢
      rw [(hP1 r hr).2] at hx
      have ht' : |t| ≤ 1 := abs_le.2 ht
      by_cases hxp : x < ℓ p
      · have e1 : joinStrip R ℓ p q (x, t) = R p (x, t) := if_pos hxp.le
        rw [e1] at hnb
        obtain ⟨O, hO, R', hR', hRR'⟩ := h.exists_extension p x ⟨hx.1, hxp.le⟩ t ht hnb
        refine ⟨O ∩ {y | y.1 < ℓ p},
          Filter.inter_mem hO ((isOpen_lt continuous_fst continuous_const).mem_nhds hxp), R',
          hR'.mono inter_subset_left, fun y hy hy2 => ?_⟩
        rw [← hRR' y hy.1 hy2]
        exact if_pos (le_of_lt hy.2)
      · have hxp' : ℓ p ≤ x := not_lt.1 hxp
        have e1 := hJq x t (by linarith) ht'
        rw [e1] at hnb
        obtain ⟨O, hO, R', hR', hRR'⟩ := h.exists_extension q (x - ℓ p)
          ⟨by linarith, by linarith [hx.2]⟩ t ht hnb
        refine ⟨windowMap (-ℓ p) 1 ⁻¹' O ∩ {y | ℓ p - ρ < y.1},
          Filter.inter_mem ?_ ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show ℓ p - ρ < x by linarith)),
          R' ∘ windowMap (-ℓ p) 1,
          (hR'.comp (contDiff_windowMap _ _).contMDiff.contMDiffOn
            (mapsTo_preimage _ _)).mono inter_subset_left, fun y hy hy2 => ?_⟩
        · refine (contDiff_windowMap _ _).continuous.continuousAt.preimage_mem_nhds ?_
          rw [hwin]
          exact hO
        · obtain ⟨y1, y2⟩ := y
          rw [hJq y1 y2 hy.2 hy2]
          have h3 := hRR' _ hy.1 hy2
          rw [hwin] at h3
          exact h3.trans (congrArg R' (hwin (y1, y2)).symm)
    · rw [(hP2 r hr).1] at hnb ⊢
      rw [(hP2 r hr).2] at hx
      exact h.exists_extension _ x hx t ht hnb

/-- A system of pieces subdivides the system in which a piece is appended to the piece which it
continues. -/
theorem IsPieceSystem.isSubdivision_joinPiece (h : IsPieceSystem J R ℓ mate ρ) {p q : P}
    (hpq : p ≠ q) (hm : mate (p, true) = some (q, false)) :
    IsSubdivision ρ R ℓ mate (joinPiece R ℓ p q) (joinLen ℓ p q) (joinMate mate hpq) := by
  have hm' : mate (q, false) = some (p, true) := h.mate_symm _ _ hm
  have hρ := h.rho_pos
  have hρp := h.rho_lt p
  have hρq := h.rho_lt q
  have hP1 : joinPiece R ℓ p q ⟨p, hpq⟩ = joinStrip R ℓ p q := if_pos rfl
  have hL1 : joinLen ℓ p q ⟨p, hpq⟩ = ℓ p + ℓ q := if_pos rfl
  have hmate : ∀ e, joinMate mate hpq e ≠ none ↔ mate (joinEndOld p q e) ≠ none := fun e =>
    not_congr Option.map_eq_none_iff
  have hfree : ∀ e' : {r : P // r ≠ q} × Bool, ∀ t,
      joinPiece R ℓ p q e'.1 (endPos (joinLen ℓ p q) e', t) =
        R (joinEndOld p q e').1 (endPos ℓ (joinEndOld p q e'), t) := by
    intro e' t
    rw [joinPiece_apply, joinLift_endPos (h.len_pos p).le (h.len_pos q) e']
  refine ⟨?_, fun p₁ => ?_, fun e' he' => ⟨joinEndOld p q e', Option.map_eq_none_iff.1 he',
    fun t _ => hfree e' t⟩, fun e he => ?_⟩
  · ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨r, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [joinPiece_apply]
      exact ⟨_, (_, t), ⟨joinLift_mem hx, ht⟩, rfl⟩
    · rintro ⟨p₁, ⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      by_cases h1 : p₁ = p
      · subst h1
        refine ⟨⟨p₁, hpq⟩, (x, t), ⟨⟨hx.1, ?_⟩, ht⟩, ?_⟩
        · rw [hL1]
          linarith [hx.2, h.len_pos q]
        · rw [hP1]
          exact h.joinStrip_eq_left hm (by linarith [hx.2]) (abs_le.2 ht)
      · by_cases h2 : p₁ = q
        · subst h2
          refine ⟨⟨p, hpq⟩, (ℓ p + x, t), ⟨⟨?_, ?_⟩, ht⟩, ?_⟩
          · linarith [hx.1, h.len_pos p]
          · rw [hL1]
            linarith [hx.2]
          · rw [hP1, h.joinStrip_eq_right hm (by linarith [hx.1]) (abs_le.2 ht)]
            congr 2
            ring
        · refine ⟨⟨p₁, h2⟩, (x, t), ⟨⟨hx.1, ?_⟩, ht⟩, ?_⟩
          · have e : joinLen ℓ p q ⟨p₁, h2⟩ = ℓ p₁ := if_neg h1
            rw [e]
            exact hx.2
          · have e : joinPiece R ℓ p q ⟨p₁, h2⟩ = R p₁ := if_neg h1
            rw [e]
  · by_cases h1 : p₁ = p
    · subst h1
      refine ⟨⟨p₁, hpq⟩, 0, 1, abs_one, fun x hx1 hx2 => ?_⟩
      have e1 : joinEndOld p₁ q (⟨p₁, hpq⟩, false) = (p₁, false) := by simp [joinEndOld]
      rw [hmate (⟨p₁, hpq⟩, false), e1, zero_add, one_mul, hL1, hP1]
      have hx3 : x < ℓ p₁ + ρ := by
        rcases hx2 with h2 | ⟨-, h2⟩
        · linarith
        · exact h2
      exact ⟨hx1, Or.inl (by linarith), fun t ht => h.joinStrip_eq_left hm hx3 (abs_le.2 ht)⟩
    · by_cases h2 : p₁ = q
      · subst h2
        refine ⟨⟨p, hpq⟩, ℓ p, 1, abs_one, fun x hx1 hx2 => ?_⟩
        have e1 : joinEndOld p p₁ (⟨p, hpq⟩, true) = (p₁, true) := by simp [joinEndOld]
        rw [hmate (⟨p, hpq⟩, true), e1, one_mul, hL1, hP1]
        have hx3 : -ρ < x := by
          rcases hx1 with h2 | ⟨-, h2⟩
          · linarith
          · exact h2
        refine ⟨Or.inl (by linarith), ?_, fun t ht => ?_⟩
        · rcases hx2 with h2 | ⟨h2, h3⟩
          · exact Or.inl (by linarith)
          · exact Or.inr ⟨h2, by linarith⟩
        · rw [h.joinStrip_eq_right hm (by linarith) (abs_le.2 ht)]
          congr 2
          ring
      · refine ⟨⟨p₁, h2⟩, 0, 1, abs_one, fun x hx1 hx2 => ?_⟩
        have e1 : ∀ δ, joinEndOld p q (⟨p₁, h2⟩, δ) = (p₁, δ) := fun δ => by
          simp [joinEndOld, h1]
        have e2 : joinLen ℓ p q ⟨p₁, h2⟩ = ℓ p₁ := if_neg h1
        have e3 : joinPiece R ℓ p q ⟨p₁, h2⟩ = R p₁ := if_neg h1
        rw [hmate, hmate, e1, e1, zero_add, one_mul, e2, e3]
        exact ⟨hx1, hx2, fun t _ => rfl⟩
  · have hne : e ≠ (p, true) ∧ e ≠ (q, false) := by
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [hc, hm] at he
        cases he
      · rw [hc, hm'] at he
        cases he
    refine ⟨joinEndNew hpq e, ?_, fun t _ => ?_⟩
    · show (mate (joinEndOld p q (joinEndNew hpq e))).map (joinEndNew hpq) = none
      rw [joinEndOld_joinEndNew hpq hne.1 hne.2, he]
      rfl
    · rw [hfree, joinEndOld_joinEndNew hpq hne.1 hne.2]

/-! ### The join of two mated pieces -/

/-- **Joining two mated pieces.**  If an end of a piece is mated with an end of a different
piece, the two pieces form one longer piece: there is a system of pieces with fewer pieces,
with the same margin, which sweeps out the same set; every old piece is a lengthwise piece, run
through at speed `±1` with the same transversals, of a new piece, on its whole length and, at
its mated ends, on the margin beyond; and the ends without mates are the same. -/
theorem IsPieceSystem.exists_join {P : Type u} [Finite P] {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
    {mate : P × Bool → Option (P × Bool)} {ρ : ℝ} (h : IsPieceSystem J R ℓ mate ρ)
    {e₀ e₁ : P × Bool} (he : mate e₀ = some e₁) (hne : e₁.1 ≠ e₀.1) :
    ∃ (P' : Type u) (_ : Finite P') (R' : P' → ℝ × ℝ → M) (ℓ' : P' → ℝ)
      (mate' : P' × Bool → Option (P' × Bool)),
      IsPieceSystem J R' ℓ' mate' ρ ∧ Nat.card P' < Nat.card P ∧
      (⋃ p, R' p '' (Icc 0 (ℓ' p) ×ˢ Icc (-1) 1)) = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (p' : P') (x₀ w : ℝ), |w| = 1 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          (0 ≤ x₀ + w * x ∨ (mate' (p', false) ≠ none ∧ -ρ < x₀ + w * x)) ∧
          (x₀ + w * x ≤ ℓ' p' ∨ (mate' (p', true) ≠ none ∧ x₀ + w * x < ℓ' p' + ρ)) ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, R' p' (x₀ + w * x, t) = R p (x, t)) ∧
      (∀ e', mate' e' = none → ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        R' e'.1 (endPos ℓ' e', t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ e', mate' e' = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        R' e'.1 (endPos ℓ' e', t) = R e.1 (endPos ℓ e, t) := by
  classical
  obtain ⟨p, β⟩ := e₀
  obtain ⟨q, γ⟩ := e₁
  have hpq : p ≠ q := fun hc => hne hc.symm
  -- reverse `p` and `q` so that the mated ends are the second end of `p` and the first of `q`
  set f : P → Bool := fun r => if r = p then !β else if r = q then γ else false with hf
  have hfp : f p = !β := if_pos rfl
  have hfq : f q = γ := by
    rw [hf]
    simp [hpq.symm]
  have hm : flipMate f mate (p, true) = some (q, false) := by
    have e1 : flipEnd f (p, true) = (p, β) := by
      simp [flipEnd, hfp]
    have e2 : flipEnd f (q, γ) = (q, false) := by
      simp [flipEnd, hfq]
    unfold flipMate
    rw [e1, he, Option.map_some, e2]
  have hflip := h.flip f
  have hsub : IsSubdivision ρ R ℓ mate (joinPiece (flipPiece f R ℓ) ℓ p q) (joinLen ℓ p q)
      (joinMate (flipMate f mate) hpq) :=
    (isSubdivision_flipPiece f).trans (hflip.isSubdivision_joinPiece hpq hm)
  exact ⟨{r : P // r ≠ q}, inferInstance, _, _, _, hflip.isPieceSystem_joinPiece hpq hm,
    Finite.card_subtype_lt (x := q) (fun hc => hc rfl), hsub⟩

end RibbonSurgery

end Skein
