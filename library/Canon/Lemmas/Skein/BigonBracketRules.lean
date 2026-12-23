/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonBracket
import Canon.Lemmas.Skein.BigonInsertion
import Canon.Lemmas.Skein.Biangle.Rules
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# The rules of the stated skein module for the values of framed tangles in a box

The value `Skein.Bigon.boxValue` of a framed tangle in a box which contains a picture of a word
of slices (`Skein.Bigon.IsMidInsertion`, `Skein.Bigon.IsTopInsertion`,
`Skein.Bigon.IsBotInsertion`) depends on the picture through the biangle invariant of the word
only.  So a linear relation between the biangle invariants of three words is a relation between
the values of the three tangles, and the rules of the biangle calculus
(`Canon/Lemmas/Skein/Biangle/Rules.lean`) become the rules of the stated skein module for the
values in the box: the skein relation, the trivial loop, the trivial arcs at the two edges and
the exchange of two states at the two edges.

At the end, a bracket of the stated tangles of the strip (`Skein.Bigon.IsBracket`, with the
parameter `r⁻¹`) whose relators can be brought to such positions in the box is induced by a
linear form on the stated skein module.

## Main statements

* `Skein.Bigon.IsMidInsertion.boxValue_eq_add`, `Skein.Bigon.IsTopInsertion.boxValue_eq_add`,
  `Skein.Bigon.IsBotInsertion.boxValue_eq_add`: a linear relation between the invariants of
  three words is one between the values of the tangles with their pictures.
* `Skein.Bigon.boxValue_cross`: the skein relation.
* `Skein.Bigon.boxValue_loop`: the trivial loop.
* `Skein.Bigon.boxValue_returnRight_top`, `Skein.Bigon.boxValue_cross_returnLeft_bot`: the
  trivial arc on the top line, and at the bottom line with crossed legs.
* `Skein.Bigon.boxValue_exchange_top`, `Skein.Bigon.boxValue_exchange_bot`: the exchange of two
  states on the top line, and on the bottom line below a crossing.
* `Skein.Bigon.IsBracket.exists_linearMap_of_positions`: a bracket whose relators have such
  positions in the box is induced by a linear form on the stated skein module of the strip.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-- For a given state on the left edge, only finitely many states on the right edge give a
nonzero invariant of a word of slices. -/
theorem finite_support_eval (w : Rˣ) (X : List Slice) (s : List ℤˣ) :
    (Function.support fun y => eval (R := R) w X s y).Finite :=
  (op (R := R) w X (Finsupp.single s 1)).hasFiniteSupport

end Biangle

namespace Bigon

open Skein.Biangle

variable {R : Type*} [CommRing R]

/-! ### Sums with finite supports -/

/-- The sum of a function which is pointwise a combination of two functions with finite
supports is the combination of the two sums. -/
theorem finsum_eq_add_of_forall_eq {α : Type*} {f f₁ f₂ : α → R} (c₁ c₂ : R)
    (h₁ : (Function.support f₁).Finite) (h₂ : (Function.support f₂).Finite)
    (h : ∀ x, f x = c₁ * f₁ x + c₂ * f₂ x) :
    ∑ᶠ x, f x = c₁ * ∑ᶠ x, f₁ x + c₂ * ∑ᶠ x, f₂ x := by
  rw [mul_finsum' _ _ h₁, mul_finsum' _ _ h₂, ← finsum_add_distrib
    (h₁.subset fun x hx => right_ne_zero_of_mul hx)
    (h₂.subset fun x hx => right_ne_zero_of_mul hx)]
  exact finsum_congr h

/-! ### Linear relations between the values of insertions -/

section Relations

variable {a c a₁ c₁ a₂ c₂ : ℕ} {b : Bool} {X X₁ X₂ : List Slice} {B : FramedTangleB a c}
  {B₁ : FramedTangleB a₁ c₁} {B₂ : FramedTangleB a₂ c₂} {k₁ k₂ : R}

/-- A linear relation between the invariants of three words of slices, for the states of the
top line of the lower part, is a relation between the values of the tangles with pictures of
the three words in the middle, between the same two parts. -/
theorem IsMidInsertion.boxValue_eq_add (w : Rˣ) {aU cU aL cL : ℕ} {U : FramedTangleB aU cU}
    {L : FramedTangleB aL cL} (h : IsMidInsertion b U L X B) (h₁ : IsMidInsertion b U L X₁ B₁)
    (h₂ : IsMidInsertion b U L X₂ B₂)
    (hX : ∀ x y : List ℤˣ, x.length = L.topWord.length →
      eval w X x y = k₁ * eval w X₁ x y + k₂ * eval w X₂ x y) (s t : List ℤˣ) :
    boxValue (R := R) w b B s t = k₁ * boxValue w b B₁ s t + k₂ * boxValue w b B₂ s t := by
  rw [h.boxValue_eq, h₁.boxValue_eq, h₂.boxValue_eq]
  have hout : ∀ X' : List Slice, (Function.support fun x =>
      ∑ᶠ y, boxValue (R := R) w b L s x * eval w X' x y * boxValue w b U y t).Finite :=
    fun X' => (finite_support_boxValue w b L s).subset fun x hx (h0 : boxValue w b L s x = 0) =>
      hx (finsum_eq_zero_of_forall_eq_zero fun y => by rw [h0, zero_mul, zero_mul])
  refine finsum_eq_add_of_forall_eq k₁ k₂ (hout X₁) (hout X₂) fun x => ?_
  have hin : ∀ X' : List Slice, (Function.support fun y =>
      boxValue (R := R) w b L s x * eval w X' x y * boxValue w b U y t).Finite :=
    fun X' => (finite_support_eval w X' x).subset fun y hy =>
      right_ne_zero_of_mul (left_ne_zero_of_mul hy)
  refine finsum_eq_add_of_forall_eq k₁ k₂ (hin X₁) (hin X₂) fun y => ?_
  by_cases h0 : boxValue (R := R) w b L s x = 0
  · rw [h0, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, mul_zero, mul_zero,
      add_zero]
  · rw [hX x y (length_eq_of_boxValue_ne_zero w b L s x h0).2]
    ring

/-- A linear relation between the invariants of three words of slices, at three states of the
top line, is a relation between the values of the tangles with pictures of the three words on
top of the same part. -/
theorem IsTopInsertion.boxValue_eq_add (w : Rˣ) {aL cL : ℕ} {L : FramedTangleB aL cL}
    (h : IsTopInsertion b L X B) (h₁ : IsTopInsertion b L X₁ B₁) (h₂ : IsTopInsertion b L X₂ B₂)
    {t t₁ t₂ : List ℤˣ}
    (hX : ∀ x : List ℤˣ, eval w X x t = k₁ * eval w X₁ x t₁ + k₂ * eval w X₂ x t₂)
    (s : List ℤˣ) :
    boxValue (R := R) w b B s t = k₁ * boxValue w b B₁ s t₁ + k₂ * boxValue w b B₂ s t₂ := by
  rw [h.boxValue_eq, h₁.boxValue_eq, h₂.boxValue_eq]
  have hfin : ∀ (X' : List Slice) (t' : List ℤˣ), (Function.support fun x =>
      boxValue (R := R) w b L s x * eval w X' x t').Finite :=
    fun X' t' => (finite_support_boxValue w b L s).subset fun x hx => left_ne_zero_of_mul hx
  refine finsum_eq_add_of_forall_eq k₁ k₂ (hfin X₁ t₁) (hfin X₂ t₂) fun x => ?_
  rw [hX x]
  ring

/-- A linear relation between the invariants of three words of slices, at three states of the
bottom line, is a relation between the values of the tangles with pictures of the three words
below the same part. -/
theorem IsBotInsertion.boxValue_eq_add (w : Rˣ) {aU cU : ℕ} {U : FramedTangleB aU cU}
    (h : IsBotInsertion b U X B) (h₁ : IsBotInsertion b U X₁ B₁) (h₂ : IsBotInsertion b U X₂ B₂)
    {s s₁ s₂ : List ℤˣ}
    (hX : ∀ y : List ℤˣ, eval w X s y = k₁ * eval w X₁ s₁ y + k₂ * eval w X₂ s₂ y)
    (t : List ℤˣ) :
    boxValue (R := R) w b B s t = k₁ * boxValue w b B₁ s₁ t + k₂ * boxValue w b B₂ s₂ t := by
  rw [h.boxValue_eq, h₁.boxValue_eq, h₂.boxValue_eq]
  have hfin : ∀ (X' : List Slice) (s' : List ℤˣ), (Function.support fun y =>
      eval (R := R) w X' s' y * boxValue w b U y t).Finite :=
    fun X' s' => (finite_support_eval w X' s').subset fun y hy => left_ne_zero_of_mul hy
  refine finsum_eq_add_of_forall_eq k₁ k₂ (hfin X₁ s₁) (hfin X₂ s₂) fun y => ?_
  rw [hX y]
  ring

end Relations

/-! ### The five rules for the values in the box -/

section Rules

variable {a c a' c' a'' c'' : ℕ} {b : Bool}

/-- **The skein relation for the values in the box.**  Three framed tangles which are a
crossing, two through strands and a cap under a cup between the same two parts: the value of
the first is `w⁻²` times the value of the second plus `w²` times the value of the third. -/
theorem boxValue_cross (w : Rˣ) {aU cU aL cL : ℕ} {U : FramedTangleB aU cU}
    {L : FramedTangleB aL cL} {k : ℕ} (hk : k + 2 ≤ L.topWord.length)
    {Bp : FramedTangleB a c} {BA : FramedTangleB a' c'} {BB : FramedTangleB a'' c''}
    (hp : IsMidInsertion b U L [⟨k, .cross⟩] Bp) (hA : IsMidInsertion b U L [] BA)
    (hB : IsMidInsertion b U L [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] BB) (s t : List ℤˣ) :
    boxValue (R := R) w b Bp s t = ((w⁻¹ ^ 2 : Rˣ) : R) * boxValue w b BA s t +
      ((w ^ 2 : Rˣ) : R) * boxValue w b BB s t :=
  hp.boxValue_eq_add w hA hB (fun x y hx => eval_cross w k [] x y (hx ▸ hk)) s t

/-- **The trivial loop for the values in the box.**  A small circle between two parts
multiplies the value by `-(w⁻⁴ + w⁴)`. -/
theorem boxValue_loop (w : Rˣ) {aU cU aL cL : ℕ} {U : FramedTangleB aU cU}
    {L : FramedTangleB aL cL} {k : ℕ} (hk : k ≤ L.topWord.length)
    {B : FramedTangleB a c} {B' : FramedTangleB a' c'} (h : IsMidInsertion b U L [] B)
    (h' : IsMidInsertion b U L [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] B') (s t : List ℤˣ) :
    boxValue (R := R) w b B' s t =
      -(((w⁻¹ ^ 4 : Rˣ) : R) + ((w ^ 4 : Rˣ) : R)) * boxValue w b B s t := by
  have key := h'.boxValue_eq_add w h h (k₁ := -(((w⁻¹ ^ 4 : Rˣ) : R) + ((w ^ 4 : Rˣ) : R)))
    (k₂ := 0) (fun x y hx => by rw [eval_loop w k [] x y (hx ▸ hk), zero_mul, add_zero]) s t
  rwa [zero_mul, add_zero] at key

/-- **The trivial arc on the top line.**  A cup on top of a tangle, with the state `μ` at its
higher end and `ν` at its lower end, multiplies the value by the value of an arc returning to
the right edge of a biangle. -/
theorem boxValue_returnRight_top (w : Rˣ) {aL cL : ℕ} {L : FramedTangleB aL cL}
    {B : FramedTangleB a c} {B' : FramedTangleB a' c'} (p q : List ℤˣ) (μ ν : ℤˣ)
    (h : IsTopInsertion b L [] B) (h' : IsTopInsertion b L [⟨p.length, .returnRight⟩] B')
    (s : List ℤˣ) :
    boxValue (R := R) w b B' s (p ++ ν :: μ :: q) =
      returnRightValue w μ ν * boxValue w b B s (p ++ q) := by
  have key := h'.boxValue_eq_add w h h (k₁ := returnRightValue (R := R) w μ ν) (k₂ := 0)
    (t := p ++ ν :: μ :: q) (t₁ := p ++ q) (t₂ := p ++ q) (fun x => by
      rw [zero_mul, add_zero, mul_comm]
      exact eval_concat_returnRight w [] x p q μ ν) s
  rwa [zero_mul, add_zero] at key

/-- **The trivial arc at the bottom line.**  A cap below a tangle whose two legs cross once on
their way to the bottom line, with the state `μ` at the higher end and `ν` at the lower end,
multiplies the value by the value of an arc returning to the right edge of a biangle. -/
theorem boxValue_cross_returnLeft_bot (w : Rˣ) {aU cU : ℕ} {U : FramedTangleB aU cU}
    {B : FramedTangleB a c} {B' : FramedTangleB a' c'} (p q : List ℤˣ) (μ ν : ℤˣ)
    (h : IsBotInsertion b U [] B)
    (h' : IsBotInsertion b U [⟨p.length, .cross⟩, ⟨p.length, .returnLeft⟩] B') (t : List ℤˣ) :
    boxValue (R := R) w b B' (p ++ ν :: μ :: q) t =
      returnRightValue w μ ν * boxValue w b B (p ++ q) t := by
  have key := h'.boxValue_eq_add w h h (k₁ := returnRightValue (R := R) w μ ν) (k₂ := 0)
    (s := p ++ ν :: μ :: q) (s₁ := p ++ q) (s₂ := p ++ q) (fun y => by
      rw [zero_mul, add_zero]
      exact eval_cons_cross_returnLeft w [] p q y μ ν) t
  rwa [zero_mul, add_zero] at key

/-- **The exchange of two states on the top line.**  For two consecutive ends of the top line,
the value with the state `1` at the lower end and `-1` at the higher end is `w⁻⁴` times the
value with the two states exchanged, plus `w` times the value of the tangle with a cap on the
two ends. -/
theorem boxValue_exchange_top (w : Rˣ) {aL cL : ℕ} {L : FramedTangleB aL cL}
    {B : FramedTangleB a c} {B' : FramedTangleB a' c'} (p q : List ℤˣ)
    (h : IsTopInsertion b L [] B) (h' : IsTopInsertion b L [⟨p.length, .returnLeft⟩] B')
    (s : List ℤˣ) :
    boxValue (R := R) w b B s (p ++ 1 :: -1 :: q) =
      ((w⁻¹ ^ 4 : Rˣ) : R) * boxValue w b B s (p ++ -1 :: 1 :: q) +
        (w : R) * boxValue w b B' s (p ++ q) :=
  h.boxValue_eq_add w h h' (fun x => eval_exchange_right w [] x p q) s

/-- **The exchange of two states at the bottom line.**  For two consecutive ends of the bottom
line whose strands cross once, the value with the state `1` at the lower end and `-1` at the
higher end is `w⁻⁴` times the value with the two states exchanged, plus `w` times the value of
the tangle with a cup in place of the crossing. -/
theorem boxValue_exchange_bot (w : Rˣ) {aU cU : ℕ} {U : FramedTangleB aU cU}
    {B : FramedTangleB a c} {B' : FramedTangleB a' c'} (p q : List ℤˣ)
    (h : IsBotInsertion b U [⟨p.length, .cross⟩] B)
    (h' : IsBotInsertion b U [⟨p.length, .returnRight⟩] B') (t : List ℤˣ) :
    boxValue (R := R) w b B (p ++ 1 :: -1 :: q) t =
      ((w⁻¹ ^ 4 : Rˣ) : R) * boxValue w b B (p ++ -1 :: 1 :: q) t +
        (w : R) * boxValue w b B' (p ++ q) t :=
  h.boxValue_eq_add w h h' (fun y => eval_exchange_left_cross w [] p q y) t

end Rules

/-! ### The bracket is induced by a linear form -/

/-- **The bracket is induced by a linear form on the stated skein module**, once its relators
have positions in the box.  Let `kb` be a bracket of the stated tangles of the strip for the
parameter `r⁻¹`.  Assume that the members of every skein triple, of every union with a trivial
loop, of every union with a trivial arc and of every exchange of states have values of `kb`
which are values of framed tangles in a box differing in one picture only: a crossing, nothing
and a cap under a cup in the middle; nothing and a small circle in the middle; nothing and a cup
on top, or nothing and a cap with crossed legs at the bottom; nothing and a cap on top, or a
crossing and a cup at the bottom.  Then `kb` satisfies the five relations of the stated skein
module with the parameter `r`, so it is the composition of the class map with a linear form. -/
theorem IsBracket.exists_linearMap_of_positions {r : Rˣ}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (h : IsBracket r⁻¹ false kb)
    (hskein : ∀ Tp TA TB : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      StatedTangle.IsSkeinTriple orientation Tp TA TB →
      ∃ (s t : List ℤˣ) (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL)
        (k : ℕ) (np mp nA mA nB mB : ℕ) (Bp : FramedTangleB np mp) (BA : FramedTangleB nA mA)
        (BB : FramedTangleB nB mB),
        kb Tp = boxValue r⁻¹ false Bp s t ∧ kb TA = boxValue r⁻¹ false BA s t ∧
        kb TB = boxValue r⁻¹ false BB s t ∧ k + 2 ≤ L.topWord.length ∧
        IsMidInsertion false U L [⟨k, .cross⟩] Bp ∧ IsMidInsertion false U L [] BA ∧
        IsMidInsertion false U L [⟨k, .returnLeft⟩, ⟨k, .returnRight⟩] BB)
    (hloop : ∀ T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      StatedTangle.IsTrivialLoopUnion orientation T T' →
      ∃ (s t : List ℤˣ) (aU cU aL cL : ℕ) (U : FramedTangleB aU cU) (L : FramedTangleB aL cL)
        (k : ℕ) (n m n' m' : ℕ) (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
        kb T = boxValue r⁻¹ false B s t ∧ kb T' = boxValue r⁻¹ false B' s t ∧
        k ≤ L.topWord.length ∧ IsMidInsertion false U L [] B ∧
        IsMidInsertion false U L [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] B')
    (harc : ∀ (μ ν : ℤˣ)
      (T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      StatedTangle.IsTrivialArcUnion orientation μ ν T T' →
      (∃ (s p q : List ℤˣ) (aL cL : ℕ) (L : FramedTangleB aL cL) (n m n' m' : ℕ)
        (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
        kb T = boxValue r⁻¹ false B s (p ++ q) ∧
        kb T' = boxValue r⁻¹ false B' s (p ++ ν :: μ :: q) ∧
        L.topWord.length = p.length + q.length ∧ IsTopInsertion false L [] B ∧
        IsTopInsertion false L [⟨p.length, .returnRight⟩] B') ∨
      ∃ (t p q : List ℤˣ) (aU cU : ℕ) (U : FramedTangleB aU cU) (n m n' m' : ℕ)
        (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
        kb T = boxValue r⁻¹ false B (p ++ q) t ∧
        kb T' = boxValue r⁻¹ false B' (p ++ ν :: μ :: q) t ∧
        U.botWord.length = p.length + q.length ∧ IsBotInsertion false U [] B ∧
        IsBotInsertion false U [⟨p.length, .cross⟩, ⟨p.length, .returnLeft⟩] B')
    (hexch : ∀ (μ ν : ℤˣ)
      (T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃ →
      (∃ (s p q : List ℤˣ) (aL cL : ℕ) (L : FramedTangleB aL cL) (n m n' m' : ℕ)
        (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
        kb T₁ = boxValue r⁻¹ false B s (p ++ ν :: μ :: q) ∧
        kb T₂ = boxValue r⁻¹ false B s (p ++ μ :: ν :: q) ∧
        kb T₃ = boxValue r⁻¹ false B' s (p ++ q) ∧
        L.topWord.length = p.length + 2 + q.length ∧ IsTopInsertion false L [] B ∧
        IsTopInsertion false L [⟨p.length, .returnLeft⟩] B') ∨
      ∃ (t p q : List ℤˣ) (aU cU : ℕ) (U : FramedTangleB aU cU) (n m n' m' : ℕ)
        (B : FramedTangleB n m) (B' : FramedTangleB n' m'),
        kb T₁ = boxValue r⁻¹ false B (p ++ ν :: μ :: q) t ∧
        kb T₂ = boxValue r⁻¹ false B (p ++ μ :: ν :: q) t ∧
        kb T₃ = boxValue r⁻¹ false B' (p ++ q) t ∧
        U.botWord.length = p.length + 2 + q.length ∧
        IsBotInsertion false U [⟨p.length, .cross⟩] B ∧
        IsBotInsertion false U [⟨p.length, .returnRight⟩] B') :
    ∃ ε : StatedSkein orientation R r →ₗ[R] R,
      ∀ T, ε (StatedSkein.mk orientation R r T) = kb T := by
  -- the trivial arc, for any two states
  have harc' : ∀ (μ ν : ℤˣ)
      (T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)),
      StatedTangle.IsTrivialArcUnion orientation μ ν T T' →
      kb T' = returnRightValue r⁻¹ μ ν * kb T := by
    intro μ ν T T' hT
    rcases harc μ ν T T' hT with ⟨s, p, q, aL, cL, L, n, m, n', m', B, B', e, e', -, i, i'⟩ |
      ⟨t, p, q, aU, cU, U, n, m, n', m', B, B', e, e', -, i, i'⟩
    · rw [e, e']
      exact boxValue_returnRight_top r⁻¹ p q μ ν i i' s
    · rw [e, e']
      exact boxValue_cross_returnLeft_bot r⁻¹ p q μ ν i i' t
  refine StatedSkein.exists_lift orientation R r kb h.1 ?_ ?_ ?_ ?_ ?_
  · intro Tp TA TB hT
    obtain ⟨s, t, aU, cU, aL, cL, U, L, k, np, mp, nA, mA, nB, mB, Bp, BA, BB, ep, eA, eB, hk,
      ip, iA, iB⟩ := hskein Tp TA TB hT
    rw [ep, eA, eB, boxValue_cross r⁻¹ hk ip iA iB s t, inv_inv, inv_pow]
    rfl
  · intro T T' hT
    obtain ⟨s, t, aU, cU, aL, cL, U, L, k, n, m, n', m', B, B', e, e', hk, i, i'⟩ :=
      hloop T T' hT
    have h4 : (r⁻¹⁻¹ ^ 4 : Rˣ) = r ^ 2 * r ^ 2 := by group
    have h4' : (r⁻¹ ^ 4 : Rˣ) = (r ^ 2)⁻¹ * (r ^ 2)⁻¹ := by group
    rw [e, e', boxValue_loop r⁻¹ hk i i' s t, h4, h4', Units.val_mul, Units.val_mul, neg_mul]
    rfl
  · intro T T' hT
    rw [harc' 1 (-1) T T' hT, returnRightValue_eq_unitPow, if_neg one_ne_neg_one, if_pos rfl]
    simp [IsQuantumTrace.unitPow]
  · rintro T T' (hT | hT)
    · rw [harc' 1 1 T T' hT, returnRightValue_eq_unitPow, if_pos rfl, zero_mul]
    · rw [harc' (-1) (-1) T T' hT, returnRightValue_eq_unitPow, if_pos rfl, zero_mul]
  · intro T₁ T₂ T₃ hT
    rcases hexch (-1) 1 T₁ T₂ T₃ hT with
      ⟨s, p, q, aL, cL, L, n, m, n', m', B, B', e₁, e₂, e₃, -, i, i'⟩ |
      ⟨t, p, q, aU, cU, U, n, m, n', m', B, B', e₁, e₂, e₃, -, i, i'⟩
    · rw [e₁, e₂, e₃, boxValue_exchange_top r⁻¹ p q i i' s, inv_inv]
      rfl
    · rw [e₁, e₂, e₃, boxValue_exchange_bot r⁻¹ p q i i' t, inv_inv]
      rfl

end Bigon

end Skein
