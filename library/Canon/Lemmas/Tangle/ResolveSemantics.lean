/-
The curves of the resolutions of a tangle diagram code: closure counts.
-/
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Canon.Lemmas.Tangle.Raw.LinkCode
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateSum.Extreme

/-!
# The curves of a resolution of a tangle diagram code

The Kauffman bracket of a tangle diagram code is defined by joining the arcs of the code, one
pair of ends after the other (`TangleB.RawPD.resolve`).  This file describes the outcome without
reference to the order of the joins: the curves of a resolution pair the end points of the
diagram, and for every way `κ` of closing the diagram up by a pairing of its end points, the
number of closed curves of the closed-up resolution is the number of closed curves of the
resolution plus the number of closed curves that its pairing of the end points forms with `κ`.
Since two pairings form the largest possible number of closed curves only when they are equal,
these counts determine the pairing and the number of closed curves of every resolution, and the
Laurent polynomials attached to the pairings are determined by their sums over all closures.

## Main results

* `TemperleyLiebB.card_cycles_foldl_joinStep_of_agree`: the loops of a run of splices, in the
  presence of a permutation acting off the joined points.
* `TangleB.RawPD.partner_partner`, `TangleB.RawPD.partner_ne`, `TangleB.RawPD.partnerPerm`: the
  curves of a resolution pair the end points.
* `TangleB.RawPD.two_mul_numCircles_add_numCycles`, `TangleB.RawPD.numCircles_add_numCircles`: the
  closed curves of a resolution closed up by a permutation, or a pairing, of the end points.
* `StateCircles.two_mul_numCircles_le`, `StateCircles.two_mul_numCircles_eq_iff`: two pairings
  form the largest number of closed curves exactly when they are equal.
* `StateSum.eq_zero_of_sum_mul_pow_eq_zero`: the pairing of pairings is nondegenerate.
-/

namespace TemperleyLiebB

open Equiv

variable {W : Type*} [DecidableEq W]

/-- **Loops of a run of splices, with a permutation acting off the joined points.**  Let `σ` be a
pairing with retired set `D`, let `L` be a list of pairs that may be joined in turn, and let `S`
be a permutation that exchanges the two points of every pair of `L`.  Let `S'` be the permutation
that fixes the points of `L` and agrees with `S` elsewhere.  After the pairs of `L` have been
joined, twice the loop count plus the number of cycles of `S' * τ`, for the pairing `τ` that is
left, equals twice the initial count plus the number of cycles of `S * σ` plus twice the length
of `L`. -/
theorem card_cycles_foldl_joinStep_of_agree [Finite W] (L : List (W × W)) :
    ∀ (σ S : Perm W) (n : ℕ) (D : Set W), IsPairing (⇑σ) D → Joinable D L →
      (∀ y ∈ L, S y.1 = y.2 ∧ S y.2 = y.1) →
      ∀ S' : Perm W, (∀ w, w ∈ pairPoints L → S' w = w) → (∀ w, w ∉ pairPoints L → S' w = S w) →
      ∀ τ : Perm W, (∀ w, τ w = (L.foldl joinStep (⇑σ, n)).1 w) →
        2 * (L.foldl joinStep (⇑σ, n)).2 +
            Nat.card (Quotient (Perm.SameCycle.setoid (S' * τ))) =
          2 * n + Nat.card (Quotient (Perm.SameCycle.setoid (S * σ))) + 2 * L.length := by
  induction L with
  | nil =>
    intro σ S n D _ _ _ S' _ hS' τ hτ
    have e1 : S' = S := by
      ext w
      exact hS' w (by simp [pairPoints])
    have e2 : τ = σ := by
      ext w
      exact hτ w
    rw [e1, e2]
    rfl
  | cons y L ih =>
    intro σ S n D h hj hL S' hS'1 hS'2 τ hτ
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hp := isPairing_splice h h1 h2 h3
    have hmem := Joinable.not_mem h4
    have hS1 := (hL y List.mem_cons_self).1
    have hS2 := (hL y List.mem_cons_self).2
    have hy1 : σ y.1 ≠ y.1 := fun hh => h1 ((h.2 _).1 hh)
    have hy2 : σ y.2 ≠ y.2 := fun hh => h2 ((h.2 _).1 hh)
    have hsub : ∀ w, w ∈ pairPoints L → w ∈ pairPoints (y :: L) := by
      rintro w ⟨z, hz, hzw⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, hzw⟩
    have hy1m : y.1 ∈ pairPoints (y :: L) := ⟨y, List.mem_cons_self, Or.inl rfl⟩
    have hy2m : y.2 ∈ pairPoints (y :: L) := ⟨y, List.mem_cons_self, Or.inr rfl⟩
    have key := ih (Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1) (swap y.1 y.2 * S)
      (if σ y.1 = y.2 then n + 1 else n) _ hp h4
      (fun z hz => by
        have hz1 := (hL z (List.mem_cons_of_mem _ hz)).1
        have hz2 := (hL z (List.mem_cons_of_mem _ hz)).2
        have hn := hmem z hz
        simp only [Set.mem_insert_iff, not_or] at hn
        rw [Perm.mul_apply, Perm.mul_apply, hz1, hz2,
          swap_apply_of_ne_of_ne hn.2.1 hn.2.2.1, swap_apply_of_ne_of_ne hn.1.1 hn.1.2.1]
        exact ⟨rfl, rfl⟩)
      S' (fun w hw => hS'1 w (hsub w hw))
      (fun w hw => by
        rw [Perm.mul_apply]
        by_cases hw1 : w = y.1
        · rw [hw1, hS1, swap_apply_right]
          exact hS'1 _ hy1m
        · by_cases hw2 : w = y.2
          · rw [hw2, hS2, swap_apply_left]
            exact hS'1 _ hy2m
          · have hw' : w ∉ pairPoints (y :: L) := by
              rintro ⟨z, hz, hzw⟩
              rcases List.mem_cons.1 hz with rfl | hz
              · rcases hzw with hzw | hzw
                · exact hw1 hzw
                · exact hw2 hzw
              · exact hw ⟨z, hz, hzw⟩
            have n1 : S w ≠ y.1 := fun e => hw2 (S.injective (e.trans hS2.symm))
            have n2 : S w ≠ y.2 := fun e => hw1 (S.injective (e.trans hS1.symm))
            rw [swap_apply_of_ne_of_ne n1 n2]
            exact hS'2 w hw')
      τ hτ
    have step := card_cycles_mul_splice (σ := σ)
      (σ' := Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1) (S := S) h.1 hy1 hy2 h3 hS1
      hS2 (fun _ => rfl)
    have c : (S * Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1).SameCycle y.1 y.2 :=
      ⟨1, by
        rw [zpow_one, Perm.mul_apply]
        exact (congrArg S (splice_left (⇑σ) y.1 y.2)).trans hS1⟩
    have merge := Perm.card_cycles_swap_mul_of_sameCycle _ c h3
    rw [mul_assoc] at key
    have e : List.foldl joinStep (⇑σ, n) (y :: L) =
        List.foldl joinStep (splice (⇑σ) y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L := rfl
    replace key : 2 * (List.foldl joinStep
          (splice (⇑σ) y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L).2 +
        Nat.card (Quotient (Perm.SameCycle.setoid (S' * τ))) =
        (2 * if σ y.1 = y.2 then n + 1 else n) +
          Nat.card (Quotient (Perm.SameCycle.setoid (swap y.1 y.2 *
            (S * Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1)))) + 2 * L.length := key
    rw [e, List.length_cons]
    by_cases hc : σ y.1 = y.2
    · simp only [hc, if_true] at key step ⊢
      omega
    · simp only [hc, if_false] at key step ⊢
      omega

end TemperleyLiebB

open Equiv

namespace Diagram

/-- The cycles of a permutation of a sum that preserves the two summands are the cycles of its
two parts. -/
theorem numCycles_sumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Perm α) (g : Perm β) :
    numCycles (Perm.sumCongr f g) = numCycles f + numCycles g := by
  classical
  have hpow : ∀ (k : ℤ) (x : α ⊕ β), (Perm.sumCongr f g ^ k) x = Sum.map (f ^ k) (g ^ k) x := by
    intro k x
    have h : (Perm.sumCongr f g : Perm (α ⊕ β)) = Perm.sumCongrHom α β (f, g) := rfl
    rw [h, ← map_zpow]
    rcases x with x | x <;> rfl
  have hl : ∀ x y : α, (Perm.sumCongr f g).SameCycle (Sum.inl x) (Sum.inl y) ↔ f.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow] at hk
      exact ⟨k, Sum.inl_injective hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hpow]; exact congrArg Sum.inl hk⟩
  have hr : ∀ x y : β, (Perm.sumCongr f g).SameCycle (Sum.inr x) (Sum.inr y) ↔ g.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow] at hk
      exact ⟨k, Sum.inr_injective hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hpow]; exact congrArg Sum.inr hk⟩
  have hlr : ∀ (x : α) (y : β), ¬ (Perm.sumCongr f g).SameCycle (Sum.inl x) (Sum.inr y) := by
    rintro x y ⟨k, hk⟩
    rw [hpow] at hk
    cases hk
  have hrl : ∀ (x : β) (y : α), ¬ (Perm.sumCongr f g).SameCycle (Sum.inr x) (Sum.inl y) := by
    rintro x y ⟨k, hk⟩
    rw [hpow] at hk
    cases hk
  let e : Quotient (Perm.SameCycle.setoid (Perm.sumCongr f g)) ≃
      Quotient (Perm.SameCycle.setoid f) ⊕ Quotient (Perm.SameCycle.setoid g) :=
    { toFun := Quotient.lift
        (fun x : α ⊕ β => Sum.elim (fun a => Sum.inl (Quotient.mk (Perm.SameCycle.setoid f) a))
          (fun b => Sum.inr (Quotient.mk (Perm.SameCycle.setoid g) b)) x)
        (by
          rintro (x | x) (y | y) h
          · exact congrArg Sum.inl (Quotient.sound ((hl x y).1 h))
          · exact (hlr x y h).elim
          · exact (hrl x y h).elim
          · exact congrArg Sum.inr (Quotient.sound ((hr x y).1 h)))
      invFun := Sum.elim
        (Quotient.lift
          (fun a => Quotient.mk (Perm.SameCycle.setoid (Perm.sumCongr f g)) (Sum.inl a))
          (fun x y h => Quotient.sound ((hl x y).2 h)))
        (Quotient.lift
          (fun b => Quotient.mk (Perm.SameCycle.setoid (Perm.sumCongr f g)) (Sum.inr b))
          (fun x y h => Quotient.sound ((hr x y).2 h)))
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ x => rcases x with x | x <;> rfl
      right_inv := by
        rintro (q | q)
        · induction q using Quotient.inductionOn with
          | _ x => rfl
        · induction q using Quotient.inductionOn with
          | _ x => rfl }
  rw [numCycles_eq_natCard, numCycles_eq_natCard, numCycles_eq_natCard, Nat.card_congr e,
    Nat.card_sum]

/-- The identity permutation has as many cycles as there are points. -/
theorem numCycles_one {α : Type*} [Fintype α] [DecidableEq α] :
    numCycles (1 : Perm α) = Fintype.card α := by
  rw [numCycles_eq_natCard, Perm.card_cycles_one, Nat.card_eq_fintype_card]


/-- A permutation has at most as many cycles as there are points. -/
theorem numCycles_le_card {α : Type*} [Fintype α] [DecidableEq α] (ρ : Perm α) :
    numCycles ρ ≤ Fintype.card α := by
  rw [numCycles_eq_natCard, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective

/-- Only the identity has as many cycles as there are points. -/
theorem numCycles_eq_card_iff {α : Type*} [Fintype α] [DecidableEq α] (ρ : Perm α) :
    numCycles ρ = Fintype.card α ↔ ρ = 1 := by
  constructor
  · intro h
    rw [numCycles_eq_natCard, ← Nat.card_eq_fintype_card] at h
    have hb : Function.Bijective (Quotient.mk (Perm.SameCycle.setoid ρ)) :=
      (Nat.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, h.symm⟩
    ext x
    have hx : (Perm.SameCycle.setoid ρ) x (ρ x) := ⟨1, by rw [zpow_one]⟩
    exact (hb.1 (Quotient.sound hx)).symm
  · rintro rfl
    rw [numCycles_eq_natCard, Perm.card_cycles_one, Nat.card_eq_fintype_card]

end Diagram

namespace StateCircles

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Two pairings of a finite set, drawn on the two sides of a line, close up to at most half as
many closed curves as there are points. -/
theorem two_mul_numCircles_le {ρ κ : Perm E} (hρ : ∀ x, ρ (ρ x) = x) (hρf : ∀ x, ρ x ≠ x)
    (hκ : ∀ x, κ (κ x) = x) (hκf : ∀ x, κ x ≠ x) :
    2 * numCircles (⇑ρ) (⇑κ) ≤ Fintype.card E := by
  rw [← Diagram.numCycles_mul_eq hρ hρf hκ hκf]
  exact Diagram.numCycles_le_card _

/-- Two pairings of a finite set close up to half as many closed curves as there are points only
if they are equal. -/
theorem two_mul_numCircles_eq_iff {ρ κ : Perm E} (hρ : ∀ x, ρ (ρ x) = x) (hρf : ∀ x, ρ x ≠ x)
    (hκ : ∀ x, κ (κ x) = x) (hκf : ∀ x, κ x ≠ x) :
    2 * numCircles (⇑ρ) (⇑κ) = Fintype.card E ↔ κ = ρ := by
  rw [← Diagram.numCycles_mul_eq hρ hρf hκ hκf, Diagram.numCycles_eq_card_iff]
  constructor
  · intro h
    ext x
    have := congrArg (fun π : Perm E => π (ρ x)) h
    simp only [Perm.mul_apply, Perm.one_apply, hρ] at this
    exact this
  · rintro rfl
    ext x
    simp [Perm.mul_apply, hκ]

end StateCircles

namespace TangleB

namespace RawPD

open Equiv

variable {a b : ℕ} (D : RawPD a b)

/-- The two arcs of a resolution at a crossing: the end `0` is joined to one of the ends `1`, `3`
and the end `2` to the other one. -/
theorem smooth_zero_two (s : D.State) (c : D.Crossing) :
    (D.smooth s (c, 0) = (c, 1) ∧ D.smooth s (c, 2) = (c, 3)) ∨
      (D.smooth s (c, 0) = (c, 3) ∧ D.smooth s (c, 2) = (c, 1)) := by
  have key : ∀ v t : Bool,
      ((if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == v) = t then (0 : ZMod 4) + 1
          else 0 - 1) = 1 ∧
        (if (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == v) = t then (2 : ZMod 4) + 1
          else 2 - 1) = 3) ∨
      ((if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == v) = t then (0 : ZMod 4) + 1
          else 0 - 1) = 3 ∧
        (if (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == v) = t then (2 : ZMod 4) + 1
          else 2 - 1) = 1) := by decide
  have e : ∀ i : ZMod 4, D.smooth s (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c then i + 1 else i - 1) := by
    intro i
    unfold smooth isOver
    split <;> rfl
  rw [e, e]
  rcases key (D.oddOver c) (s c) with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact Or.inl ⟨congrArg (Prod.mk c) h0, congrArg (Prod.mk c) h2⟩
  · exact Or.inr ⟨congrArg (Prod.mk c) h0, congrArg (Prod.mk c) h2⟩

/-- The arcs of a resolution pair the four ends at each crossing. -/
theorem smooth_involutive (s : D.State) : Function.Involutive (D.smooth s) := by
  rintro ⟨c, i⟩
  have key : ∀ (i : ZMod 4) (v t : Bool),
      (if (decide ((if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) = 1 ∨
            (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) = 3) == v) = t
        then (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) + 1
        else (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) - 1) = i := by
    decide
  have e : ∀ i : ZMod 4, D.smooth s (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c then i + 1 else i - 1) := by
    intro i
    unfold smooth isOver
    split <;> rfl
  rw [e, e]
  exact congrArg (Prod.mk c) (key i (D.oddOver c) (s c))

/-- An arc of a resolution joins two different ends. -/
theorem smooth_ne_self (s : D.State) (x : D.Crossing × ZMod 4) : D.smooth s x ≠ x := by
  have h : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
  unfold smooth
  split
  · exact fun h' => (h x.2).1 (congrArg Prod.snd h')
  · exact fun h' => (h x.2).2 (congrArg Prod.snd h')

/-- An arc of a resolution stays at its crossing. -/
theorem smooth_fst (s : D.State) (x : D.Crossing × ZMod 4) : (D.smooth s x).1 = x.1 := by
  unfold smooth
  split <;> rfl

/-- The arcs of a resolution, as a permutation of the ends at the crossings. -/
def smoothPerm (s : D.State) : Perm (D.Crossing × ZMod 4) :=
  (D.smooth_involutive s).toPerm

/-- The permutation `smoothPerm s` sends an end to the other end of its arc of the resolution. -/
theorem smoothPerm_apply (s : D.State) (x : D.Crossing × ZMod 4) :
    D.smoothPerm s x = D.smooth s x :=
  rfl

/-- The pairs of ends joined by a resolution at the crossings of a list without repetitions may
be joined in turn. -/
theorem joinable_flatMap_smooth (s : D.State) :
    ∀ (cs : List D.Crossing), cs.Nodup → ∀ A : Set D.Dart,
      (∀ c ∈ cs, ∀ i, (Sum.inl (c, i) : D.Dart) ∉ A) →
      TemperleyLiebB.Joinable A (cs.flatMap fun c =>
        [((Sum.inl (c, 0) : D.Dart), (Sum.inl (D.smooth s (c, 0)) : D.Dart)),
          (Sum.inl (c, 2), Sum.inl (D.smooth s (c, 2)))]) := by
  have z01 : (0 : ZMod 4) ≠ 1 := by decide
  have z02 : (0 : ZMod 4) ≠ 2 := by decide
  have z03 : (0 : ZMod 4) ≠ 3 := by decide
  have z12 : (1 : ZMod 4) ≠ 2 := by decide
  have z13 : (1 : ZMod 4) ≠ 3 := by decide
  have z23 : (2 : ZMod 4) ≠ 3 := by decide
  intro cs
  induction cs with
  | nil => intro _ A _; trivial
  | cons c cs ih =>
    intro hcs A hA
    have hc : c ∉ cs := (List.nodup_cons.1 hcs).1
    have hA' : ∀ i, (Sum.inl (c, i) : D.Dart) ∉ A := hA c List.mem_cons_self
    have hrest : ∀ B : Set D.Dart, (∀ w ∈ B, w ∈ A ∨ ∃ i, w = Sum.inl (c, i)) →
        ∀ c' ∈ cs, ∀ i, (Sum.inl (c', i) : D.Dart) ∉ B := by
      intro B hB c' hc' i hi
      rcases hB _ hi with h | ⟨j, h⟩
      · exact hA c' (List.mem_cons_of_mem _ hc') i h
      · have : c' = c := congrArg Prod.fst (Sum.inl_injective h)
        exact hc (this ▸ hc')
    rw [List.flatMap_cons]
    rcases D.smooth_zero_two s c with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · rw [e0, e2]
      refine ⟨hA' 0, hA' 1, fun h => z01 (congrArg Prod.snd (Sum.inl_injective h)), ?_, ?_,
        fun h => z23 (congrArg Prod.snd (Sum.inl_injective h)), ih (List.nodup_cons.1 hcs).2 _
          (hrest _ ?_)⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z02.symm, z12.symm, hA' 2⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z03.symm, z13.symm, hA' 3⟩
      · intro w hw
        simp only [Set.mem_insert_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨3, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl hw
    · rw [e0, e2]
      refine ⟨hA' 0, hA' 3, fun h => z03 (congrArg Prod.snd (Sum.inl_injective h)), ?_, ?_,
        fun h => z12 (congrArg Prod.snd (Sum.inl_injective h)).symm, ih (List.nodup_cons.1 hcs).2 _
          (hrest _ ?_)⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z02.symm, z23, hA' 2⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z01.symm, z13, hA' 1⟩
      · intro w hw
        simp only [Set.mem_insert_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨3, rfl⟩
        · exact Or.inl hw

/-- The pairs of ends joined by a resolution may be joined in turn, starting from the arcs of the
diagram. -/
theorem joinable_joins (s : D.State) : TemperleyLiebB.Joinable (∅ : Set D.Dart) (D.joins s) :=
  D.joinable_flatMap_smooth s (List.finRange D.numCrossings) (List.nodup_finRange _) ∅
    (fun _ _ _ h => h)

/-- The points joined by a resolution are the ends at the crossings. -/
theorem pairPoints_joins (s : D.State) :
    TemperleyLiebB.pairPoints (D.joins s) = Set.range (Sum.inl : D.Crossing × ZMod 4 → D.Dart) := by
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  ext w
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨c, i⟩, rfl⟩
    have m0 : ((Sum.inl (c, 0) : D.Dart), (Sum.inl (D.smooth s (c, 0)) : D.Dart)) ∈ D.joins s :=
      List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_cons_self⟩
    have m2 : ((Sum.inl (c, 2) : D.Dart), (Sum.inl (D.smooth s (c, 2)) : D.Dart)) ∈ D.joins s :=
      List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rcases hi i with rfl | rfl | rfl | rfl
    · exact ⟨_, m0, Or.inl rfl⟩
    · rcases D.smooth_zero_two s c with ⟨e0, -⟩ | ⟨-, e2⟩
      · exact ⟨_, m0, Or.inr (congrArg Sum.inl e0.symm)⟩
      · exact ⟨_, m2, Or.inr (congrArg Sum.inl e2.symm)⟩
    · exact ⟨_, m2, Or.inl rfl⟩
    · rcases D.smooth_zero_two s c with ⟨-, e2⟩ | ⟨e0, -⟩
      · exact ⟨_, m2, Or.inr (congrArg Sum.inl e2.symm)⟩
      · exact ⟨_, m0, Or.inr (congrArg Sum.inl e0.symm)⟩

/-- The number of pairs of ends joined by a resolution. -/
theorem length_joins (s : D.State) : (D.joins s).length = 2 * D.numCrossings := by
  simp [joins, List.length_flatMap, mul_comm]

/-- The curves of a resolution pair the end points of the diagram, the ends at the crossings
being the retired points. -/
theorem isPairing_resolve (s : D.State) :
    TemperleyLiebB.IsPairing (D.resolve s).1
      (Set.range (Sum.inl : D.Crossing × ZMod 4 → D.Dart)) := by
  have hpair : TemperleyLiebB.IsPairing D.edge (∅ : Set D.Dart) :=
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
  have h := TemperleyLiebB.isPairing_foldl_joinStep (D.joins s) D.edge D.loops ∅ hpair
    (D.joinable_joins s)
  rwa [Set.empty_union, pairPoints_joins] at h

/-- The curves of a resolution leave the ends at the crossings as fixed points. -/
theorem resolve_inl (s : D.State) (x : D.Crossing × ZMod 4) :
    (D.resolve s).1 (Sum.inl x) = Sum.inl x :=
  ((D.isPairing_resolve s).2 _).2 ⟨x, rfl⟩

/-- The curve of a resolution that starts at an end point ends at its partner. -/
theorem resolve_inr (s : D.State) (p : Fin a ⊕ Fin b) :
    (D.resolve s).1 (Sum.inr p) = Sum.inr (D.partner s p) := by
  have hP := D.isPairing_resolve s
  rcases h : (D.resolve s).1 (Sum.inr p) with x | q
  · have h1 : (D.resolve s).1 ((D.resolve s).1 (Sum.inr p)) = Sum.inr p := hP.1 _
    rw [h, D.resolve_inl] at h1
    cases h1
  · unfold partner
    rw [h]
    rfl

/-- The partner of the partner of an end point is the end point. -/
theorem partner_partner (s : D.State) (p : Fin a ⊕ Fin b) : D.partner s (D.partner s p) = p := by
  have h := (D.isPairing_resolve s).1 (Sum.inr p)
  rw [D.resolve_inr, D.resolve_inr] at h
  exact Sum.inr_injective h

/-- The partner of an end point is another end point. -/
theorem partner_ne (s : D.State) (p : Fin a ⊕ Fin b) : D.partner s p ≠ p := by
  intro h
  have h1 := D.resolve_inr s p
  rw [h] at h1
  obtain ⟨x, hx⟩ := ((D.isPairing_resolve s).2 _).1 h1
  cases hx

/-- The pairing of the end points by the curves of a resolution, as a permutation. -/
def partnerPerm (s : D.State) : Perm (Fin a ⊕ Fin b) :=
  Function.Involutive.toPerm (D.partner s) (D.partner_partner s)

/-- **The closed curves of a resolution closed up.**  Let `κ` be any permutation of the end
points of the diagram.  Twice the number of closed curves of a resolution `s`, plus the number of
cycles of `κ` composed with the pairing of the end points by the curves of `s`, is twice the
number of closed components without crossings plus the number of cycles of the permutation of
the darts that follows an arc of the diagram and then, at a crossing, the arc of the resolution
and, at an end point, `κ`. -/
theorem two_mul_numCircles_add_numCycles (s : D.State) (κ : Perm (Fin a ⊕ Fin b)) :
    2 * D.numCircles s + Diagram.numCycles (κ * D.partnerPerm s) =
      2 * D.loops + Diagram.numCycles (Perm.sumCongr (D.smoothPerm s) κ * D.edgePerm) := by
  classical
  have hpair : TemperleyLiebB.IsPairing (⇑D.edgePerm) (∅ : Set D.Dart) :=
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
  have hres := D.isPairing_resolve s
  have key := TemperleyLiebB.card_cycles_foldl_joinStep_of_agree (D.joins s) D.edgePerm
    (Perm.sumCongr (D.smoothPerm s) κ) D.loops ∅ hpair (D.joinable_joins s)
    (fun y hy => by
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨rfl, congrArg Sum.inl (D.smooth_involutive s _)⟩
      · exact ⟨rfl, congrArg Sum.inl (D.smooth_involutive s _)⟩)
    (Perm.sumCongr 1 κ)
    (fun w hw => by
      rw [pairPoints_joins] at hw
      obtain ⟨x, rfl⟩ := hw
      rfl)
    (fun w hw => by
      rw [pairPoints_joins] at hw
      rcases w with x | p
      · exact (hw ⟨x, rfl⟩).elim
      · rfl)
    (Perm.sumCongr 1 (D.partnerPerm s))
    (fun w => by
      rcases w with x | p
      · exact (D.resolve_inl s x).symm
      · exact (D.resolve_inr s p).symm)
  have e1 : Perm.sumCongr (1 : Perm (D.Crossing × ZMod 4)) κ * Perm.sumCongr 1 (D.partnerPerm s) =
      Perm.sumCongr 1 (κ * D.partnerPerm s) := by
    ext w
    rcases w with x | p <;> rfl
  have hc : Fintype.card (D.Crossing × ZMod 4) = 4 * D.numCrossings := by
    simp [Crossing, Fintype.card_prod, ZMod.card, Nat.mul_comm]
  rw [e1, ← Diagram.numCycles_eq_natCard, ← Diagram.numCycles_eq_natCard,
    Diagram.numCycles_sumCongr, Diagram.numCycles_one, hc, D.length_joins] at key
  have e2 : (D.joins s).foldl TemperleyLiebB.joinStep (⇑D.edgePerm, D.loops) = D.resolve s := rfl
  rw [e2] at key
  unfold numCircles
  omega

/-- **The closed curves of a resolution closed up by a pairing.**  Let `κ` be a pairing of the
end points of the diagram.  The closed curves of a resolution `s`, together with the closed
curves that the pairing of the end points by the curves of `s` forms with `κ`, are as many as the
closed components without crossings together with the closed curves of the diagram closed up:
the classes of the darts under the arcs of the diagram, the arcs of the resolution at the
crossings and `κ` at the end points. -/
theorem numCircles_add_numCircles (s : D.State) (κ : Perm (Fin a ⊕ Fin b))
    (hκ : ∀ p, κ (κ p) = p) (hκf : ∀ p, κ p ≠ p) :
    D.numCircles s + StateCircles.numCircles (D.partner s) (⇑κ) =
      D.loops + StateCircles.numCircles D.edge (Sum.map (D.smooth s) (⇑κ)) := by
  have h := D.two_mul_numCircles_add_numCycles s κ
  have h1 := Diagram.numCycles_mul_eq (α := D.partnerPerm s) (τ := κ) (D.partner_partner s)
    (D.partner_ne s) hκ hκf
  have h2 := Diagram.numCycles_mul_eq (α := D.edgePerm) (τ := Perm.sumCongr (D.smoothPerm s) κ)
    D.edge_edge D.edge_ne
    (fun w => by
      rcases w with x | p
      · exact congrArg Sum.inl (D.smooth_involutive s x)
      · exact congrArg Sum.inr (hκ p))
    (fun w hw => by
      rcases w with x | p
      · exact D.smooth_ne_self s x (Sum.inl_injective hw)
      · exact hκf p (Sum.inr_injective hw))
  have e1 : StateCircles.numCircles (⇑(D.partnerPerm s)) (⇑κ) =
      StateCircles.numCircles (D.partner s) (⇑κ) := rfl
  have e2 : StateCircles.numCircles (⇑D.edgePerm) (⇑(Perm.sumCongr (D.smoothPerm s) κ)) =
      StateCircles.numCircles D.edge (Sum.map (D.smooth s) (⇑κ)) := rfl
  rw [h1, h2, e1, e2] at h
  omega

end RawPD

end TangleB

namespace StateSum

open LaurentPolynomial

/-- A nonzero Laurent polynomial has a highest exponent. -/
theorem exists_top_coeff {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ d : ℤ, f.coeff d ≠ 0 ∧ ∀ k, d < k → f.coeff k = 0 := by
  have hs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hf (LaurentPolynomial.ext_iff.2 fun k => by simp [h])
  refine ⟨f.coeff.support.max' hs, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), fun k hk => ?_⟩
  by_contra h
  exact absurd (Finset.le_max' _ k (Finsupp.mem_support_iff.2 h)) (not_le.2 hk)

/-- Multiplying by `q + q⁻¹` adds the coefficients one step below and one step above. -/
theorem coeff_T_add_T_neg_mul (f : ℤ[T;T⁻¹]) (k : ℤ) :
    ((T 1 + T (-1)) * f).coeff k = f.coeff (k - 1) + f.coeff (k + 1) := by
  rw [add_mul, AddMonoidAlgebra.coeff_add]
  simp only [Finsupp.coe_add, Pi.add_apply, coeff_T_mul, sub_neg_eq_add]

/-- Multiplying a Laurent polynomial with exponents at most `d` by the `m`-th power of `q + q⁻¹`
gives exponents at most `d + m`, and the coefficient of `T ^ (d + m)` is that of `T ^ d`. -/
theorem coeff_T_add_T_neg_pow_mul_top (f : ℤ[T;T⁻¹]) (d : ℤ) (hf : ∀ k, d < k → f.coeff k = 0)
    (m : ℕ) :
    (∀ k, d + (m : ℤ) < k → ((T 1 + T (-1)) ^ m * f).coeff k = 0) ∧
      ((T 1 + T (-1)) ^ m * f).coeff (d + (m : ℤ)) = f.coeff d := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro k hk
      rw [pow_succ', mul_assoc, coeff_T_add_T_neg_mul,
        ih1 (k - 1) (by push_cast at hk; linarith), ih1 (k + 1) (by push_cast at hk; linarith)]
      simp
    · rw [pow_succ', mul_assoc, coeff_T_add_T_neg_mul]
      have e1 : d + ((m + 1 : ℕ) : ℤ) - 1 = d + (m : ℤ) := by push_cast; ring
      rw [e1, ih2, ih1 _ (by push_cast; linarith)]
      ring

/-- **The pairing of pairings is nondegenerate.**  Let `S` be a set of permutations of a finite
set and `X` a family of Laurent polynomials indexed by the permutations, zero outside the
pairings (the involutions without fixed points) in `S`.  If for every pairing `κ` in `S` the sum
of `X ρ * (q + q⁻¹) ^ c(ρ, κ)` vanishes, where `c(ρ, κ)` is the number of closed curves obtained
by drawing `ρ` and `κ` on the two sides of a line, then `X` vanishes. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {E : Type*} [Fintype E] [DecidableEq E]
    (S : Set (Perm E)) (X : Perm E → ℤ[T;T⁻¹])
    (hX : ∀ ρ, X ρ ≠ 0 → ρ ∈ S ∧ (∀ x, ρ (ρ x) = x) ∧ ∀ x, ρ x ≠ x)
    (h : ∀ κ ∈ S, (∀ x, κ (κ x) = x) → (∀ x, κ x ≠ x) →
      ∑ ρ, X ρ * (T 1 + T (-1)) ^ StateCircles.numCircles (⇑ρ) (⇑κ) = 0) (ρ : Perm E) :
    X ρ = 0 := by
  classical
  by_contra hne
  let top : Perm E → ℤ := fun ρ => if h : X ρ ≠ 0 then (exists_top_coeff h).choose else 0
  have htop : ∀ ρ (h : X ρ ≠ 0), (X ρ).coeff (top ρ) ≠ 0 ∧ ∀ k, top ρ < k → (X ρ).coeff k = 0 := by
    intro ρ h
    have := (exists_top_coeff h).choose_spec
    simpa only [top, dif_pos h] using this
  obtain ⟨ρ₀, hρ₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ρ => X ρ ≠ 0) top
    ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
  have h0 : X ρ₀ ≠ 0 := (Finset.mem_filter.1 hρ₀).2
  obtain ⟨hS0, i0, f0⟩ := hX ρ₀ h0
  have hg0 := (StateCircles.two_mul_numCircles_eq_iff i0 f0 i0 f0).2 rfl
  have hsum := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (top ρ₀ +
    (StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) : ℤ))) (h ρ₀ hS0 i0 f0)
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single ρ₀] at hsum
  · rw [mul_comm, (coeff_T_add_T_neg_pow_mul_top _ _ (htop ρ₀ h0).2 _).2] at hsum
    exact (htop ρ₀ h0).1 hsum
  · intro ρ' _ hρ'
    by_cases h' : X ρ' = 0
    · simp [h']
    · obtain ⟨-, i', f'⟩ := hX ρ' h'
      have hle := StateCircles.two_mul_numCircles_le i' f' i0 f0
      have hneq : 2 * StateCircles.numCircles (⇑ρ') (⇑ρ₀) ≠ Fintype.card E := fun e =>
        hρ' ((StateCircles.two_mul_numCircles_eq_iff i' f' i0 f0).1 e).symm
      have hlt : StateCircles.numCircles (⇑ρ') (⇑ρ₀) < StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) := by
        omega
      have htl : top ρ' ≤ top ρ₀ := hmax ρ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      rw [mul_comm]
      refine (coeff_T_add_T_neg_pow_mul_top _ (top ρ₀)
        (fun k hk => (htop ρ' h').2 k (lt_of_le_of_lt htl hk)) _).1 _ ?_
      have : (StateCircles.numCircles (⇑ρ') (⇑ρ₀) : ℤ) < StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) := by
        exact_mod_cast hlt
      linarith
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end StateSum
