import Canon.Lemmas.WFoam.TailCap

/-!
# The two terms of the unzip of a capped strand with an arrow tail are independent

On two capped strands and a third strand, take one arrow with its head on the third strand.
Its tail can be put on the first capped strand or on the second, next to the cap: these are
the two terms of the unzip of a capped strand that carries an arrow tail. Over a field of
characteristic zero the two classes are linearly independent in the space of arrow diagrams
on foam skeleta (`ArrowSpace.two_caps_tail_independent`); in particular neither vanishes.

As in `TailCap`, the classes are told apart by the linear forms `ArrowFlow.capForm`, which
vanish on the subspace that is divided out. For the pair of functions `ArrowFlow.twoCapsFlow`
whose tails have the value `1` on one of the capped strands and `0` on the other, the form
takes the value `2` on the diagram with its tail on this strand and the value `0` on the
other diagram (`ArrowFlow.Ws_twoCapsTail`).
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-- Changing the sign at caps does not change the values at the tangle ends. -/
theorem flipCaps_tangle (S : Finset ℕ) (θ : End → K × K) (i : ℕ) :
    flipCaps S θ (End.tangle i) = θ (End.tangle i) :=
  Prod.ext (one_mul _) rfl

/-- The diagram on two capped strands and a third strand with one arrow, whose head is on
the third strand and whose tail is on the first capped strand if `b` is true, and on the
second capped strand otherwise. -/
def twoCapsTail (b : Bool) : Diagram Unit :=
  Diagram.mk 4 [] 2 [(End.tangle 0, if b then [Mark.over 0] else [], End.cap 1),
    (End.tangle 1, if b then [] else [Mark.over 0], End.cap 0),
    (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]

open Classical in
/-- The weight of an arrow from one of two capped strands to a third strand: zero unless
the second components of the pair of functions vanish at the two caps and the pair of
functions is constant along the three strands; then the product of the value of the tails
on the capped strand that carries the tail and of the value of the heads on the third
strand. -/
theorem Vc_twoCapsTail (θ : End → K × K) (b : Bool) :
    Vc θ (twoCapsTail b) =
      if ((θ (End.cap 0)).2 = 0 ∧ (θ (End.cap 1)).2 = 0) ∧ θ (End.cap 1) = θ (End.tangle 0) ∧
          θ (End.cap 0) = θ (End.tangle 1) ∧ θ (End.tangle 3) = θ (End.tangle 2) then
        (θ (End.tangle (if b then 0 else 1))).1 * (θ (End.tangle 2)).2 else 0 := by
  have hv : (twoCapsTail b).Valid := by cases b <;> decide
  have hk : KirL θ (twoCapsTail b).vertices.length (twoCapsTail b).strands :=
    fun v hv => absurd hv (Nat.not_lt_zero v)
  have hc : CapL θ (twoCapsTail b).caps ↔ (θ (End.cap 0)).2 = 0 ∧ (θ (End.cap 1)).2 = 0 := by
    constructor
    · intro h
      exact ⟨h 0 Nat.zero_lt_two, h 1 Nat.one_lt_two⟩
    · rintro ⟨h0, h1⟩ c hc
      have hc' : c < 2 := hc
      interval_cases c
      · exact h0
      · exact h1
  have hf : SFlow θ (twoCapsTail b).vertices (twoCapsTail b).strands ↔
      θ (End.cap 1) = θ (End.tangle 0) ∧ θ (End.cap 0) = θ (End.tangle 1) ∧
        θ (End.tangle 3) = θ (End.tangle 2) := by
    have hs : (twoCapsTail b).strands = [(End.tangle 0, if b then [Mark.over 0] else [], End.cap 1),
        (End.tangle 1, if b then [] else [Mark.over 0], End.cap 0),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] := rfl
    have hvs : (twoCapsTail b).vertices = [] := rfl
    rw [hs, hvs]
    unfold SFlow
    rw [List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
    cases b <;> simp [chi, Prod.ext_iff]
  have hw : SWt θ (twoCapsTail b).vertices (twoCapsTail b).strands =
      (θ (End.tangle (if b then 0 else 1))).1 * (θ (End.tangle 2)).2 := by
    cases b <;> simp [SWt, twoCapsTail]
  unfold Vc
  by_cases h : ((θ (End.cap 0)).2 = 0 ∧ (θ (End.cap 1)).2 = 0) ∧
      θ (End.cap 1) = θ (End.tangle 0) ∧ θ (End.cap 0) = θ (End.tangle 1) ∧
        θ (End.tangle 3) = θ (End.tangle 2)
  · rw [if_pos h, if_pos ⟨hv, hc.2 h.1, rfl, hk, hf.2 h.2⟩, hw]
  · rw [if_neg h, if_neg fun h' => h ⟨hc.1 h'.2.1, hf.1 h'.2.2.2.2⟩]

/-- A pair of functions that sees the arrows with their tail on one of the two capped
strands, the first if `b` is true and the second otherwise: tails have the value `1` on
this capped strand and `0` elsewhere, and heads have the value `0` on the two capped
strands and `1` elsewhere. -/
def twoCapsFlow (K : Type*) [Field K] (b : Bool) : End → K × K
  | End.tangle i => if i = (if b then 0 else 1) then (1, 0) else if i < 2 then (0, 0) else (0, 1)
  | End.leg _ _ => (0, 1)
  | End.cap c => if c = (if b then 1 else 0) then (1, 0) else (0, 0)

/-- The pair of functions at a tangle end. -/
theorem twoCapsFlow_tangle (b : Bool) (i : ℕ) :
    twoCapsFlow K b (End.tangle i) =
      if i = (if b then 0 else 1) then (1, 0) else if i < 2 then (0, 0) else (0, 1) := rfl

/-- The pair of functions at a cap. -/
theorem twoCapsFlow_cap (b : Bool) (c : ℕ) :
    twoCapsFlow K b (End.cap c) = if c = (if b then 1 else 0) then (1, 0) else (0, 0) := rfl

/-- Over a field in which `2 ≠ 0`, the weight of the arrow with its tail on the capped
strand that the pair of functions sees, after a change of sign at the caps of `S`: it is
`1` if the cap of this strand is not in `S`, and zero otherwise. -/
theorem Vc_flipCaps_twoCapsFlow_self (h2 : (2 : K) ≠ 0) (b : Bool) (S : Finset ℕ) :
    Vc (flipCaps S (twoCapsFlow K b)) (twoCapsTail b) =
      if (if b then 1 else 0) ∈ S then 0 else 1 := by
  have hne : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  rw [Vc_twoCapsTail]
  simp only [flipCaps_tangle]
  cases b <;> by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;>
    simp [flipCaps, capSign, twoCapsFlow_tangle, twoCapsFlow_cap, h0, h1, hne]

/-- The weight of the arrow with its tail on the capped strand that the pair of functions
does not see is zero, after every change of sign at the caps. -/
theorem Vc_flipCaps_twoCapsFlow_not (b : Bool) (S : Finset ℕ) :
    Vc (flipCaps S (twoCapsFlow K (!b))) (twoCapsTail b) = 0 := by
  have h0 : (flipCaps S (twoCapsFlow K (!b)) (End.tangle (if b then 0 else 1))).1 = 0 := by
    rw [flipCaps_tangle]
    cases b <;> simp [twoCapsFlow_tangle]
  rw [Vc_twoCapsTail, h0, zero_mul, ite_self]

/-- Over a field in which `2 ≠ 0`, the sum of the weights over the changes of sign at the
caps, for the arrow with its tail on one of the two capped strands: it is `2` if the pair
of functions sees this strand, and zero if it sees the other one. -/
theorem Ws_twoCapsTail (h2 : (2 : K) ≠ 0) (b b' : Bool) :
    Ws (twoCapsFlow K b') (twoCapsTail b) = if b' = b then 2 else 0 := by
  have hp : (Finset.range 2).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  unfold Ws
  change ∑ S ∈ (Finset.range 2).powerset, Vc (flipCaps S (twoCapsFlow K b')) (twoCapsTail b) = _
  by_cases hb : b' = b
  · subst hb
    rw [if_pos rfl, hp]
    simp only [Vc_flipCaps_twoCapsFlow_self h2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    cases b' <;> norm_num
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    rw [if_neg hb, hb']
    exact Finset.sum_eq_zero fun S _ => Vc_flipCaps_twoCapsFlow_not b S

end ArrowFlow

namespace ArrowSpace

open ArrowFlow

/-- Over a field of characteristic zero, the two arrows from one of two capped strands to a
third strand, with the tail next to the cap on the first or on the second capped strand,
are linearly independent in the space of arrow diagrams: these are the two terms of the
unzip of a capped strand that carries an arrow tail. -/
theorem two_caps_tail_independent (K : Type*) [Field K] [CharZero K] (o : Bool) (a b : K)
    (h : a • ArrowSpace.of K o (Diagram.mk 4 [] 2 [(End.tangle 0, [], End.cap 1),
        (End.tangle 1, [Mark.over 0], End.cap 0),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) +
      b • ArrowSpace.of K o (Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 0], End.cap 1),
        (End.tangle 1, [], End.cap 0),
        (End.tangle 2, [Mark.under 0], End.tangle 3)] [] [()]) = 0) :
    a = 0 ∧ b = 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hmem : a • Finsupp.single (twoCapsTail false) (1 : K) +
      b • Finsupp.single (twoCapsTail true) (1 : K) ∈ ArrowSpace.ideal K o :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  have key : ∀ b' : Bool, a * (if b' = false then (2 : K) else 0) +
      b * (if b' = true then (2 : K) else 0) = 0 := by
    intro b'
    have h0 := capForm_eq_zero_of_mem_ideal h2 o (twoCapsFlow K b') hmem
    rw [map_add, map_smul, map_smul, capForm_single, capForm_single, one_mul, one_mul,
      Ws_twoCapsTail h2, Ws_twoCapsTail h2, smul_eq_mul, smul_eq_mul] at h0
    exact h0
  have ha := key false
  have hb := key true
  simp only [if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, mul_zero, add_zero,
    zero_add] at ha hb
  exact ⟨(mul_eq_zero.1 ha).resolve_right h2, (mul_eq_zero.1 hb).resolve_right h2⟩

end ArrowSpace

end WFoamB
