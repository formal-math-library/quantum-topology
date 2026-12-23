/-
The signs of the crossings of a sweep.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Basic
import Canon.Lemmas.QuantumInvariant.Proofs.SweepStateSum.Value
import Mathlib.Data.ZMod.Basic

/-!
# The signs of the crossings of a sweep

A picture of closed curves is swept from the bottom.  A function of two edges that is additive at
the crossings and constant along the extrema, summed over the pairs of edges on a line, changes by
its values at the crossings and at the extrema.  Modulo two this shows that the signs of a colouring
of the edges by letters cancel, and that two different curves cross an even number of times.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.prod_neg_one_pow_cross`: the signs of a colouring by letters
  cancel.
* `Canon.BeadCalculus.Sweep.Steps.prod_neg_one_pow_curves`: signs that depend on the two curves
  cancel.
-/

noncomputable section

open Finset

namespace Canon.BeadCalculus.Sweep

open SlicedTangle QuantumGroup QuantumGroup.ExteriorWebs

section Pairs

variable {X M : Type*} [AddCommMonoid M] (g : X → X → M)

/-- The sum of a function over the pairs of entries of a list, taken in their order. -/
def pairSum : List X → M
  | [] => 0
  | x :: L => (L.map (g x)).sum + pairSum L

theorem pairSum_append_cons_cons (a b : X) (R : List X) : ∀ A : List X,
    pairSum g (A ++ a :: b :: R) = pairSum g (A ++ R) + g a b +
      (A.map fun x => g x a + g x b).sum + (R.map fun x => g a x + g b x).sum
  | [] => by
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      List.sum_map_add]
    abel
  | y :: A => by
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, pairSum_append_cons_cons a b R A]
    abel

/-- A crossing turned by a right angle has the same sign: the edges `a b` below it and `c e` above
it become `c a` and `e b`. -/
theorem turned_crossing {g : X → X → ZMod 2} {s : ZMod 2} {a b c e : X}
    (h : (∀ x, g x a + g x b = g x c + g x e ∧ g a x + g b x = g c x + g e x) ∧
      g a a = g e e ∧ g b b = g c c ∧ g a b + g c e = s) :
    (∀ x, g x c + g x a = g x e + g x b ∧ g c x + g a x = g e x + g b x) ∧
      g c c = g b b ∧ g a a = g e e ∧ g c a + g e b = s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun x => ?_, h₃.symm, h₂, ?_⟩
  · have := h₁ x
    grind
  · have := h₁ b
    have := h₁ c
    grind

end Pairs

section Letters

variable {I : Type*} [LinearOrder I]

theorem cross_union_add_cross_inter_left (S S' T : Finset I) :
    cross (S ∪ S') T + cross (S ∩ S') T = cross S T + cross S' T := by
  simp only [cross, union_product, inter_product, filter_union, filter_inter_distrib,
    card_union_add_card_inter]

theorem cross_union_add_cross_inter_right (S T T' : Finset I) :
    cross S (T ∪ T') + cross S (T ∩ T') = cross S T + cross S T' := by
  simp only [cross, product_union, product_inter, filter_union, filter_inter_distrib,
    card_union_add_card_inter]

theorem cross_self (S : Finset I) : cross S S = S.card.choose 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S hx ih =>
    have hxS : x ∉ S := fun h => (hx x h).false
    rw [cross_insert_left hxS, cross_insert_right _ hxS, cross_insert_right _ hxS, ih,
      card_insert_of_notMem hxS, cross_singleton, cross_singleton_left, cross_singleton_right,
      filter_true_of_mem hx, filter_false_of_mem fun y hy => (hx y hy).not_gt,
      Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    simp

end Letters

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} {P : Picture N C} [DecidableEq C]
  {w : List (Slice (Fin n) (NoCoupon (Fin n)))}

omit [DecidableEq C] in
/-- The two edges at an extremum. -/
theorem Picture.eq_or_eq_of_turn {P : Picture N C} {a b p : Ev N}
    (h : P.lower a = p ∧ P.lower b = p ∨ P.upper a = p ∧ P.upper b = p) (hu : P.up b = !P.up a) :
    a = p ∧ b = predEv p ∨ a = predEv p ∧ b = p := by
  simp only [lower, upper, hu] at h
  cases ha : P.up a <;> simp only [ha, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  exacts [.inr ⟨eq_predEv h, h'⟩, .inl ⟨h, eq_predEv h'⟩, .inl ⟨h, eq_predEv h'⟩,
    .inr ⟨eq_predEv h, h'⟩]

/-- The direction changes at the extrema. -/
theorem Steps.up_predEv_of_kind_eq_none {L : List (Ev N)} {B : Finset (Ev N)} {D : Finset C}
    (h : Steps P w L B D) : ∀ e ∈ B, P.kind e = none → P.up (predEv e) = !P.up e := by
  induction h with
  | nil => simp
  | cross _ _ _ _ _ hka hkb _ _ _ _ _ _ ih =>
    intro e he hk
    rw [mem_insert, mem_insert] at he
    obtain rfl | rfl | he := he
    exacts [by simp [hka] at hk, by simp [hkb] at hk, ih e he hk]
  | @cup w A R B D a b _ _ hb hu _ _ _ _ ih =>
    intro e he hk
    obtain rfl | he := mem_insert.1 he
    · rcases Picture.eq_or_eq_of_turn (.inl ⟨rfl, hb⟩) hu with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [← h', ← h, hu]
      · rw [← h, ← h', hu, Bool.not_not]
    · exact ih e he hk
  | @cap w A R B D a b _ _ hb hu _ _ ih =>
    intro e he hk
    obtain rfl | he := mem_insert.1 he
    · rcases Picture.eq_or_eq_of_turn (.inr ⟨rfl, hb⟩) hu with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [← h', ← h, hu]
      · rw [← h, ← h', hu, Bool.not_not]
    · exact ih e he hk

variable [Fintype C] (h : Steps P w [] univ univ)

include h in
/-- Every curve has an even number of extrema. -/
theorem Steps.sum_extrema (t : Fin n → ZMod 2) : ∑ e with P.kind e = none, t e.1 = 0 := by
  have h₁ (e : Ev N) : (if P.kind e = none then t e.1 else 0) =
      (if P.up e then t e.1 else 0) + if P.up (predEv e) then t (predEv e).1 else 0 := by
    change _ = _ + if P.up (predEv e) then t e.1 else 0
    cases hk : P.kind e with
    | none =>
      rw [h.up_predEv_of_kind_eq_none e (mem_univ _) hk]
      cases P.up e <;> simp
    | some q =>
      rw [(h.passage e (mem_univ _) q.1 q.2 hk).2.1, CharTwo.add_self_eq_zero]
      simp
  rw [sum_filter, sum_congr rfl fun e _ => h₁ e, sum_add_distrib]
  exact (congrArg _ (Equiv.sum_comp (Equiv.sigmaCongrRight fun i => (finRotate (N i)).symm)
    fun e : Ev N => if P.up e then t e.1 else 0)).trans (CharTwo.add_self_eq_zero _)

variable {l r : C → Ev N} {ε : C → Bool} (hl : ∀ c, P.kind (l c) = some (c, ε c))
  (hr : ∀ c, P.kind (r c) = some (c, !ε c))
  (ho : ∀ c, P.leftOver c = (ε c == (P.up (l c) == P.up (r c))))

include h hl hr ho in
/-- **Sums over pairs of edges.**  Let `g` be a function of two edges that is additive at the
crossings and constant along the extrema, and let its values at a pair of equal edges depend only
on the curve.  Then its values at the crossings cancel. -/
theorem Steps.sum_crossings (g : Ev N → Ev N → ZMod 2)
    (h₁ : ∀ c x, g x (predEv (l c)) + g x (predEv (r c)) = g x (r c) + g x (l c))
    (h₂ : ∀ c x, g (predEv (l c)) x + g (predEv (r c)) x = g (r c) x + g (l c) x)
    (h₃ : ∀ e x, P.kind e = none → g x e = g x (predEv e))
    (h₄ : ∀ e x, P.kind e = none → g e x = g (predEv e) x)
    (t : Fin n → ZMod 2) (h₅ : ∀ e, g e e = t e.1) :
    ∑ c, (g (predEv (l c)) (predEv (r c)) + g (r c) (l c)) = 0 := by
  have key {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
      {D : Finset C} (h' : Steps P w L B D) : pairSum g L =
        ∑ c ∈ D, (g (predEv (l c)) (predEv (r c)) + g (r c) (l c)) +
          ∑ e ∈ B with P.kind e = none, t e.1 := by
    have turn {a b p : Ev N} (hp : P.kind p = none)
        (h : P.lower a = p ∧ P.lower b = p ∨ P.upper a = p ∧ P.upper b = p)
        (hu : P.up b = !P.up a) (A R : List (Ev N)) :
        pairSum g (A ++ a :: b :: R) = pairSum g (A ++ R) + t p.1 := by
      have h₆ (x : Ev N) : g x a = g x b ∧ g a x = g b x := by
        rcases Picture.eq_or_eq_of_turn h hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨h₃ _ x hp, h₄ _ x hp⟩, ⟨(h₃ _ x hp).symm, (h₄ _ x hp).symm⟩]
      have h₇ : g a b = t p.1 := by
        rcases Picture.eq_or_eq_of_turn h hu with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [(h₆ a).1.symm.trans (h₅ a), (h₆ b).2.trans (h₅ b)]
      rw [pairSum_append_cons_cons, h₇]
      simp [h₆, CharTwo.add_self_eq_zero]
    induction h' with
    | nil => simp [pairSum]
    | @cup w A R B D a b _ hpB hb hu hk _ _ _ ih =>
      rw [turn hk (.inl ⟨rfl, hb⟩) hu, ih, filter_insert, if_pos hk, sum_insert (by simp [hpB])]
      ring
    | @cap w A R B D a b _ hpB hb hu hk _ ih =>
      rw [turn hk (.inr ⟨rfl, hb⟩) hu] at ih
      rw [filter_insert, if_pos hk, sum_insert (by simp [hpB])]
      linear_combination ih - CharTwo.add_self_eq_zero (t (P.upper a).1)
    | @cross w A R B D a b a' b' c _ hpB hqB hpq hc hka hkb ha hb hua hub _ _ ih =>
      have hp {e e' : Ev N} {o : Bool} (he : P.kind e = some (c, o))
          (he' : P.kind e' = some (c, o)) : e = e' :=
        (h.passage e' (mem_univ _) c o he').2.2 e (mem_univ _) he
      have h₆ : (∀ x, g x a + g x b = g x b' + g x a' ∧ g a x + g b x = g b' x + g a' x) ∧
          g a a = g a' a' ∧ g b b = g b' b' ∧
            g a b + g b' a' = g (predEv (l c)) (predEv (r c)) + g (r c) (l c) := by
        have ea := Picture.below_upper ha hua
        have eb := Picture.below_upper hb hub
        have h₇ := turned_crossing ⟨fun x => ⟨h₁ c x, h₂ c x⟩, (h₅ (predEv (l c))).trans
          (h₅ (l c)).symm, (h₅ (predEv (r c))).trans (h₅ (r c)).symm, rfl⟩
        rw [ho] at hka hkb
        by_cases hu : P.up (l c) = P.up (r c)
        · rw [show P.upper a = l c from hp (by simpa [hu] using hka) (hl c)] at ea
          rw [show P.upper b = r c from hp (by simpa [hu] using hkb) (hr c)] at eb
          cases hr' : P.up (r c) <;>
            simp only [Picture.below, Picture.above, hu, hr', Bool.false_eq_true, if_true,
              if_false] at ea eb <;>
            rw [← ea.1, ← ea.2, ← eb.1, ← eb.2]
          · exact turned_crossing h₇
          · exact turned_crossing (turned_crossing (turned_crossing h₇))
        · rw [show P.upper a = r c from hp (by simpa [beq_false_of_ne hu] using hka) (hr c)] at ea
          rw [show P.upper b = l c from hp (by simpa [beq_false_of_ne hu] using hkb) (hl c)] at eb
          rw [← ne_eq, ← Bool.eq_not] at hu
          cases hr' : P.up (r c) <;>
            simp only [Picture.below, Picture.above, hu, hr', Bool.false_eq_true, Bool.not_true,
              Bool.not_false, if_true, if_false] at ea eb <;>
            rw [← ea.1, ← ea.2, ← eb.1, ← eb.2]
          · exact h₇
          · exact turned_crossing (turned_crossing h₇)
      rw [filter_insert, if_neg (by simp [hka]), filter_insert, if_neg (by simp [hkb]),
        sum_insert hc, ← h₆.2.2.2]
      rw [pairSum_append_cons_cons] at ih ⊢
      simp only [h₆.1] at ih
      linear_combination ih - CharTwo.add_self_eq_zero (g a b)
  have h₆ := key h
  rw [h.sum_extrema, add_zero] at h₆
  exact h₆.symm

variable {R : Type*} [CommMonoid R] [HasDistribNeg R]

include h hl hr ho in
/-- **The signs of a colouring by letters cancel.**  Let the edges be coloured by sets of letters,
all edges of one curve by equally many, so that the sets change only at crossings and the letters
at a crossing are kept. -/
theorem Steps.prod_neg_one_pow_cross {I : Type*} [LinearOrder I] {μ : Ev N → Finset I}
    {a : Fin n → ℕ} (hμ : ∀ e, (μ e).card = a e.1)
    (hμ' : ∀ e, P.kind e = none → μ e = μ (predEv e))
    (hc : ∀ c, μ (predEv (l c)) ∪ μ (predEv (r c)) = μ (r c) ∪ μ (l c) ∧
      μ (predEv (l c)) ∩ μ (predEv (r c)) = μ (r c) ∩ μ (l c)) :
    ∏ c, (-1 : R) ^ (ExteriorWebs.cross (μ (predEv (l c))) (μ (predEv (r c))) +
      ExteriorWebs.cross (μ (r c)) (μ (l c))) = 1 := by
  rw [prod_pow_eq_pow_sum]
  refine ((ZMod.natCast_eq_zero_iff_even).1 ?_).neg_one_pow
  push_cast
  refine h.sum_crossings hl hr ho (fun e e' => (ExteriorWebs.cross (μ e) (μ e') : ZMod 2))
    (fun c x => ?_) (fun c x => ?_) (fun e x he => by rw [hμ' e he])
    (fun e x he => by rw [hμ' e he]) (fun i => ((a i).choose 2 : ZMod 2))
    fun e => by rw [cross_self, hμ]
  · norm_cast
    rw [← cross_union_add_cross_inter_right, (hc c).1, (hc c).2, cross_union_add_cross_inter_right]
  · norm_cast
    rw [← cross_union_add_cross_inter_left, (hc c).1, (hc c).2, cross_union_add_cross_inter_left]

include h hl hr ho in
/-- **Two curves cross an even number of times.**  Signs at the crossings that depend only on the
two curves, and are positive if the curves are the same, cancel. -/
theorem Steps.prod_neg_one_pow_curves {f : Fin n → Fin n → ℕ} (hf : ∀ i j, f i j = f j i)
    (hf' : ∀ i, Even (f i i)) : ∏ c, (-1 : R) ^ f (l c).1 (r c).1 = 1 := by
  rw [prod_pow_eq_pow_sum]
  refine ((ZMod.natCast_eq_zero_iff_even).1 ?_).neg_one_pow
  push_cast
  refine (sum_congr rfl fun c _ => ?_).trans (h.sum_crossings hl hr ho
    (fun e e' => if e.1 < e'.1 then (f e.1 e'.1 : ZMod 2) else 0) (fun c x => add_comm _ _)
    (fun c x => add_comm _ _) (fun e x _ => rfl) (fun e x _ => rfl) 0 fun e => by simp)
  change _ = (if (l c).1 < (r c).1 then (f (l c).1 (r c).1 : ZMod 2) else 0) + _
  rcases lt_trichotomy (l c).1 (r c).1 with hlt | heq | hlt
  · simp [hlt, hlt.not_gt]
  · simp [heq, (ZMod.natCast_eq_zero_iff_even).2 (hf' _)]
  · simp [hlt, hlt.not_gt, hf (r c).1]

end Canon.BeadCalculus.Sweep

end
