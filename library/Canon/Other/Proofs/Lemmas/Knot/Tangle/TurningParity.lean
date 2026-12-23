import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWeight
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Mathlib.Algebra.Ring.Units

/-!
# The turning parity of the strands of one colour

Each extremum that a strand of the colour `k` runs through leftwards and each crossing of `k`
with itself gives a sign; their product, which on a closed diagram is the parity of the number of
components coloured `k`, is kept by plain isotopy. When strands of that colour are reversed it
changes, together with a weight `u` to the signs of the crossings with `u⁻¹ = -u`, by a sign of
the bottom and top lines alone.

## Main results

* `Canon.SlicedTangle.turningParity_eq_of_plainIsotopic`
* `Canon.SlicedTangle.framedWeight_redirect`
-/

noncomputable section

namespace Canon.SlicedTangle

universe u

variable {κ : Type} [DecidableEq κ] {G : Type u} [CommGroup G] [HasDistribNeg G] (k : κ)

/-- The sign of a slice: `-1` at an extremum run through leftwards by `k` and at a crossing of `k`
with itself. -/
def Slice.turningFactor (x : Slice κ (NoCoupon κ)) : G :=
  match x.gen with
  | .cup a => if a = (k, true) then -1 else 1
  | .cap a => if a = (k, false) then -1 else 1
  | .crossing a b _ => if a.1 = k ∧ b.1 = k then -1 else 1
  | .coupon box => nomatch box

/-- The product of the signs of the slices. -/
def turningParity (w : List (Slice κ (NoCoupon κ))) : G := (w.map (Slice.turningFactor k)).prod

@[simp]
theorem turningParity_append (w w' : List (Slice κ (NoCoupon κ))) :
    (turningParity k (w ++ w') : G) = turningParity k w * turningParity k w' := by
  simp [turningParity]

@[simp]
theorem turningParity_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (turningParity k (w.map (Slice.whisker · l r)) : G) = turningParity k w := by
  rw [turningParity, List.map_map]; rfl

/-- Plain moves keep the parity. -/
theorem PlainMove.turningParity_eq {w w' : List (Slice κ (NoCoupon κ))} (m : PlainMove w w') :
    (turningParity k w : G) = turningParity k w' := by
  have key : ∀ (a : TangleEnd κ), a.flip = (k, true) ↔ a = (k, false) := fun a => by
    obtain ⟨x, d⟩ := a; cases d <;> simp [TangleEnd.flip]
  have key' : ∀ (a : TangleEnd κ), a.flip = (k, false) ↔ a = (k, true) := fun a => by
    obtain ⟨x, d⟩ := a; cases d <;> simp [TangleEnd.flip]
  cases m with
  | uncurl a o =>
    obtain ⟨x, d⟩ := a
    by_cases h : x = k <;> cases d <;>
      simp [turningParity, Slice.turningFactor, TangleEnd.flip, h]
  | turaev m =>
    cases m with
    | interchange g h l =>
      simp only [turningParity, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Slice.turningFactor, mul_one]
      exact mul_comm _ _
    | curl a o =>
      obtain ⟨x, d⟩ := a
      by_cases h : x = k <;> cases d <;>
        simp [turningParity, Slice.turningFactor, TangleEnd.flip, h]
    | crossingPair a b o =>
      by_cases ha : a.1 = k <;> by_cases hb : b.1 = k <;>
        simp [turningParity, Slice.turningFactor, ha, hb]
    | triangle a b c =>
      simp only [turningParity, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Slice.turningFactor]
      ac_rfl
    | zigzagLeft a | zigzagRight a =>
      obtain ⟨x, d⟩ := a
      by_cases h : x = k <;> cases d <;>
        simp [turningParity, Slice.turningFactor, TangleEnd.flip, h]
    | slideCup x a o | slideCap x a o =>
      obtain ⟨y, d⟩ := a
      by_cases hx : x.1 = k <;> by_cases h : y = k <;> cases d <;>
        simp [turningParity, Slice.turningFactor, TangleEnd.flip, h, hx]

/-- Plain isotopy keeps the parity. -/
theorem turningParity_eq_of_plainIsotopic {s t : List (TangleEnd κ)}
    {w w' : List (Slice κ (NoCoupon κ))} (h : PlainIsotopic s t w w') :
    (turningParity k w : G) = turningParity k w' := by
  obtain ⟨h₁, h₂, e⟩ := h
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) s t, LocallyEquivalent PlainMove d d' →
      (turningParity k d.slices : G) = turningParity k d'.slices from this _ _ e
  intro d d' e
  induction e with
  | rel d d' hs =>
    obtain ⟨b, a, v, v', l, r, hm, hd, hd'⟩ := hs
    simp [hd, hd', hm.turningParity_eq k]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (θ : κ → G)

/-- The parity times the weights to the signs of the crossings of a colour with itself. -/
def framedWeight (w : List (Slice κ (NoCoupon κ))) : G := turningParity k w * selfWeight θ w

@[simp]
theorem framedWeight_append (w w' : List (Slice κ (NoCoupon κ))) :
    framedWeight k θ (w ++ w') = framedWeight k θ w * framedWeight k θ w' := by
  simp only [framedWeight, turningParity_append, selfWeight_append]
  exact mul_mul_mul_comm _ _ _ _

@[simp]
theorem framedWeight_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    framedWeight k θ (w.map (Slice.whisker · l r)) = framedWeight k θ w := by
  simp [framedWeight]

variable {κ₂ : Type} (g : κ₂ → κ) (s : κ₂ → Bool)

/-- The sign of a line when the labels marked by `s` are reversed: for each end to be reversed,
the parity of the number of ends of colour `k` after it. -/
def reversalParity : List (TangleEnd κ₂) → G
  | [] => 1
  | a :: t => (if s a.1 then (-1) ^ t.countP (fun b => g b.1 == k) else 1) * reversalParity t

theorem reversalParity_append : ∀ u v : List (TangleEnd κ₂),
    (reversalParity k g s (u ++ v) : G) = reversalParity k g s u * reversalParity k g s v *
      (-1) ^ ((u.countP fun a => s a.1) * v.countP fun b => g b.1 == k)
  | [], v => by simp [reversalParity]
  | a :: u, v => by
    rw [List.cons_append, reversalParity, reversalParity, reversalParity_append u v,
      List.countP_append, List.countP_cons]
    by_cases h : s a.1 = true
    · simp only [h, if_true, pow_add, add_mul, one_mul]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    · simp only [Bool.not_eq_true] at h
      simp [h]

/-- A middle with evenly many ends of colour `k`, evenly many of them reversed, has its own
sign. -/
theorem reversalParity_middle {E : List (TangleEnd κ₂)}
    (hk : Even (E.countP fun b => g b.1 == k)) (hm : Even (E.countP fun a => s a.1))
    (l r : List (TangleEnd κ₂)) :
    (reversalParity k g s (l ++ (E ++ r)) : G) =
      reversalParity k g s (l ++ r) * reversalParity k g s E := by
  rw [reversalParity_append, reversalParity_append, reversalParity_append k g s l r,
    List.countP_append]
  simp only [pow_add, mul_add, pow_mul, (hm.neg_one_pow : (-1 : G) ^ _ = 1), one_pow, mul_one,
    pow_right_comm _ _ (E.countP fun b => g b.1 == k), hk.neg_one_pow]
  simp only [one_mul, mul_assoc, mul_left_comm, mul_comm]

variable {k g s} (hs : ∀ q, s q = true → g q = k) {θ} (hθ : (θ k)⁻¹ = -θ k)
include hs hθ

/-- Reversing strands of the colour `k` changes the weight of a slice by the signs of its lines. -/
theorem framedWeight_redirect_slice (x : Slice κ₂ (NoCoupon κ₂)) :
    framedWeight k θ [x.redirect g s] * reversalParity k g s x.tgt =
      framedWeight k θ [x.redirect g fun _ => false] * reversalParity k g s x.src := by
  obtain ⟨l, gen, r⟩ := x
  have hp : ∀ n m : ℕ, n % 2 = m % 2 → (-1 : G) ^ n = (-1) ^ m := fun n m h => by
    rw [← Nat.div_add_mod n 2, ← Nat.div_add_mod m 2, h]
    simp [pow_add, pow_mul]
  have hl : ∀ t t' : List (TangleEnd κ₂),
      (t.countP fun b => g b.1 == k) % 2 = (t'.countP fun b => g b.1 == k) % 2 →
      ∀ e : G, reversalParity k g s t = e * reversalParity k g s t' →
        ∀ l, reversalParity k g s (l ++ t) = e * reversalParity k g s (l ++ t') := by
    intro t t' hpar e he l
    induction l with
    | nil => exact he
    | cons a l ih =>
      simp only [List.cons_append, reversalParity, ih]
      have : ((l ++ t).countP fun b => g b.1 == k) % 2 =
          ((l ++ t').countP fun b => g b.1 == k) % 2 := by
        simp only [List.countP_append]; omega
      rw [hp _ _ this]
      exact mul_left_comm _ _ _
  cases gen with
  | coupon box => exact nomatch box
  | crossing a b o =>
    have he : reversalParity k g s (b :: a :: r) =
        (if g a.1 = k ∧ g b.1 = k ∧ s a.1 ≠ s b.1 then -1 else 1) *
          (reversalParity k g s (a :: b :: r) : G) := by
      by_cases ha : g a.1 = k <;> by_cases hb : g b.1 = k <;>
        cases hsa : s a.1 <;> cases hsb : s b.1 <;>
        first
        | exact absurd (hs _ hsa) ha
        | exact absurd (hs _ hsb) hb
        | simp [reversalParity, ha, hb, hsa, hsb, pow_succ, mul_left_comm, mul_comm]
    have hL := hl (b :: a :: r) (a :: b :: r) (by simp [List.countP_cons]; omega) _ he l
    simp only [Slice.tgt, Slice.src, Generator.tgt, Generator.src, List.cons_append,
      List.nil_append, hL, ← mul_assoc]
    refine congrArg (· * _) ?_
    obtain ⟨p, d⟩ := a
    obtain ⟨q, d'⟩ := b
    by_cases ha : g p = k <;> by_cases hb : g q = k <;>
      cases hsa : s p <;> cases hsb : s q <;>
      first
      | exact absurd (hs _ hsa) ha
      | exact absurd (hs _ hsb) hb
      | (cases o <;> cases d <;> cases d' <;>
          simp [framedWeight, turningParity, selfWeight, Slice.redirect, Generator.redirect,
            redirectEnd, Slice.turningFactor, Slice.selfFactor, crossingIsPositive, ha, hb, hsa,
            hsb, hθ, Ne.symm])
  | cup a | cap a =>
    have he : (reversalParity k g s (a :: a.flip :: r) : G) =
        (if s a.1 then -1 else 1) * reversalParity k g s r := by
      by_cases ha : g a.1 = k <;> cases hsa : s a.1 <;>
        first
        | exact absurd (hs _ hsa) ha
        | simp [reversalParity, TangleEnd.flip, ha, hsa, pow_succ, mul_left_comm, mul_comm,
            ← mul_pow]
    have hL := hl (a :: a.flip :: r) r (by
      by_cases ha : g a.1 = k <;> simp [TangleEnd.flip, ha]; omega) _ he l
    simp only [Slice.tgt, Slice.src, Generator.tgt, Generator.src, List.cons_append,
      List.nil_append, hL, ← mul_assoc]
    refine congrArg (· * _) ?_
    obtain ⟨p, d⟩ := a
    by_cases ha : g p = k <;> cases hsa : s p <;> cases d <;>
      first
      | exact absurd (hs _ hsa) ha
      | simp [framedWeight, turningParity, selfWeight, Slice.redirect, Generator.redirect,
          redirectEnd, Slice.turningFactor, Slice.selfFactor, ha, hsa]

/-- Reversing strands of the colour `k` in a word changes its weight by the signs of its bottom
and top lines. -/
theorem framedWeight_redirect : ∀ {t u : List (TangleEnd κ₂)}
    {w : List (Slice κ₂ (NoCoupon κ₂))}, IsPath t w u →
    framedWeight k θ (w.map (Slice.redirect g s)) * reversalParity k g s u =
      framedWeight k θ (w.map (Slice.redirect g fun _ => false)) * reversalParity k g s t
  | t, u, [], h => by
    obtain rfl : t = u := h
    rfl
  | t, u, x :: w, h => by
    obtain ⟨rfl, h₂⟩ := h
    rw [List.map_cons, List.map_cons, ← List.singleton_append, framedWeight_append, mul_assoc,
      framedWeight_redirect h₂, mul_left_comm, framedWeight_redirect_slice hs hθ x,
      ← List.singleton_append (l := w.map _), framedWeight_append]
    rw [mul_comm, mul_assoc, mul_assoc, mul_comm (reversalParity k g s x.src) _]

end Canon.SlicedTangle
