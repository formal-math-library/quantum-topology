/-
The signs of discs, read beside a partner that stands half way.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Signs of discs and of full turns

The generators `v` of a diagram have lifts `(v, a)`, where `a i` is the number of full turns about
the handle `i`. A disc has a sign that is read beside a lift of a second copy of the diagram, and a
full turn has one, too. If the two copies make a turn about handles of one kind, then the signs of
these turns cancel. So one may compare the signs of two lifts of one generator beside a partner that
stands half way between them, and they are equal. Hence the signs of the discs between the lifts
without turns are products of signs of the generators.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_mul_eq_mul`: the signs of the discs, if the signs
  of lifts with finitely many turns are known.
-/

open Filter Finset

namespace SeibergWitten.HeegaardPlug

/-- The signs of the discs, if the signs `G` of all lifts are known and do not change by equal
turns. -/
private theorem exists_eq_mul {V Q J T : Type*} [Fintype J] [DecidableEq J] {κ : J → T}
    {l m : Q → V} {n : Q → J → ℤ} (hn : ∀ χ : J → ℤˣ, (∀ i j, κ i = κ j → χ i = χ j) →
      ∃ c : V → ℤˣ, ∀ q, ∏ i, χ i ^ n q i = c (l q) * c (m q))
    {G : V × (J → ℤ) → V × (J → ℤ) → ℤˣ} {S : Q → ℤˣ}
    (hG : ∀ v w a b i j, κ i = κ j →
      G (v, a + Pi.single i 1) (w, b + Pi.single j 1) = G (v, a) (w, b))
    (hG' : ∀ v a b, G (v, a) (v, b) = G (v, b) (v, a))
    (hS : ∀ q y, G (l q, n q) y * G (m q, 0) y = S q) :
    ∃ e : V → ℤˣ, ∀ q, S q = e (l q) * e (m q) := by
  have hspan (H : AddSubgroup (J → ℤ)) (f : J → J → ℤ) (h : ∀ i, f i ∈ H) (t : J → ℤ) :
      ∑ i, t i • f i ∈ H := sum_mem fun i _ => H.zsmul_mem (h i) (t i)
  have hsum (t : J → ℤ) : ∑ i, t i • Pi.single i (1 : ℤ) = t := by
    simpa [← Pi.single_smul] using univ_sum_single t
  -- equal turns of both
  have h1 (t : J → ℤ) : ∀ v w a b, G (v, a + t) (w, b + t) = G (v, a) (w, b) := by
    let H : AddSubgroup (J → ℤ) :=
      { carrier := {t | ∀ v w a b, G (v, a + t) (w, b + t) = G (v, a) (w, b)}
        add_mem' := fun {s t} hs ht v w a b => by rw [← add_assoc, ← add_assoc, ht, hs]
        zero_mem' := fun v w a b => by simp
        neg_mem' := fun {t} ht v w a b => by
          rw [← ht, neg_add_cancel_right, neg_add_cancel_right] }
    have h2 := hspan H (fun i => Pi.single i 1) (fun i v w a b => hG v w a b i i rfl) t
    rwa [hsum] at h2
  -- one handle of each kind
  obtain ⟨s, hs, hs'⟩ : ∃ s : J → J, (∀ i, κ (s i) = κ i) ∧ ∀ i j, κ i = κ j → s i = s j := by
    have hκ := Set.rangeFactorization_surjective (f := κ)
    exact ⟨fun i => Function.surjInv hκ ⟨κ i, i, rfl⟩, fun i =>
      congrArg Subtype.val (Function.surjInv_eq hκ ⟨κ i, i, rfl⟩), fun i j h =>
        congrArg (Function.surjInv hκ) (Subtype.ext h)⟩
  have h2 (u : V × (J → ℤ)) (w : V) (b t : J → ℤ) :
      G u (w, b + t) = G u (w, b + ∑ i, t i • Pi.single (s i) 1) := by
    let H : AddSubgroup (J → ℤ) :=
      { carrier := {t | ∀ b, G u (w, b + t) = G u (w, b)}
        add_mem' := fun {s t} hs ht b => by rw [← add_assoc, ht, hs]
        zero_mem' := fun b => by simp
        neg_mem' := fun {t} ht b => by rw [← ht, neg_add_cancel_right] }
    have h3 := hspan H (fun i => Pi.single i 1 - Pi.single (s i) 1) (fun i b => ?_) t
    · simp only [smul_sub, sum_sub_distrib, hsum] at h3
      exact add_add_sub_cancel b t _ ▸ h3 (b + ∑ i, t i • Pi.single (s i) 1)
    · have h4 := hG u.1 w (u.2 - Pi.single (s i) 1) (b - Pi.single (s i) 1) (s i) i (hs i)
      have h5 := hG u.1 w (u.2 - Pi.single (s i) 1) (b - Pi.single (s i) 1) (s i) (s i) rfl
      simp only [sub_add_cancel] at h4 h5
      rw [add_sub, add_sub_right_comm, h4, h5]
  -- an even number of turns for each kind is twice a number of turns
  have h3 (t : J → ℤ) (ht : ∀ χ : J → ℤˣ, (∀ i j, κ i = κ j → χ i = χ j) → ∏ i, χ i ^ t i = 1) :
      ∃ k : J → ℤ, ∑ i, t i • Pi.single (s i) 1 = k + k := by
    suffices h : ∀ j, Even ((∑ i, t i • Pi.single (s i) 1 : J → ℤ) j) by
      choose k hk using h
      exact ⟨k, funext hk⟩
    intro j
    have h4 := ht (fun i => if s i = j then -1 else 1) fun i i' hi => by rw [hs' i i' hi]
    rw [← Int.negOnePow_eq_one_iff, ← h4, Int.negOnePow_def, Finset.sum_apply]
    have h5 (f : J → ℤ) : (-1 : ℤˣ) ^ ∑ i, f i = ∏ i, (-1) ^ f i := by
      induction (univ : Finset J) using Finset.induction_on with
      | empty => simp
      | insert i u hi ih => rw [sum_insert hi, prod_insert hi, zpow_add, ih]
    rw [h5]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with h6
    · simp [h6]
    · simp [Pi.single_eq_of_ne' h6]
  choose c hc using hn
  let R (u u' : V × (J → ℤ)) : Prop :=
    (∃ h : ℤˣ, ∀ t y, G (u.1, u.2 + t) y * G (u'.1, u'.2 + t) y = h) ∧
      ∀ χ hχ, c χ hχ u.1 * ∏ i, χ i ^ u.2 i = c χ hχ u'.1 * ∏ i, χ i ^ u'.2 i
  have hR : Equivalence R := by
    refine ⟨fun u => ⟨⟨1, fun t y => Int.units_mul_self _⟩, fun _ _ => rfl⟩, fun h =>
      ⟨h.1.imp fun k hk t y => (mul_comm _ _).trans (hk t y), fun χ hχ => (h.2 χ hχ).symm⟩,
      fun {u u' u''} ⟨⟨h, hh⟩, h'⟩ ⟨⟨k, hk⟩, hk'⟩ => ⟨⟨h * k, fun t y => ?_⟩, fun χ hχ =>
        (h' χ hχ).trans (hk' χ hχ)⟩⟩
    rw [← hh t y, ← hk t y, mul_assoc, ← mul_assoc (G (u'.1, u'.2 + t) y), Int.units_mul_self,
      one_mul]
  have hχ (χ : J → ℤˣ) (a t : J → ℤ) :
      ∏ i, χ i ^ (a + t) i = (∏ i, χ i ^ a i) * ∏ i, χ i ^ t i := by
    simp only [Pi.add_apply, zpow_add, prod_mul_distrib]
  have hRt {v v' a a'} (h : R (v, a) (v', a')) (t : J → ℤ) : R (v, a + t) (v', a' + t) :=
    ⟨h.1.imp fun k hk t' y => by simpa only [add_assoc] using hk (t + t') y, fun χ h' => by
      simp only [hχ, ← mul_assoc, h.2 χ h']⟩
  have hSt (q : Q) (t : J → ℤ) (y) : G (l q, n q + t) y * G (m q, t) y = S q := by
    have h4 := hS q (y.1, y.2 - t)
    rwa [← h1 t (l q), ← h1 t (m q), sub_add_cancel, zero_add] at h4
  have hRq (q : Q) (t : J → ℤ) : R (l q, n q + t) (m q, t) := by
    refine ⟨⟨S q, fun t' y => by simpa only [add_assoc] using hSt q (t + t') y⟩, fun χ h' => ?_⟩
    simp only [hχ, hc χ h' q, ← mul_assoc, Int.units_mul_self, one_mul]
  -- different lifts of one generator
  have h4 {v a a'} (h : R (v, a) (v, a')) (y) : G (v, a) y = G (v, a') y := by
    obtain ⟨k, hk⟩ := h3 (a' - a) fun χ h' => by
      have h4 := mul_left_cancel (h.2 χ h')
      simp only [Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib]
      rw [h4, mul_inv_cancel]
    obtain ⟨⟨x, hx⟩, -⟩ := h
    have h5 : x = 1 := by
      rw [← hx (-a) (v, k), add_neg_cancel, ← sub_eq_add_neg, hG' v (a' - a) k]
      have h6 := h2 (v, k) v 0 (a' - a)
      rw [zero_add, zero_add, hk] at h6
      have h7 := h1 k v v 0 k
      rw [zero_add] at h7
      rw [h6, h7, Int.units_mul_self]
    have h6 := hx 0 y
    simp only [add_zero, h5] at h6
    rw [eq_inv_of_mul_eq_one_left h6, Int.units_inv_eq_self]
  -- one generator of each class
  let Z : Setoid V := ⟨fun v v' => ∃ a a', R (v, a) (v', a'), fun v => ⟨0, 0, hR.refl _⟩,
    fun ⟨a, a', h⟩ => ⟨a', a, hR.symm h⟩, fun {v v' v''} ⟨a, a', h⟩ ⟨b, b', h'⟩ =>
      ⟨a, b' + (a' - b), hR.trans h (by simpa using hRt h' (a' - b))⟩⟩
  let r (v : V) : V := (Quotient.mk Z v).out
  have hr (v : V) : ∃ a, R (v, a) (r v, 0) := by
    obtain ⟨a, a', h⟩ := Z.symm (Quotient.mk_out (s := Z) v)
    exact ⟨a - a', by simpa [sub_eq_add_neg] using hRt h (-a')⟩
  choose a ha using hr
  refine ⟨fun v => G (v, a v) (r v, 0), fun q => ?_⟩
  have h5 : r (l q) = r (m q) := congrArg Quotient.out (Quotient.sound (s := Z) ⟨_, _, hRq q 0⟩)
  have h6 := hR.trans (hR.trans (hRq q (a (m q))) (ha (m q))) (h5 ▸ hR.symm (ha (l q)))
  dsimp only
  rw [← h4 h6, h5, hSt]

/-- **Signs of discs and of full turns.** The edges `q` of a finite graph lead from the lift `n q`
of `l q` to the lift `0` of `m q`. Here `F v a` is the sign of the turns `a`, and `E u y` is the
sign of the lift `u` beside the lift `y` of the second copy. -/
theorem exists_forall_exists_mul_eq_mul {V Q J T : Type*} [Finite Q] [Fintype J]
    [DecidableEq J] (κ : J → T) (l m : Q → V) (n : Q → J → ℤ)
    (hn : ∀ χ : J → ℤˣ, (∀ i j, κ i = κ j → χ i = χ j) →
      ∃ c : V → ℤˣ, ∀ q, ∏ i, χ i ^ n q i = c (l q) * c (m q)) :
    ∃ C : ℤ, ∀ (E : V × (J → ℤ) → V × (J → ℤ) → ℤˣ) (F : V → (J → ℤ) → ℤˣ) (S : Q → ℤˣ),
      (∀ v, F v 0 = 1) →
      (∀ v w a b i j, κ i = κ j → (∀ k, |a k| ≤ C) → (∀ k, |b k| ≤ C) →
        E (v, a) (w, b) * E (v, a + Pi.single i 1) (w, b + Pi.single j 1) =
          F v a * F v (a + Pi.single i 1) * (F w b * F w (b + Pi.single j 1))) →
      (∀ v a b, (∀ k, |a k| ≤ C) → (∀ k, |b k| ≤ C) → E (v, a) (v, b) = E (v, b) (v, a)) →
      (∀ q y, (∀ k, |y.2 k| ≤ C) → S q = E (l q, n q) y * E (m q, 0) y) →
        ∃ e : V → ℤˣ, ∀ q, S q * F (l q) (n q) = e (l q) * e (m q) := by
  by_contra! h
  choose E F S hF hE hE' hS he using fun C : ℕ => h C
  let G (C : ℕ) (u y : V × (J → ℤ)) : ℤˣ := E C u y * (F C u.1 u.2 * F C y.1 y.2)
  have hL (f : ℕ → ℤˣ) : ∃ x, ∀ᶠ C in hyperfilter ℕ, f C = x := by
    obtain ⟨x, hx⟩ := ((hyperfilter ℕ).map f).eq_pure_of_finite
    exact ⟨x, show {x} ∈ (hyperfilter ℕ).map f from hx ▸ rfl⟩
  have hC (a : J → ℤ) : ∀ᶠ C : ℕ in hyperfilter ℕ, ∀ k, |a k| ≤ C :=
    eventually_all.2 fun k => ((eventually_ge_atTop (a k).natAbs).filter_mono
      Nat.hyperfilter_le_atTop).mono fun C h => (a k).abs_eq_natAbs.trans_le (mod_cast h)
  choose G' hG' using fun u y => hL fun C => G C u y
  choose S' hS' using fun q => hL fun C => S C q * F C (l q) (n q)
  obtain ⟨e, he'⟩ : ∃ e : V → ℤˣ, ∀ q, S' q = e (l q) * e (m q) := by
    refine exists_eq_mul hn (G := G') (fun v w a b i j hij => ?_) (fun v a b => ?_) fun q y => ?_
    · obtain ⟨C, h1, h2, h3, h4⟩ := ((hG' (v, a + Pi.single i 1) (w, b + Pi.single j 1)).and
        ((hG' (v, a) (w, b)).and ((hC a).and (hC b)))).exists
      have h5 : ∀ x x' f f' g g' : ℤˣ, x * x' = f * f' * (g * g') →
        x' * (f' * g') = x * (f * g) := by decide
      exact h1.symm.trans ((h5 _ _ _ _ _ _ (hE C v w a b i j hij h3 h4)).trans h2)
    · obtain ⟨C, h1, h2, h3, h4⟩ := ((hG' (v, a) (v, b)).and
        ((hG' (v, b) (v, a)).and ((hC a).and (hC b)))).exists
      rw [← h1, ← h2]
      simp only [G, hE' C v a b h3 h4, mul_comm]
    · obtain ⟨C, h1, h2, h3, h4⟩ := ((hG' (l q, n q) y).and
        ((hG' (m q, 0) y).and ((hS' q).and (hC y.2)))).exists
      have h5 : ∀ x x' f g : ℤˣ, x * (f * g) * (x' * (1 * g)) = x * x' * f := by decide
      rw [← h1, ← h2, ← h3]
      simp only [G, hS C q y h4, hF, h5]
  obtain ⟨C, hC⟩ := (eventually_all.2 hS').exists
  obtain ⟨q, hq⟩ := he C e
  exact hq ((hC q).trans (he' q))

end SeibergWitten.HeegaardPlug
