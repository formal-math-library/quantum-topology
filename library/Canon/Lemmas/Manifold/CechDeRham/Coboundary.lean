/-
Cochains on the tuples of a set, with the augmented coboundary and the prism between two maps.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cochains on tuples

A cochain of length `n` on a set `A` is a function of `n`-tuples in `A` with values in a commutative
ring; its coboundary is
the alternating sum over the omitted entries, so that length zero is the augmentation.  Two maps
`f, g : B → A` give pull-backs that differ by the coboundary of a prism, up to the prism of the
coboundary.

## Main definitions

* `CechDeRham.coboundary`: the coboundary.
* `CechDeRham.prism`: the prism between two maps.

## Main results

* `CechDeRham.coboundary_prism`: the homotopy formula of the prism.
* `CechDeRham.prism_eq_zero`: the prism only sees the tuples in the two images.
-/

open Finset

noncomputable section

namespace CechDeRham

variable {A B R : Type*} [CommRing R] {n : ℕ}

/-- The coboundary of a cochain on tuples: the alternating sum over the omitted entries. -/
def coboundary (c : (Fin n → A) → R) (a : Fin (n + 1) → A) : R :=
  ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * c (i.removeNth a)

/-- The coboundary on a tuple with a distinguished first entry. -/
theorem coboundary_cons (c : (Fin (n + 1) → A) → R) (b : A) (a : Fin (n + 1) → A) :
    coboundary c (Fin.cons b a) = c a - coboundary (fun t => c (Fin.cons b t)) a := by
  rw [coboundary, Fin.sum_univ_succ, coboundary, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    have h : i.succ.removeNth (Fin.cons b a : Fin (n + 2) → A) = Fin.cons b (i.removeNth a) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.removeNth]
    rw [h, Fin.val_succ, pow_succ, mul_neg_one, neg_mul]

/-- The coboundary on a one-tuple is the augmentation. -/
theorem coboundary_zero (c : (Fin 0 → A) → R) (a : Fin 1 → A) : coboundary c a = c ![] := by
  simp [coboundary, Subsingleton.elim (Fin.removeNth (0 : Fin 1) a) ![]]

/-- The coboundary is additive. -/
theorem coboundary_add (c e : (Fin n → A) → R) :
    coboundary (c + e) = coboundary c + coboundary e := by
  funext a
  simp [coboundary, mul_add, sum_add_distrib]

/-- The coboundary is subtractive. -/
theorem coboundary_sub (c e : (Fin n → A) → R) :
    coboundary (c - e) = coboundary c - coboundary e := by
  funext a
  simp [coboundary, mul_sub, sum_sub_distrib]

/-- The coboundary commutes with pull-backs. -/
theorem coboundary_comp (p : B → A) (c : (Fin n → A) → R) (a : Fin (n + 1) → B) :
    coboundary (fun t => c (p ∘ t)) a = coboundary c (p ∘ a) := rfl

/-- The prism between two maps: a cochain of length `n + 1` on `A` gives one of length `n` on
`B`. -/
def prism (f g : B → A) : (n : ℕ) → ((Fin (n + 1) → A) → R) → (Fin n → B) → R
  | 0, _, _ => 0
  | n + 1, c, a =>
    c (Fin.cons (f (a 0)) (Fin.cons (g (a 0)) (g ∘ Fin.tail a))) -
      prism f g n (fun t => c (Fin.cons (f (a 0)) t)) (Fin.tail a)

/-- The prism on a tuple with a distinguished first entry. -/
theorem prism_cons (f g : B → A) (c : (Fin (n + 2) → A) → R) (b : B) (a : Fin n → B) :
    prism f g (n + 1) c (Fin.cons b a) =
      c (Fin.cons (f b) (Fin.cons (g b) (g ∘ a))) -
        prism f g n (fun t => c (Fin.cons (f b) t)) a := by
  simp [prism]

/-- The prism is subtractive in the cochain. -/
theorem prism_sub (f g : B → A) (c e : (Fin (n + 1) → A) → R) :
    prism f g n (c - e) = prism f g n c - prism f g n e := by
  induction n with
  | zero => funext a; simp [prism]
  | succ n ih =>
    funext a
    simp only [prism, Pi.sub_apply]
    rw [show (fun t => c (Fin.cons (f (a 0)) t) - e (Fin.cons (f (a 0)) t)) =
      (fun t => c (Fin.cons (f (a 0)) t)) - fun t => e (Fin.cons (f (a 0)) t) from rfl, ih,
      Pi.sub_apply]
    abel

/-- **The prism only sees the tuples in the two images of a tuple.** -/
theorem prism_eq_zero (f g : B → A) {c : (Fin (n + 1) → A) → R} {a : Fin n → B}
    (h : ∀ v : Fin (n + 1) → A, (∀ i, ∃ j, v i = f (a j) ∨ v i = g (a j)) → c v = 0) :
    prism f g n c a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prism, h, ih, sub_zero]
    · intro v hv
      refine h _ fun i => ?_
      refine Fin.cases ⟨0, Or.inl (by simp)⟩ (fun k => ?_) i
      obtain ⟨j, hj⟩ := hv k
      exact ⟨j.succ, by simpa [Fin.tail] using hj⟩
    · intro i
      refine Fin.cases ⟨0, Or.inl (by simp)⟩ (fun k => ?_) i
      refine Fin.cases ⟨0, Or.inr (by simp)⟩ (fun l => ?_) k
      exact ⟨l.succ, Or.inr (by simp [Fin.tail])⟩

/-- **The homotopy formula of the prism**: `δ h + h δ = g^* - f^*`. -/
theorem coboundary_prism (f g : B → A) (c : (Fin (n + 1) → A) → R) (a : Fin (n + 1) → B) :
    coboundary (prism f g n c) a + prism f g (n + 1) (coboundary c) a =
      c (g ∘ a) - c (f ∘ a) := by
  induction n with
  | zero =>
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = a := ⟨a 0, Fin.tail a, Fin.cons_self_tail a⟩
    rw [coboundary_zero, prism_cons, coboundary_cons]
    simp only [prism, coboundary_zero, sub_zero, zero_add, Fin.comp_cons]
    simp [Subsingleton.elim (f ∘ t) ![]]
  | succ n ih =>
    obtain ⟨b, t, rfl⟩ : ∃ b t, Fin.cons b t = a := ⟨a 0, Fin.tail a, Fin.cons_self_tail a⟩
    rw [coboundary_cons, prism_cons]
    have h1 : coboundary (fun s => prism f g (n + 1) c (Fin.cons b s)) t =
        coboundary (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) t -
          coboundary (prism f g n fun s => c (Fin.cons (f b) s)) t := by
      rw [show (fun s => prism f g (n + 1) c (Fin.cons b s)) =
        (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) -
          prism f g n (fun s => c (Fin.cons (f b) s)) from funext fun s => prism_cons f g c b s,
        coboundary_sub, Pi.sub_apply]
    have h2 : (fun s => coboundary c (Fin.cons (f b) s)) =
        c - coboundary (fun s => c (Fin.cons (f b) s)) :=
      funext fun s => coboundary_cons c (f b) s
    have h3 : coboundary (fun s => c (Fin.cons (f b) (Fin.cons (g b) (g ∘ s)))) t =
        coboundary (fun u => c (Fin.cons (f b) (Fin.cons (g b) u))) (g ∘ t) :=
      coboundary_comp g (fun u => c (Fin.cons (f b) (Fin.cons (g b) u))) t
    have h4 := ih (fun s => c (Fin.cons (f b) s)) t
    rw [h1, h3, coboundary_cons, coboundary_cons, h2, prism_sub, Pi.sub_apply, Fin.comp_cons,
      Fin.comp_cons]
    linear_combination h4

end CechDeRham
