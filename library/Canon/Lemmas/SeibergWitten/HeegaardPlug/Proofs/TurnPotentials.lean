/-
Signs of full turns.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Linarith

/-!
# Signs of full turns

The generators `v` of a diagram have lifts `(v, t)`, where `t i` is the number of full turns about
the handle `i`. There are signs of the turns from one lift to another one, and signs `e` of pairs of
lifts. If these fit together for one turn of both lifts about handles of one kind, then the signs of
the pairs change by signs of the turns from the lifts without turns.

## Main result

* `SeibergWitten.HeegaardPlug.exists_turnSigns`
-/

namespace SeibergWitten.HeegaardPlug

/-- **A potential for turns.** Numbers `c` belong to pairs of points of a box, they multiply, and
each step has one. Then they are quotients. -/
private theorem exists_potential {H : Type*} [Finite H] [DecidableEq H] {C : ℤ} (hC : 0 ≤ C)
    {T : (H → ℤ) → (H → ℤ) → ℤˣ → Prop} (refl : ∀ t, (∀ i, |t i| ≤ C) → T t t 1)
    (symm : ∀ s t c, (∀ i, |s i| ≤ C) → (∀ i, |t i| ≤ C) → T s t c → T t s c)
    (trans : ∀ s t u c d, (∀ i, |s i| ≤ C) → (∀ i, |t i| ≤ C) → (∀ i, |u i| ≤ C) → T s t c →
      T t u d → T s u (c * d))
    (unique : ∀ s t c d, (∀ i, |s i| ≤ C) → (∀ i, |t i| ≤ C) → T s t c → T s t d → c = d)
    (step : ∀ t i, (∀ i, |t i| ≤ C) → (∀ j, |(t + Pi.single i 1 : H → ℤ) j| ≤ C) →
      ∃ c, T t (t + Pi.single i 1) c) :
    ∃ f : (H → ℤ) → ℤˣ, f 0 = 1 ∧ (∀ t, (∀ i, |t i| ≤ C) → T 0 t (f t)) ∧
      ∀ s t c, (∀ i, |s i| ≤ C) → (∀ i, |t i| ≤ C) → T s t c → c = f s * f t := by
  have h0 : ∀ i : H, |(0 : H → ℤ) i| ≤ C := fun i => by simpa using hC
  cases nonempty_fintype H
  have key : ∀ n : ℕ, ∀ t : H → ℤ, (∀ i, |t i| ≤ C) → ∑ i, (t i).natAbs = n → ∃ c, T 0 t c := by
    intro n
    induction n with
    | zero =>
      intro t ht hn
      have h1 : t = 0 := funext fun i => by
        simpa using (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
      exact ⟨1, h1 ▸ refl 0 h0⟩
    | succ n ih =>
      intro t ht hn
      obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
        by_contra! h
        simp [h] at hn
      -- one step nearer to zero
      obtain ⟨ε, hε, h1⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (t i - ε).natAbs + 1 = (t i).natAbs := by
        rcases lt_or_gt_of_ne hi with h | h
        · exact ⟨-1, .inr rfl, by omega⟩
        · exact ⟨1, .inl rfl, by omega⟩
      obtain ⟨s, hs⟩ : ∃ s, s = t - Pi.single i ε := ⟨_, rfl⟩
      have h2 (j : H) : (s j).natAbs + (if j = i then 1 else 0) = (t j).natAbs := by
        by_cases h : j = i
        · subst h
          simpa [hs] using h1
        · simp [hs, h]
      have hsC (j : H) : |s j| ≤ C := by
        have h3 := h2 j
        have h4 := ht j
        rw [Int.abs_eq_natAbs] at h4 ⊢
        split_ifs at h3 <;> omega
      have h3 : ∑ j, (s j).natAbs = n := by
        have h4 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h2 j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h4
        simp at h4
        omega
      obtain ⟨c, hc⟩ := ih s hsC h3
      have hst : t = s + Pi.single i ε := by rw [hs, sub_add_cancel]
      obtain ⟨d, hd⟩ : ∃ d, T s t d := by
        rcases hε with rfl | rfl
        · obtain ⟨d, hd⟩ := step s i hsC (hst ▸ ht)
          exact ⟨d, hst ▸ hd⟩
        · have h5 : s = t + Pi.single i 1 := by
            rw [hst, add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
          obtain ⟨d, hd⟩ := step t i ht (h5 ▸ hsC)
          exact ⟨d, symm _ _ _ ht hsC (h5 ▸ hd)⟩
      exact ⟨c * d, trans _ _ _ _ _ h0 hsC ht hc hd⟩
  choose! f hf using fun t ht => key _ t ht rfl
  refine ⟨f, unique 0 0 _ _ h0 h0 (hf 0 h0) (refl 0 h0), hf, fun s t c hs ht h => ?_⟩
  have h1 := unique 0 t _ _ h0 ht (trans _ _ _ _ _ h0 hs ht (hf s hs) h) (hf t ht)
  rw [← h1, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **The signs of turns.** Let one turn of each of two lifts have signs whose product is that of
the signs `e` of the pairs before and after them. Then the signs of pairs change by signs `f` of
the turns from the lifts without turns. -/
theorem exists_turnSigns {V H κ : Type*} [Finite H] [DecidableEq H] {k : H → κ} {C : ℤ} (hC : 0 ≤ C)
    {T : V → (H → ℤ) → (H → ℤ) → ℤˣ → Prop} {e : V × (H → ℤ) → V × (H → ℤ) → ℤˣ}
    (turns : ∀ v s t u, (∀ i, |s i| ≤ C) → (∀ i, |t i| ≤ C) → (∀ i, |u i| ≤ C) → T v s s 1 ∧
      (∀ c, T v s t c → T v t s c) ∧ (∀ c d, T v s t c → T v t u d → T v s u (c * d)) ∧
        ∀ c d, T v s t c → T v s t d → c = d)
    (step : ∀ v v' t t' i i', k i = k i' → (∀ j, |t j| ≤ C) → (∀ j, |t' j| ≤ C) →
      (∀ j, |(t + Pi.single i 1 : H → ℤ) j| ≤ C) → (∀ j, |(t' + Pi.single i' 1 : H → ℤ) j| ≤ C) →
      ∃ c c', T v t (t + Pi.single i 1) c ∧ T v' t' (t' + Pi.single i' 1) c' ∧
        c * c' = e (v, t) (v', t') * e (v, t + Pi.single i 1) (v', t' + Pi.single i' 1)) :
    ∃ f : V → (H → ℤ) → ℤˣ, (∀ v, f v 0 = 1) ∧ (∀ v t, (∀ i, |t i| ≤ C) → T v 0 t (f v t)) ∧
      ∀ v v' t t' i i', k i = k i' → (∀ j, |t j| ≤ C) → (∀ j, |t' j| ≤ C) →
        (∀ j, |(t + Pi.single i 1 : H → ℤ) j| ≤ C) →
        (∀ j, |(t' + Pi.single i' 1 : H → ℤ) j| ≤ C) →
        e (v, t) (v', t') * e (v, t + Pi.single i 1) (v', t' + Pi.single i' 1) =
          f v t * f v (t + Pi.single i 1) * (f v' t' * f v' (t' + Pi.single i' 1)) := by
  choose f h0 h1 h2 using fun v => exists_potential hC (T := T v)
    (fun t ht => (turns v t t t ht ht ht).1) (fun s t c hs ht => (turns v s t t hs ht ht).2.1 c)
    (fun s t u c d hs ht hu => (turns v s t u hs ht hu).2.2.1 c d)
    (fun s t c d hs ht => (turns v s t t hs ht ht).2.2.2 c d) fun t i ht ht' =>
      (step v v t t i i rfl ht ht ht' ht').imp fun c h => h.choose_spec.1
  refine ⟨f, h0, h1, fun v v' t t' i i' hi ht ht' hs hs' => ?_⟩
  obtain ⟨c, c', h3, h4, h5⟩ := step v v' t t' i i' hi ht ht' hs hs'
  rw [← h5, h2 v _ _ _ ht hs h3, h2 v' _ _ _ ht' hs' h4]

end SeibergWitten.HeegaardPlug
