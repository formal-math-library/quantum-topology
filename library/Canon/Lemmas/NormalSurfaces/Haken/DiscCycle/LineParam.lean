/-
Lines numbered by the integers and their translations.
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Numbered lines

A symmetric relation under which every point with a neighbour has exactly two has lines or
polygons for classes.  An infinite class is a line: the integers number it, neighbours next to
each other, and a map that keeps the relation and takes the line to itself, but does not give the
base back when it is applied twice, moves every number by one amount.

## Main results

* `NormalSurfaces.Haken.exists_lineParam`: the numbering.
* `NormalSurfaces.Haken.exists_lineShift`: translations.
-/

open Relation

namespace NormalSurfaces.Haken

variable {V : Type*} {R : V → V → Prop}

/-- A numbered line without turns takes in the whole class of its base. -/
private theorem exists_apply_eq_of_eqvGen (hsymm : ∀ p q, R p q → R q p)
    (hdeg : ∀ p a b c, R p a → R p b → R p c → a = b ∨ a = c ∨ b = c) {f : ℤ → V}
    (hRf : ∀ i, R (f i) (f (i + 1))) (hthird : ∀ i, f (i + 2) ≠ f i) {r : V}
    (hr : EqvGen R (f 0) r) : ∃ i, f i = r := by
  have hnb : ∀ i r, R (f i) r → r = f (i + 1) ∨ r = f (i - 1) := fun i r hr => by
    rcases hdeg _ _ _ _ hr (hRf i) (hsymm _ _ (by simpa using hRf (i - 1))) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by rw [show i - 1 + 2 = i + 1 by ring]; exact h) (hthird (i - 1))
  have key : ∀ a b, EqvGen R a b → ((∃ i, f i = a) ↔ ∃ i, f i = b) := by
    intro a b h
    induction h with
    | rel a b h =>
      refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
      · rcases hnb i b (hi ▸ h) with e | e <;> exact ⟨_, e.symm⟩
      · rcases hnb i a (hi ▸ hsymm _ _ h) with e | e <;> exact ⟨_, e.symm⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key _ r hr).1 ⟨0, rfl⟩

/-- **An infinite class of a relation with two neighbours is numbered by the integers.** -/
theorem exists_lineParam (hsymm : ∀ p q, R p q → R q p) (hirr : ∀ p, ¬ R p p)
    (hdeg : ∀ p a b c, R p a → R p b → R p c → a = b ∨ a = c ∨ b = c)
    (htwo : ∀ p q, R p q → ∃ r, r ≠ q ∧ R p r) {p q : V} (hpq : R p q)
    (hinf : {r | EqvGen R p r}.Infinite) :
    ∃ f : ℤ → V, f 0 = p ∧ Function.Injective f ∧ (∀ i, R (f i) (f (i + 1))) ∧
      ∀ r, EqvGen R p r → ∃ i, f i = r := by
  classical
  -- the next step after a step
  have hex : ∀ d : {d : V × V // R d.1 d.2}, ∃ r, r ≠ d.1.1 ∧ R d.1.2 r := fun d =>
    htwo _ _ (hsymm _ _ d.2)
  choose next hne hR using hex
  have huniq : ∀ (d : {d : V × V // R d.1 d.2}) r, r ≠ d.1.1 → R d.1.2 r → next d = r :=
    fun d r hr hr' => by
      rcases hdeg _ _ _ _ (hR d) hr' (hsymm _ _ d.2) with h | h | h
      exacts [h, absurd h (hne d), absurd h hr]
  let S : {d : V × V // R d.1 d.2} → {d : V × V // R d.1 d.2} := fun d =>
    ⟨(d.1.2, d.1.1), hsymm _ _ d.2⟩
  let N : {d : V × V // R d.1 d.2} → {d : V × V // R d.1 d.2} := fun d =>
    ⟨(d.1.2, next d), hR d⟩
  have hback : ∀ d, S (N (S (N d))) = d := fun d => by
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact huniq (S (N d)) d.1.1 (hne d).symm (hsymm _ _ d.2)
  let P : Equiv.Perm {d : V × V // R d.1 d.2} :=
    { toFun := N
      invFun := fun d => S (N (S d))
      left_inv := hback
      right_inv := fun d => congrArg S (hback (S d)) }
  let d₀ : {d : V × V // R d.1 d.2} := ⟨(p, q), hpq⟩
  let f : ℤ → V := fun i => ((P ^ i) d₀).1.1
  have hstep : ∀ i : ℤ, (P ^ (i + 1)) d₀ = N ((P ^ i) d₀) := fun i => by
    rw [add_comm, zpow_add, zpow_one]
    rfl
  have hsucc : ∀ i, f (i + 1) = ((P ^ i) d₀).1.2 := fun i => by
    show ((P ^ (i + 1)) d₀).1.1 = _
    rw [hstep]
  have hRf : ∀ i, R (f i) (f (i + 1)) := fun i => by
    rw [hsucc]
    exact ((P ^ i) d₀).2
  have hthird : ∀ i, f (i + 2) ≠ f i := fun i => by
    rw [show i + 2 = i + 1 + 1 by ring, hsucc, hstep]
    exact hne _
  have hclosed : ∀ r, EqvGen R p r → ∃ i, f i = r := fun r =>
    exists_apply_eq_of_eqvGen hsymm hdeg hRf hthird
  refine ⟨f, rfl, fun i j hij => ?_, hRf, hclosed⟩
  by_contra hne'
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne') (by omega)
  by_cases hd : f (i + 1) = f (j + 1)
  · -- equal steps repeat, so the class is finite
    have hdd : (P ^ j) d₀ = (P ^ i) d₀ :=
      Subtype.ext (Prod.ext hij.symm ((hsucc j).symm.trans (hd.symm.trans (hsucc i))))
    have hper : (P ^ (j - i)) d₀ = d₀ := (P ^ i).injective (by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, show i + (j - i) = j by ring, hdd])
    refine hinf (((Set.finite_Ico (0 : ℤ) (j - i)).image f).subset fun r hr => ?_)
    obtain ⟨m, rfl⟩ := hclosed r hr
    refine ⟨m % (j - i), ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
    have hpow : ((P ^ (j - i)) ^ (m / (j - i))) d₀ = d₀ :=
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper _
    show ((P ^ (m % (j - i))) d₀).1.1 = ((P ^ m) d₀).1.1
    conv_rhs => rw [← Int.emod_add_mul_ediv m (j - i)]
    rw [zpow_add, zpow_mul, Equiv.Perm.mul_apply, hpow]
  · -- otherwise the steps turn back at the middle
    have hSN : ∀ d, N (S (N d)) = S d := fun d => congrArg S (hback d)
    have hj : ((P ^ (j - 1)) d₀) = S ((P ^ i) d₀) := by
      have h₁ : f (i + 1) = f (j - 1) := by
        rcases hdeg (f j) _ _ _ (hij ▸ hRf i) (hRf j)
          (hsymm _ _ (by simpa using hRf (j - 1))) with h | h | h
        · exact absurd h hd
        · exact h
        · exact absurd (by rw [show j - 1 + 2 = j + 1 by ring]; exact h) (hthird (j - 1))
      refine Subtype.ext (Prod.ext (h₁.symm.trans (hsucc i)) ?_)
      exact ((hsucc (j - 1)).symm.trans (by rw [show j - 1 + 1 = j by ring])).trans hij.symm
    have hmirror : ∀ m : ℕ, (P ^ (j - 1 - m)) d₀ = S ((P ^ (i + m)) d₀) := fun m => by
      induction m with
      | zero => simpa using hj
      | succ m ih =>
        refine P.injective ?_
        show N ((P ^ (j - 1 - ((m + 1 : ℕ) : ℤ))) d₀) = N (S ((P ^ (i + ((m + 1 : ℕ) : ℤ))) d₀))
        rw [← hstep, show j - 1 - ((m + 1 : ℕ) : ℤ) + 1 = j - 1 - m by push_cast; ring, ih,
          show i + ((m + 1 : ℕ) : ℤ) = i + m + 1 by push_cast; ring, hstep, hSN]
    obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, j - i = 2 * (m : ℤ) + 1 ∨ j - i = 2 * (m : ℤ) + 2 :=
      ⟨((j - i - 1) / 2).toNat, by omega⟩
    · have h := congrArg (fun d => d.1.1) (hmirror m)
      rw [show j - 1 - m = i + m by omega] at h
      have hR' := ((P ^ (i + m)) d₀).2
      rw [show ((P ^ (i + m)) d₀).1.1 = ((P ^ (i + m)) d₀).1.2 from h] at hR'
      exact hirr _ hR'
    · have h := hmirror m
      rw [show j - 1 - m = i + m + 1 by omega, hstep] at h
      exact hne _ (congrArg (fun d => d.1.2) h)

/-- **A map of a numbered line to itself is a translation**, when it does not give the base back
after two steps. -/
theorem exists_lineShift (hsymm : ∀ p q, R p q → R q p)
    (hdeg : ∀ p a b c, R p a → R p b → R p c → a = b ∨ a = c ∨ b = c) {f : ℤ → V}
    (hf : Function.Injective f) (hRf : ∀ i, R (f i) (f (i + 1))) {T : V → V}
    (hT : Function.Injective T) (hRT : ∀ p q, R p q → R (T p) (T q)) (h₀ : ∃ n, T (f 0) = f n)
    (hback : T (T (f 0)) ≠ f 0) : ∃ n : ℤ, n ≠ 0 ∧ ∀ i, T (f i) = f (i + n) := by
  obtain ⟨n, hn⟩ := h₀
  have hnext : ∀ i m r, T (f i) = f m → R (f i) r → T r = f (m + 1) ∨ T r = f (m - 1) := by
    intro i m r h hr
    rcases hdeg _ _ _ _ (h ▸ hRT _ _ hr) (hRf m) (hsymm _ _ (by simpa using hRf (m - 1)))
      with e | e | e
    exacts [Or.inl e, Or.inr e, absurd (hf e) (by omega)]
  obtain ⟨ε, hε, h1⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ T (f 1) = f (n + ε) := by
    rcases hnext 0 n (f 1) hn (by simpa using hRf 0) with e | e
    · exact ⟨1, Or.inl rfl, e⟩
    · exact ⟨-1, Or.inr rfl, e⟩
  have key : ∀ i, T (f i) = f (n + ε * i) ∧ T (f (i + 1)) = f (n + ε * (i + 1)) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact ⟨by simpa using hn, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rcases hnext _ _ _ ih.2 (hRf ((i : ℤ) + 1)) with e | e <;>
        rcases hε with rfl | rfl <;>
        first
          | exact e.trans (congrArg f (by omega))
          | (exfalso
             have := hf (hT (e.trans ((congrArg f (by omega)).trans ih.1.symm)))
             omega)
    | pred i ih =>
      refine ⟨?_, by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1⟩
      rcases hnext _ _ _ ih.1 (hsymm _ _ (by simpa using hRf (-(i : ℤ) - 1))) with e | e <;>
        rcases hε with rfl | rfl <;>
        first
          | exact e.trans (congrArg f (by omega))
          | (exfalso
             have := hf (hT (e.trans ((congrArg f (by omega)).trans ih.2.symm)))
             omega)
  rcases hε with rfl | rfl
  · refine ⟨n, fun h => hback ?_, fun i => (key i).1.trans (congrArg f (by ring))⟩
    subst h
    rw [hn, hn]
  · exact absurd (by rw [hn, (key n).1]; congr 1; ring) hback

end NormalSurfaces.Haken
