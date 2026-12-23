import Canon.Other.Proofs.Braid.Markov
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Colourings of closed braids

A generator acts on colourings of the positions by elements of a commutative ring `R` through the
Alexander rule `(a, b) ↦ (a + t * (b - a), a)`, `t` a unit. The number of colourings fixed by a
braid is unchanged by Markov moves. For `t = 1` the action only permutes the positions, so the
number of cycles of the underlying permutation is unchanged too.

## Main results

* `Canon.BraidGroup.MarkovEquivalent.numColourings_eq`: invariance of the number of colourings.
* `Canon.BraidGroup.MarkovEquivalent.card_cycles_eq`: invariance of the number of cycles.
-/

namespace Canon.BraidGroup

variable {n : ℕ} {R : Type*} [CommRing R] (t : Rˣ)

/-- The Alexander rule at a generator, as a permutation of the colourings. -/
def colourStep (i : Fin (n - 1)) : Equiv.Perm (Fin n → R) where
  toFun x p :=
    if p = left i then x (left i) + t * (x (right i) - x (left i))
    else if p = right i then x (left i) else x p
  invFun x p :=
    if p = left i then x (right i)
    else if p = right i then x (right i) + ↑t⁻¹ * (x (left i) - x (right i)) else x p
  left_inv x := by
    funext p
    have hne : right i ≠ left i := by simp [left, right, Fin.ext_iff]
    by_cases h₁ : p = left i
    · simp [h₁, hne]
    · by_cases h₂ : p = right i
      · simp [h₂, hne]
      · simp [h₁, h₂]
  right_inv x := by
    funext p
    have hne : right i ≠ left i := by simp [left, right, Fin.ext_iff]
    by_cases h₁ : p = left i
    · simp [h₁, hne]
    · by_cases h₂ : p = right i
      · simp [h₂, hne]
      · simp [h₁, h₂]

theorem colourStep_apply (i : Fin (n - 1)) (x : Fin n → R) (p : Fin n) :
    colourStep t i x p =
      if p = left i then x (left i) + t * (x (right i) - x (left i))
      else if p = right i then x (left i) else x p := rfl

/-- The action of braids on colourings. -/
def colourAction : BraidGroup n →* Equiv.Perm (Fin n → R) :=
  lift (colourStep t)
    (fun i j h => by
      refine Equiv.ext fun x => funext fun p => ?_
      simp only [Equiv.Perm.mul_apply, colourStep_apply, left, right, Fin.ext_iff]
      split_ifs <;> first | rfl | omega)
    (fun i j h => by
      refine Equiv.ext fun x => funext fun p => ?_
      have hj : left j = right i := by ext; simp [left, right, h]
      have h₁ : right i ≠ left i := by simp [left, right, Fin.ext_iff]
      have h₂ : right j ≠ left i := by simp [left, right, Fin.ext_iff]; omega
      have h₃ : right j ≠ right i := by simp [right, Fin.ext_iff]; omega
      simp only [Equiv.Perm.mul_apply, colourStep_apply, hj]
      by_cases p₁ : p = left i
      · subst p₁
        simp [h₁, h₁.symm, h₂, h₂.symm, h₃]
        ring
      · by_cases p₂ : p = right i
        · subst p₂
          simp [h₁, h₁.symm, h₂, h₂.symm, h₃]
        · by_cases p₃ : p = right j
          · subst p₃
            simp [h₁, h₁.symm, h₂, h₂.symm, h₃]
          · simp [p₁, p₂, p₃])

theorem colourAction_σ (i : Fin (n - 1)) : colourAction t (σ i) = colourStep t i :=
  lift_σ _ _ _ i

/-- The number of colourings fixed by a braid. -/
noncomputable def numColourings (β : BraidGroup n) : ℕ :=
  Nat.card {x : Fin n → R // colourAction t β x = x}

theorem numColourings_conj (α β : BraidGroup n) :
    numColourings t (α⁻¹ * β * α) = numColourings t β := by
  refine Nat.card_congr (Equiv.subtypeEquiv (colourAction t α) fun x => ?_)
  simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
  exact Equiv.Perm.inv_eq_iff_eq

theorem colourAction_inclusion (β : BraidGroup n) (y : Fin (n + 1) → R) :
    (∀ p : Fin n, colourAction t (inclusion n.le_succ β) y p.castSucc =
        colourAction t β (fun q => y q.castSucc) p) ∧
      colourAction t (inclusion n.le_succ β) y (Fin.last n) = y (Fin.last n) := by
  have step : ∀ (i : Fin (n - 1)) (z : Fin (n + 1) → R) (w : Fin n → R),
      (∀ p : Fin n, z p.castSucc = w p) →
      (∀ p : Fin n, colourStep t (n := n + 1) ⟨i, by omega⟩ z p.castSucc = colourStep t i w p) ∧
        colourStep t (n := n + 1) ⟨i, by omega⟩ z (Fin.last n) = z (Fin.last n) := by
    intro i z w hz
    have hl : left (n := n + 1) ⟨i, by omega⟩ = (left i).castSucc := by ext; simp [left]
    have hr : right (n := n + 1) ⟨i, by omega⟩ = (right i).castSucc := by ext; simp [right]
    refine ⟨fun p => ?_, ?_⟩
    · simp only [colourStep_apply, hl, hr, Fin.castSucc_inj, hz]
    · simp only [colourStep_apply, hl, hr]
      rw [if_neg (Fin.castSucc_lt_last _).ne', if_neg (Fin.castSucc_lt_last _).ne']
  induction β using induction_on generalizing y with
  | one => simp
  | σ_mul i β ih =>
    simp only [map_mul, inclusion_σ, Equiv.Perm.mul_apply, colourAction_σ]
    obtain ⟨h₁, h₂⟩ := step i _ _ (ih y).1
    exact ⟨h₁, h₂.trans (ih y).2⟩
  | inv_σ_mul i β ih =>
    simp only [map_mul, map_inv, inclusion_σ, Equiv.Perm.mul_apply, colourAction_σ]
    set z := (colourStep t (n := n + 1) ⟨i, by omega⟩)⁻¹
      (colourAction t (inclusion n.le_succ β) y) with hz
    obtain ⟨h₁, h₂⟩ := step i z (fun q => z q.castSucc) fun p => rfl
    have hzz : colourStep t (n := n + 1) ⟨i, by omega⟩ z =
        colourAction t (inclusion n.le_succ β) y := by
      rw [hz, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hzz] at h₁ h₂
    have hw : (fun q : Fin n => z q.castSucc) =
        (colourStep t i)⁻¹ (colourAction t β fun q => y q.castSucc) :=
      Equiv.Perm.eq_inv_iff_eq.2 (funext fun q => (h₁ q).symm.trans ((ih y).1 q))
    exact ⟨fun p => congrFun hw p, h₂.symm.trans (ih y).2⟩

theorem colourStep_last (hn : 0 < n) (y : Fin (n + 1) → R) :
    colourStep t (n := n + 1) ⟨n - 1, by omega⟩ y = y ↔
      y (Fin.last n) = y ⟨n - 1, by omega⟩ := by
  have hl : left (n := n + 1) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := rfl
  have hr : right (n := n + 1) ⟨n - 1, by omega⟩ = Fin.last n := by
    ext; simp [right]; omega
  have hne : Fin.last n ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := by simp [Fin.ext_iff]; omega
  constructor
  · intro h
    have := congrFun h (Fin.last n)
    simp only [colourStep_apply, hl, hr, if_neg hne, if_pos] at this
    exact this.symm
  · intro h
    funext p
    simp only [colourStep_apply, hl, hr, h, sub_self, mul_zero, add_zero]
    split_ifs with h₁ h₂
    · rw [h₁]
    · rw [h₂, h]
    · rfl

theorem numColourings_stabilization (hn : 0 < n) (β : BraidGroup n) (b : Bool) :
    numColourings t (stabilization hn β b) = numColourings t β := by
  set s := colourStep t (n := n + 1) ⟨n - 1, by omega⟩ with hs
  let a : Fin n := ⟨n - 1, by omega⟩
  have key : ∀ y : Fin (n + 1) → R, colourAction t (stabilization hn β b) y = y ↔
      colourAction t β (fun q => y q.castSucc) = (fun q => y q.castSucc) ∧
        y (Fin.last n) = y a.castSucc := by
    intro y
    obtain ⟨u, hu, hu'⟩ : ∃ u, colourAction t (stabilization hn β b) y =
        colourAction t (inclusion n.le_succ β) u ∧ (u = y ↔ s y = y) ∧
        ((u (Fin.last n) = y (Fin.last n)) → s y = y) := by
      cases b with
      | true =>
        refine ⟨s y, by simp [stabilization, colourAction_σ, hs], Iff.rfl, fun h => ?_⟩
        rw [hs, colourStep_last t hn]
        simp only [hs, colourStep_apply] at h
        rw [if_neg (by simp [left, Fin.ext_iff]; omega),
          if_pos (by simp [right, Fin.ext_iff]; omega)] at h
        exact h.symm
      | false =>
        refine ⟨s⁻¹ y, by simp [stabilization, colourAction_σ, hs],
          Equiv.Perm.inv_eq_iff_eq.trans eq_comm, fun h => ?_⟩
        set z := s⁻¹ y with hz
        have hzy : s z = y := by rw [hz, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have hh : s z (Fin.last n) = z (Fin.last n) := by rw [hzy]; exact h.symm
        have hfix : s z = z := by
          rw [hs, colourStep_last t hn]
          simp only [hs, colourStep_apply] at hh
          rw [if_neg (by simp [left, Fin.ext_iff]; omega),
            if_pos (by simp [right, Fin.ext_iff]; omega)] at hh
          exact hh.symm
        have hzy' : z = y := hfix.symm.trans hzy
        rwa [hzy'] at hzy
    obtain ⟨hi, hlast⟩ := colourAction_inclusion t β u
    rw [hu]
    constructor
    · intro h
      have hfix : s y = y := hu'.2 (hlast.symm.trans (congrFun h _))
      rw [hu'.1.2 hfix] at h hi
      exact ⟨funext fun p => (hi p).symm.trans (congrFun h _),
        (colourStep_last t hn y).1 hfix⟩
    · rintro ⟨hfix, hl⟩
      have huy := hu'.1.2 ((colourStep_last t hn y).2 hl)
      rw [huy] at hi hlast ⊢
      funext p
      rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
      · exact (hi q).trans (congrFun hfix q)
      · exact hlast
  refine Nat.card_congr
    { toFun := fun y => ⟨fun q => y.1 q.castSucc, ((key y.1).1 y.2).1⟩
      invFun := fun x => ⟨Fin.lastCases (x.1 a) x.1, (key _).2 ⟨by simpa using x.2, by simp⟩⟩
      left_inv := fun y => Subtype.ext (funext fun p => ?_)
      right_inv := fun x => Subtype.ext (funext fun q => by simp) }
  rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
  · simp
  · simpa using ((key y.1).1 y.2).2.symm

theorem MarkovEquivalent.numColourings_eq {m : ℕ} {β : BraidGroup m} {γ : BraidGroup n}
    (h : MarkovEquivalent β γ) : numColourings t β = numColourings t γ := by
  unfold MarkovEquivalent at h
  suffices ∀ x y : Σ k, BraidGroup k, Relation.EqvGen MarkovMove x y →
      numColourings t x.2 = numColourings t y.2 from this _ _ h
  intro x y h
  induction h with
  | rel x y h =>
    cases h with
    | conjugation α β => exact (numColourings_conj t α β).symm
    | stabilization hn β b => exact (numColourings_stabilization t hn β b).symm
    | destabilization hn β b => exact numColourings_stabilization t hn β b
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem colourAction_one (β : BraidGroup n) (x : Fin n → R) (p : Fin n) :
    colourAction (1 : Rˣ) β x (toPerm β p) = x p := by
  have step : ∀ (i : Fin (n - 1)) (z : Fin n → R) (q : Fin n),
      colourStep (1 : Rˣ) i z (Equiv.swap (left i) (right i) q) = z q := by
    intro i z q
    have hne : right i ≠ left i := by simp [left, right, Fin.ext_iff]
    by_cases h₁ : q = left i
    · rw [h₁, Equiv.swap_apply_left, colourStep_apply, if_neg hne, if_pos rfl]
    · by_cases h₂ : q = right i
      · rw [h₂, Equiv.swap_apply_right, colourStep_apply, if_pos rfl, Units.val_one, one_mul,
          add_sub_cancel]
      · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, colourStep_apply, if_neg h₁, if_neg h₂]
  induction β using induction_on generalizing x p with
  | one => simp
  | σ_mul i β ih =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, colourAction_σ, toPerm_σ,
      step, ih]
  | inv_σ_mul i β ih =>
    set z := (colourAction (1 : Rˣ) ((σ i)⁻¹ * β)) x with hz
    set q := toPerm ((σ i)⁻¹ * β) p with hq
    have hz' : colourStep (1 : Rˣ) i z = colourAction 1 β x := by
      rw [hz, map_mul, map_inv, colourAction_σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
    have hq' : Equiv.swap (left i) (right i) q = toPerm β p := by
      rw [hq, map_mul, map_inv, toPerm_σ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
    rw [← ih x p, ← hq', ← hz', step]

theorem numColourings_one [Fintype R] (β : BraidGroup n) :
    numColourings (1 : Rˣ) β =
      Fintype.card R ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm β))) := by
  classical
  set π := toPerm β
  have key : ∀ x : Fin n → R, colourAction (1 : Rˣ) β x = x ↔ ∀ p, x (π p) = x p := fun x =>
    ⟨fun h p => by rw [← colourAction_one β x p, h], fun h => funext fun p => by
      obtain ⟨q, rfl⟩ := π.surjective p
      rw [colourAction_one, h]⟩
  have hcyc : ∀ x : Fin n → R, (∀ p, x (π p) = x p) → ∀ p q, π.SameCycle p q → x p = x q := by
    rintro x hx p q ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hx, ih]
    | pred k ih =>
      rw [ih, ← hx ((π ^ (-(k : ℤ) - 1)) p), ← Equiv.Perm.mul_apply, ← zpow_one_add,
        add_sub_cancel]
  rw [numColourings, Nat.card_eq_fintype_card (α := Quotient (Equiv.Perm.SameCycle.setoid π)),
    ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => Quotient.lift x.1 (hcyc x.1 ((key x.1).1 x.2))
      invFun := fun f => ⟨fun p => f (Quotient.mk _ p), (key _).2 fun p =>
        congrArg f (Quotient.sound
            (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl π p)))⟩
      left_inv := fun x => rfl
      right_inv := fun f => funext fun q => Quotient.inductionOn q fun p => rfl }

/-- Markov equivalent braids have permutations with equally many cycles. -/
theorem MarkovEquivalent.card_cycles_eq {m : ℕ} {β : BraidGroup m} {γ : BraidGroup n}
    (h : MarkovEquivalent β γ) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm β))) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm γ))) := by
  have h' := h.numColourings_eq (1 : (ZMod 2)ˣ)
  rw [numColourings_one, numColourings_one, ZMod.card] at h'
  exact Nat.pow_right_injective le_rfl h'

end Canon.BraidGroup
