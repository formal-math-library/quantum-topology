/-
Cycles of the product of two involutions without fixed points.
-/
import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two cycles per closed curve

Let `α` and `τ` be involutions without fixed points of a finite set of darts, as the arcs of a link
diagram and the pairing of the darts by a smoothing of its crossings.  The closed curves of the
smoothing are the classes of `StateCircles.circleSetoid α τ`.  This file proves that the
permutation `τ α` has exactly two cycles on each closed curve, one for each direction in which the
curve can be followed.

* `StateCircles.card_sameCycle_quotient`: the permutation `τ α` has twice as many cycles as
  `circleSetoid α τ` has classes.

The file does not depend on the type of diagrams.
-/

open Equiv

namespace StateCircles

variable {H : Type*}

section Cycles

variable {α τ : Perm H}

/-- For involutions `α` and `τ`, conjugation by `α` inverts `τ α`, so `α` maps cycles of `τ α`
to cycles of `τ α`. -/
theorem sameCycle_alpha_iff (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) (x y : H) :
    (τ * α).SameCycle (α x) (α y) ↔ (τ * α).SameCycle x y := by
  have hα' : α⁻¹ = α := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hα x).symm
  have hτ' : τ⁻¹ = τ := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hτ x).symm
  have hconj : α * (τ * α) * α⁻¹ = (τ * α)⁻¹ := by
    rw [mul_inv_rev, hα', hτ']; ext x; simp [hα]
  have key : ∀ (k : ℤ) (z : H), α (((τ * α) ^ k) z) = ((τ * α) ^ (-k)) (α z) := by
    intro k z
    have h1 : α * (τ * α) ^ k * α⁻¹ = (τ * α) ^ (-k) := by
      rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
    rw [← h1]
    simp [Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have := key (-k) x
    rw [neg_neg, hk] at this
    rw [← hα y, ← this, hα]
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [← key, hk]⟩

/-- The closed curve through a dart `x` consists of the cycles of `x` and of `α x` under `τ α`. -/
theorem circleSetoid_iff_sameCycle (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) (x y : H) :
    circleSetoid α τ x y ↔ (τ * α).SameCycle x y ∨ (τ * α).SameCycle (α x) y := by
  constructor
  · intro h
    let T : Setoid H :=
      { r := fun x y => (τ * α).SameCycle x y ∨ (τ * α).SameCycle (α x) y
        iseqv :=
          { refl := fun x => Or.inl (Perm.SameCycle.refl _ x)
            symm := by
              rintro x y (h | h)
              · exact Or.inl h.symm
              · refine Or.inr ?_
                have := (sameCycle_alpha_iff hα hτ (α x) y).mpr h
                rw [hα] at this
                exact this.symm
            trans := by
              rintro x y z (h | h) (k | k)
              · exact Or.inl (h.trans k)
              · exact Or.inr (((sameCycle_alpha_iff hα hτ x y).mpr h).trans k)
              · exact Or.inr (h.trans k)
              · refine Or.inl ?_
                have := (sameCycle_alpha_iff hα hτ (α x) y).mpr h
                rw [hα] at this
                exact this.trans k } }
    have hle : circleSetoid α τ ≤ T := by
      apply circleSetoid_le
      · intro x; exact Or.inr (Perm.SameCycle.refl _ _)
      · intro x
        refine Or.inr ⟨1, ?_⟩
        rw [zpow_one, Perm.mul_apply, hα]
    exact hle h
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact circleSetoid_zpow α τ x k
    · exact Setoid.trans' _ (circleSetoid_left α τ x) (circleSetoid_zpow α τ (α x) k)

/-- If the involutions `α` and `τ` have no fixed points, a dart `x` and `α x` lie on different
cycles of `τ α`: the closed curve through `x` is traversed once in each direction. -/
theorem not_sameCycle_alpha (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) (x : H) : ¬ (τ * α).SameCycle x (α x) := by
  have hα' : α⁻¹ = α := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hα x).symm
  have hτ' : τ⁻¹ = τ := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hτ x).symm
  have hconj : α * (τ * α) * α⁻¹ = (τ * α)⁻¹ := by
    rw [mul_inv_rev, hα', hτ']; ext x; simp [hα]
  have key : ∀ (k : ℤ) (z : H), α (((τ * α) ^ k) z) = ((τ * α) ^ (-k)) (α z) := by
    intro k z
    have h1 : α * (τ * α) ^ k * α⁻¹ = (τ * α) ^ (-k) := by
      rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
    rw [← h1]
    simp [Perm.mul_apply]
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- `α` fixes the midpoint
    apply hαf (((τ * α) ^ j) x)
    rw [key, ← hk, ← Perm.mul_apply, ← zpow_add]
    congr 2; ring
  · -- `τ` fixes the dart after the midpoint
    apply hτf (α (((τ * α) ^ j) x))
    have h1 : τ (α (((τ * α) ^ j) x)) = ((τ * α) ^ (j + 1)) x := by
      rw [← Perm.mul_apply τ α, ← Perm.mul_apply, ← zpow_one_add]; congr 2; ring
    rw [h1, key, ← hk, ← Perm.mul_apply, ← zpow_add]
    congr 2; ring

/-- **Two cycles per closed curve.** For involutions `α`, `τ` without fixed points on a finite
set of darts, the permutation `τ α` has exactly twice as many cycles as there are closed curves:
each curve is traversed once in each direction. -/
theorem card_sameCycle_quotient [Finite H] (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x) :
    Nat.card (Quotient (Perm.SameCycle.setoid (τ * α))) = 2 * numCircles α τ := by
  classical
  let f : Quotient (circleSetoid α τ) × Bool → Quotient (Perm.SameCycle.setoid (τ * α)) :=
    fun p => if p.2 then Quotient.mk _ (α p.1.out) else Quotient.mk _ p.1.out
  -- the curve of a cycle
  let g : Quotient (Perm.SameCycle.setoid (τ * α)) → Quotient (circleSetoid α τ) :=
    Quotient.map' id fun x y h =>
      (circleSetoid_iff_sameCycle hα hτ x y).mpr (Or.inl h)
  have hg : ∀ p, g (f p) = p.1 := by
    rintro ⟨c, b⟩
    cases b
    · show g (Quotient.mk _ c.out) = c
      exact Quotient.out_eq c
    · show g (Quotient.mk _ (α c.out)) = c
      have : (Quotient.mk (circleSetoid α τ) (α c.out)) = Quotient.mk _ c.out :=
        Quotient.sound (Setoid.symm' _ (circleSetoid_left α τ c.out))
      exact this.trans (Quotient.out_eq c)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c, b⟩ ⟨c', b'⟩ h
      have hc : c = c' := by
        have := congrArg g h
        rwa [hg, hg] at this
      subst hc
      have hne : (Quotient.mk (Perm.SameCycle.setoid (τ * α)) (α c.out)) ≠
          Quotient.mk _ c.out := by
        intro h'
        exact not_sameCycle_alpha hα hαf hτ hτf c.out (Quotient.exact h').symm
      cases b <;> cases b'
      · rfl
      · exact absurd h.symm hne
      · exact absurd h hne
      · rfl
    · intro q
      induction q using Quotient.inductionOn with
      | h y =>
        have hrel : circleSetoid α τ (Quotient.mk (circleSetoid α τ) y).out y :=
          Quotient.exact (Quotient.out_eq _)
        rcases (circleSetoid_iff_sameCycle hα hτ _ _).mp hrel with h | h
        · exact ⟨(Quotient.mk _ y, false), Quotient.sound h⟩
        · exact ⟨(Quotient.mk _ y, true), Quotient.sound h⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]
  rfl

end Cycles

end StateCircles
