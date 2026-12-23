/-
The arithmetic of the degree of the complement of a core circle in a lens space.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# The weights of the degree of a core complement

The degree vanishes on the slope `(p, -m)` and takes coprime weights `(a, b)` on the two
components of linking number `ℓ`.  So the weights are `± p` and `± m ℓ` and the core has degree
`± ℓ`.

## Main results

* `Manifold3.LensClassification.weights_of_relation`
* `Manifold3.LensClassification.modEq_of_natAbs`
-/

namespace Manifold3.LensClassification

/-- Coprime weights killed by the slope `(p, -m)` are `± p` and `± m ℓ`, with one sign `t` up to
the sign `d` of the axis. -/
theorem weights_of_relation {p : ℕ} (hp : 3 ≤ p) {m k j d ℓ a b : ℤ} (hkj : m * k + j * p = 1)
    (hd : IsUnit d) (hpℓ : IsCoprime (p : ℤ) ℓ) (hab : IsCoprime a b)
    (h : (p : ℤ) * d * b = m * ℓ * a) :
    ℓ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ (p : ℤ) ∣ a ∧ IsCoprime (p : ℤ) b ∧ ℓ ∣ b ∧ IsCoprime a ℓ ∧
      (a * (j * ℓ) + b * (k * d)).natAbs = ℓ.natAbs ∧ (b = m * ℓ ∨ b = -(m * ℓ)) := by
  have hd2 : d * d = 1 := by rcases Int.isUnit_iff.1 hd with rfl | rfl <;> rfl
  have hpm : IsCoprime (p : ℤ) m := ⟨j, k, by linear_combination hkj⟩
  have hp0 : (p : ℤ) ≠ 0 := by omega
  obtain ⟨t, rfl⟩ : (p : ℤ) ∣ a :=
    (hpm.mul_right hpℓ).dvd_of_dvd_mul_left ⟨d * b, by linear_combination -h⟩
  have hb : b = d * (m * ℓ) * t := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination d * h - p * b * hd2
  subst hb
  have ht : IsUnit t := hab.isUnit_of_dvd' (dvd_mul_left _ _) (dvd_mul_left _ _)
  have ht2 : t * t = 1 := by rcases Int.isUnit_iff.1 ht with rfl | rfl <;> rfl
  have h1 : ∀ u : ℤ, IsCoprime (p : ℤ) u → u ≠ 0 := fun u hu h0 => by
    rw [h0, isCoprime_zero_right, Int.isUnit_iff] at hu
    omega
  refine ⟨h1 ℓ hpℓ, mul_ne_zero hp0 ht.ne_zero,
    mul_ne_zero (mul_ne_zero hd.ne_zero (mul_ne_zero (h1 m hpm) (h1 ℓ hpℓ))) ht.ne_zero,
    dvd_mul_right _ _, ?_, ⟨d * m * t, by ring⟩, ?_, ?_, ?_⟩
  · exact (((isCoprime_mul_unit_left_right hd _ _).2 (hpm.mul_right hpℓ))).mul_right
      ⟨0, t, by linear_combination ht2⟩
  · exact hpℓ.mul_left ⟨t, 0, by linear_combination ht2⟩
  · rw [show (p : ℤ) * t * (j * ℓ) + d * (m * ℓ) * t * (k * d) = ℓ * t by
        linear_combination ℓ * t * hkj + m * ℓ * t * k * hd2,
      Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 ht, mul_one]
  · rcases Int.isUnit_iff.1 hd with rfl | rfl <;> rcases Int.isUnit_iff.1 ht with rfl | rfl <;>
      simp

/-- Congruences to `± 1` of `|ℓ|` and of `b = ± m ℓ` are congruences of `k` and `m k`, when
`ℓ = ± k` modulo `p`. -/
theorem modEq_of_natAbs {p : ℕ} {m k ℓ b : ℤ} (hb : b = m * ℓ ∨ b = -(m * ℓ))
    (hℓ : ℓ ≡ k [ZMOD p] ∨ ℓ ≡ -k [ZMOD p])
    (h : ((ℓ.natAbs : ℕ) : ℤ) ≡ 1 [ZMOD p] ∨ ((ℓ.natAbs : ℕ) : ℤ) ≡ -1 [ZMOD p] ∨
      b ≡ 1 [ZMOD p] ∨ b ≡ -1 [ZMOD p]) :
    k ≡ 1 [ZMOD p] ∨ k ≡ -1 [ZMOD p] ∨ m * k ≡ 1 [ZMOD p] ∨ m * k ≡ -1 [ZMOD p] := by
  have hc : ((ℓ.natAbs : ℕ) : ℤ) = ℓ ∨ ((ℓ.natAbs : ℕ) : ℤ) = -ℓ := by omega
  have key : ∀ x y : ℤ, (y = x ∨ y = -x) → y ≡ 1 [ZMOD p] ∨ y ≡ -1 [ZMOD p] →
      ∀ z, (x ≡ z [ZMOD p] ∨ x ≡ -z [ZMOD p]) → z ≡ 1 [ZMOD p] ∨ z ≡ -1 [ZMOD p] := by
    intro x y hy h1 z hz
    have hx : x ≡ 1 [ZMOD p] ∨ x ≡ -1 [ZMOD p] := by
      rcases hy with rfl | rfl
      · exact h1
      · rcases h1 with h1 | h1
        · exact Or.inr (by simpa using h1.neg)
        · exact Or.inl (by simpa using h1.neg)
    rcases hz with hz | hz
    · exact hx.imp hz.symm.trans hz.symm.trans
    · rcases hx with hx | hx
      · exact Or.inr (by simpa using (hz.symm.trans hx).neg)
      · exact Or.inl (by simpa using (hz.symm.trans hx).neg)
  rcases h with h | h | h | h
  · exact (key ℓ _ hc (Or.inl h) k hℓ).imp_right Or.inl
  · exact (key ℓ _ hc (Or.inr h) k hℓ).imp_right Or.inl
  all_goals
    refine Or.inr (Or.inr (key (m * ℓ) b hb (by tauto) (m * k) ?_))
    rcases hℓ with hℓ | hℓ
    · exact Or.inl (hℓ.mul_left m)
    · exact Or.inr (by simpa using hℓ.mul_left m)

end Manifold3.LensClassification
