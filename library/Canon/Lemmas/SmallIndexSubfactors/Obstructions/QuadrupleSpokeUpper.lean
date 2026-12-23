import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpoke

/-!
# Spokes with two univalent branches have index below five

The modulus `d` of a quadruple spoke satisfies `d ^ 2 - 2 = 2 r (n - 2)` for the increasing ratios
`r k = d cheb k / cheb (k + 1)`. These stay below `d` times the limit of `cheb k / cheb (k + 1)`,
so `d ^ 2 < 5`: the weeds Q and Q prime have no translate of index five or more.

## Main results

* `SmallIndexSubfactors.sq_modulus_lt_five_of_quadruple_spoke`.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

/-- For `d ^ 2 ≥ 5` the ratio `d cheb k / cheb (k + 1)` is below `3 / 2`. -/
theorem two_mul_cheb_lt {d : ℝ} (hd : 0 < d) (h5 : 5 ≤ d ^ 2) :
    ∀ k, 2 * (d * cheb d k) < 3 * cheb d (k + 1) ∧ 0 < cheb d k := by
  intro k
  induction k with
  | zero =>
    rw [cheb_zero, cheb_one]
    exact ⟨by linarith, one_pos⟩
  | succ k ih =>
    obtain ⟨h, hp⟩ := ih
    have hp1 : 0 < cheb d (k + 1) := by nlinarith
    refine ⟨?_, hp1⟩
    rw [show k + 1 + 1 = k + 2 by rfl, cheb_add_two]
    refine lt_of_mul_lt_mul_left ?_ hd.le
    nlinarith [mul_le_mul_of_nonneg_right h5 hp1.le]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **No spoke with two univalent branches has index five or more.** -/
theorem sq_modulus_lt_five_of_quadruple_spoke (hst : L.IsStandard) {n : ℕ}
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    {P B C : L.PrincipalVertex} {P' B' C' : L.dual.PrincipalVertex}
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') : L.modulus ^ 2 < 5 := by
  have hrel := relation_of_quadruple_spoke hst h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := h.two_le; omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel] at hrel
  by_contra! h5
  obtain ⟨hlt, hk⟩ := two_mul_cheb_lt L.modulus_pos h5 k
  nlinarith [mul_le_mul_of_nonneg_right h5 (two_mul_cheb_lt L.modulus_pos h5 (k + 1)).2.le]

end SmallIndexSubfactors
