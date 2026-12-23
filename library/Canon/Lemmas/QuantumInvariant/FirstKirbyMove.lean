/-
The surgery formula and the first Kirby move on the braid word.
-/
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.AddKink

/-!
# The surgery formula and the first Kirby move on the braid word

The closure of the word `ReshetikhinTuraev.addKink w b` is the closure of `w` together with an
unknot of framing `±1` that is not linked with it: the first Kirby move.  The invariant with
the Kirby colour on every component is multiplied by the invariant of the unknot
(`WRT.Lie.kirbyValue_addKink`), the linking matrix gains one positive or one negative
eigenvalue, and the value of the surgery formula does not change
(`WRT.Lie.surgeryValue_addKink`), when the invariants of the two unknots do not vanish.
-/

universe u

namespace RatFunc

variable {K L : Type u} [Field K] [Field L] {f : K →+* L} {a : L}

/-- The evaluation of rational functions is multiplicative when one factor has a value that is
not zero: a pole of the other factor is then a pole of the product, and both sides are zero. -/
theorem eval_mul_of_eval_ne_zero (x : RatFunc K) {y : RatFunc K} (hy : eval f a y ≠ 0) :
    eval f a (x * y) = eval f a x * eval f a y := by
  have hdy := eval₂_denom_ne_zero hy
  have hny : Polynomial.eval₂ f a (num y) ≠ 0 := fun h => hy (by rw [eval, h, zero_div])
  by_cases hx : Polynomial.eval₂ f a (denom x) = 0
  · rw [eval_eq_zero_of_eval₂_denom_eq_zero hx, zero_mul]
    refine eval_eq_zero_of_eval₂_denom_eq_zero ?_
    by_contra hxy
    have y0 : y ≠ 0 := by
      rintro rfl
      exact hy (eval_zero f a)
    have h1 : denom x ∣ denom (x * y) * denom y⁻¹ := by
      have := denom_mul_dvd (x * y) y⁻¹
      rwa [mul_inv_cancel_right₀ y0] at this
    have h2 : denom x ∣ denom (x * y) * num y :=
      h1.trans (mul_dvd_mul_left _ (denom_inv_dvd y0))
    have h3 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a h2 hx
    rw [Polynomial.eval₂_mul] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact hxy h
    · exact hny h
  · exact eval_mul f a hx hdy

end RatFunc

namespace WRT

namespace Lie

open QuantumGroup QuantumInvariant ReshetikhinTuraev

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂ) {N n : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))

/-- **The invariant of a link and an unlinked unknot of framing `±1`**, with the Kirby colour on
every component and evaluated at `ζ`: the product of the invariant of the link and of the
invariant of the unknot, when the latter does not vanish. -/
theorem kirbyValue_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (hb : IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0) :
    IsStrongKirbyLevel.kirbyValue C ζ ρ col c (addKink w b) =
      IsStrongKirbyLevel.kirbyValue C ζ ρ col c w *
        IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool)) := by
  unfold IsStrongKirbyLevel.kirbyValue IsStrongKirbyColor.value at hb ⊢
  rw [braidValue_addKink]
  exact RatFunc.eval_mul_of_eval_ne_zero _ hb

/-- **The surgery formula and the first Kirby move on the braid word**: a crossing on two new
strands, which adds to the closure an unknot of framing `±1` that is not linked with it, does
not change the value of the surgery formula, when the invariants of the unknots with framing
`1` and `-1` do not vanish at `ζ`. -/
theorem surgeryValue_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (hp : IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, true)] : List (Fin (2 - 1) × Bool)) ≠ 0)
    (hm : IsStrongKirbyLevel.kirbyValue C ζ ρ col c ([(0, false)] : List (Fin (2 - 1) × Bool)) ≠
      0) :
    IsValue.surgeryValue C ζ ρ col c (addKink w b) = IsValue.surgeryValue C ζ ρ col c w := by
  unfold IsValue.surgeryValue
  rw [posInertia_linkingMatrix_addKink, negInertia_linkingMatrix_addKink]
  cases b
  · rw [kirbyValue_addKink C ζ ρ col c w false hm, if_neg Bool.false_ne_true,
      if_neg Bool.false_ne_true, add_zero, pow_succ]
    field_simp
  · rw [kirbyValue_addKink C ζ ρ col c w true hp, if_pos rfl, if_pos rfl, add_zero, pow_succ]
    field_simp

end Lie

end WRT
