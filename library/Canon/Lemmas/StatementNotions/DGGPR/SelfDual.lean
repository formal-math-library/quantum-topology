import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A certificate against self-duality of a representation

Let `T` and `U` be operators on a space over a field of characteristic `2`, both of order dividing
`4`, such that `T² - 1` has values on one line and moves a vector `o` by `w ≠ 0` along it, `U`
fixes `o` and `U² - 1` has a non-zero multiple of `w` among its values.  No non-degenerate bilinear
form is preserved up to scalars by `T` and `U`, and none makes `T` and `U` symmetric up to scalars.

## Main results

* `StatementNotions.DGGPR.not_injective_of_twists`.
-/

namespace StatementNotions.DGGPR

/-- No injection into the dual space intertwines `T` and `U` up to scalars with their
inverse transposes or with their transposes. -/
theorem not_injective_of_twists {k W : Type*} [Field k] [CharP k 2] [AddCommGroup W] [Module k W]
    (T U : W →ₗ[k] W) (hT4 : ∀ p, T (T (T (T p))) = p) (hU4 : ∀ p, U (U (U (U p))) = p)
    {o w z : W} {c : k} (hw : w ≠ 0) (hc : c ≠ 0) (hTo : T (T o) = o + w)
    (hT : ∀ p, ∃ l : k, T (T p) = p + l • w) (hUo : U o = o) (hUz : U (U z) = z + c • w)
    (B : W →ₗ[k] Module.Dual k W) (hB : Function.Injective B) (s t : k)
    (h : (∀ p q, B (T p) (T q) = s * B p q) ∧ (∀ p q, B (U p) (U q) = t * B p q) ∨
      (∀ p q, B (T p) q = s * B p (T q)) ∧ ∀ p q, B (U p) q = t * B p (U q)) : False := by
  obtain ⟨p₀, q₀, h0⟩ : ∃ p q, B p q ≠ 0 := by
    by_contra hB0
    push Not at hB0
    exact hw (hB (LinearMap.ext fun q => by simp [hB0]))
  have unit_of : ∀ r : k, B p₀ q₀ = r ^ 4 * B p₀ q₀ → r * r = 1 := fun r hr => by
    have h4 : (r * r) * (r * r) = 1 := by
      refine mul_right_cancel₀ h0 ((?_ : _ = r ^ 4 * B p₀ q₀).trans (hr.symm.trans
        (one_mul _).symm))
      ring
    exact CharTwo.sq_inj.1 (show (r * r) ^ 2 = 1 ^ 2 by rw [sq, h4, one_pow])
  have hTw : T (T w) = w := by
    have h1 : T (T w) + w = 0 := add_left_cancel (a := o) (by
      conv_rhs => rw [add_zero, ← hT4 o, hTo, map_add, map_add, hTo]
      abel)
    have hneg : -w = w := neg_eq_of_add_eq_zero_left (by
      rw [← two_smul k, CharTwo.two_eq_zero, zero_smul])
    rw [eq_neg_of_add_eq_zero_left h1, hneg]
  obtain ⟨key, hUkey⟩ : (∀ p, ∀ l : k, T (T p) = p + l • w →
        l * B o w + B w p = 0 ∧ l * B w o + B p w = 0) ∧ B w o = 0 := by
    rcases h with ⟨hT', hU'⟩ | ⟨hT', hU'⟩
    · have hs : s * s = 1 := unit_of s (by
        conv_lhs => rw [← hT4 p₀, ← hT4 q₀, hT', hT', hT', hT']
        ring)
      have ht : t * t = 1 := unit_of t (by
        conv_lhs => rw [← hU4 p₀, ← hU4 q₀, hU', hU', hU', hU']
        ring)
      have hTT : ∀ p q, B (T (T p)) (T (T q)) = B p q := fun p q => by
        rw [hT', hT', ← mul_assoc, hs, one_mul]
      have hww : B w w = 0 := by
        have e := hTT w o
        rw [hTw, hTo, map_add, add_eq_left] at e
        exact e
      refine ⟨fun p l hp => ⟨?_, ?_⟩, ?_⟩
      · have e := hTT o p
        simp only [hTo, hp, map_add, map_smul, LinearMap.add_apply, 
          smul_eq_mul, hww] at e
        linear_combination e
      · have e := hTT p o
        simp only [hTo, hp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hww] at e
        linear_combination e
      · have e : B (U (U z)) (U (U o)) = B z o := by rw [hU', hU', ← mul_assoc, ht, one_mul]
        simp only [hUo, hUz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, add_eq_left, mul_eq_zero, hc, false_or] at e
        exact e
    · have hs : s * s = 1 := unit_of s (by
        conv_lhs => rw [← hT4 p₀, hT', hT', hT', hT', hT4]
        ring)
      have ht : t * t = 1 := unit_of t (by
        conv_lhs => rw [← hU4 p₀, hU', hU', hU', hU', hU4]
        ring)
      have hTT : ∀ p q, B (T (T p)) q = B p (T (T q)) := fun p q => by
        rw [hT', hT', ← mul_assoc, hs, one_mul]
      refine ⟨fun p l hp => ⟨?_, ?_⟩, ?_⟩
      · have e := hTT o p
        simp only [hTo, hp, map_add, map_smul, LinearMap.add_apply, smul_eq_mul] at e
        linear_combination e + l * B o w * (CharTwo.two_eq_zero (R := k))
      · have e := hTT p o
        simp only [hTo, hp, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul] at e
        linear_combination e + B p w * (CharTwo.two_eq_zero (R := k))
      · have e : B (U (U z)) o = B z (U (U o)) := by rw [hU', hU', ← mul_assoc, ht, one_mul]
        simp only [hUo, hUz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, add_eq_left, mul_eq_zero, hc, false_or] at e
        exact e
  have how : B o w = 0 := by
    have e := (key o 1 (by rw [hTo, one_smul])).1
    rwa [hUkey, one_mul, add_zero] at e
  refine hw (hB (LinearMap.ext fun q => ?_))
  obtain ⟨l, hl⟩ := hT q
  have e := (key q l hl).1
  rw [how, mul_zero, zero_add] at e
  simpa using e

end StatementNotions.DGGPR
