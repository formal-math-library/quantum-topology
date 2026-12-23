import Canon.Bridge.Proofs.Lescop.GeneralSlope
import Canon.Published3.Manifold3.WalkerSlopeChange

/-!
# The change of Walker's invariant in the proofs

The proofs write the right-hand side of Walker's surgery formula for two slopes with a primitive
class `y`, a class `x` with `⟨x, y⟩ = 1` and a number `δ`.  It is the official change of Walker's
invariant for the rational longitude `δ y`, and so it does not depend on `x`.

## Main result

* `Published3.Links.WalkerSlopes.slopeJump_eq`: the two numbers are the same.
-/

namespace Published3.Links.WalkerSlopes

open Casson.IsWalkerInvariant

/-- The signed Dedekind sum depends on its first argument modulo the second one. -/
theorem signedDedekindSum_add_mul (h k m : ℤ) :
    signedDedekindSum (h + k * m) m = signedDedekindSum h m := by
  rw [signedDedekindSum, signedDedekindSum, ← dedekindSum_add_intCast_mul h (k * m.sign), mul_assoc,
    Int.sign_mul_natAbs]

/-- **The change between two slopes.** -/
theorem slopeJump_eq {x y : ℤ × ℤ} (h : bracket x y = 1) {δ : ℕ} (hδ : 0 < δ) (a b : ℤ × ℤ)
    (Γ : ℚ) : slopeJump x y a b δ Γ = walkerSlopeChange a b (δ * y.1, δ * y.2) Γ := by
  have h1 : Int.gcd y.1 y.2 = 1 :=
    Int.isCoprime_iff_gcd_eq_one.1 ⟨-x.2, x.1, by rw [← h, bracket]; ring⟩
  have hδ' : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hy : y.1 * Int.gcdA y.1 y.2 + y.2 * Int.gcdB y.1 y.2 = 1 := by
    rw [← Int.gcd_eq_gcd_ab, h1, Nat.cast_one]
  have hs : ∀ c : ℤ × ℤ,
      signedDedekindSum (bracket (Int.gcdB y.1 y.2, -Int.gcdA y.1 y.2) c) (bracket y c) =
        signedDedekindSum (bracket x c) (bracket y c) := fun c => by
    rw [← signedDedekindSum_add_mul (bracket x c)
      (bracket x (Int.gcdB y.1 y.2, -Int.gcdA y.1 y.2))]
    congr 1
    simp only [bracket] at h ⊢
    linear_combination (x.1 * c.2 - x.2 * c.1) * hy -
      (Int.gcdB y.1 y.2 * c.2 + Int.gcdA y.1 y.2 * c.1) * h
  have hb : ∀ c : ℤ × ℤ, (bracket c (δ * y.1, δ * y.2) : ℚ) = δ * bracket c y := fun c => by
    simp only [bracket]
    push_cast
    ring
  simp only [walkerSlopeChange, slopeJump, Int.gcd_mul_left, Int.natAbs_natCast, h1, mul_one,
    Int.mul_ediv_cancel_left _ hδ', hs, hb]
  ring

end Published3.Links.WalkerSlopes
