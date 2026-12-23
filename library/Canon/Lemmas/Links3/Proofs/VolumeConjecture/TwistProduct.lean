import Canon.Published3.Algebra.IntegerPochhammer
import Canon.VolumeConjecture.Modularity.Proofs.CuspData

/-!
# Products of twisted factors

The summands of the Kashaev invariant near a cusp contain the products
`VolumeConjecture.ModularityAux.twistProduct ζ w lo r` of the factors `1 - w ζ ^ t` over
`lo < t ≤ lo + r`, inverted where the integer `r` is negative.  They are `q`-Pochhammer symbols with
an integer as subscript.
-/

open Finset

namespace Published3.Links.TwistProduct

/-- **Twisted products**: the product of the factors `1 - w ζ ^ t` over `lo < t ≤ lo + r` is the
`q`-Pochhammer symbol `(w ζ ^ (lo + 1); ζ)_r`. -/
theorem twistProduct_eq {K : Type*} [Field K] {ζ : K} (hζ : ζ ≠ 0) (w : K) (lo r : ℤ) :
    VolumeConjecture.ModularityAux.twistProduct ζ w lo r =
      qPochhammerInt (w * ζ ^ (lo + 1)) ζ r := by
  rcases r with n | m
  · simp only [VolumeConjecture.ModularityAux.twistProduct, qPochhammerInt, Ring.qPochhammer,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.toNat_neg_natCast, range_zero, prod_empty,
      div_one]
    exact prod_congr rfl fun t _ => by rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hζ]
  · have h1 : (Int.negSucc m).toNat = 0 := rfl
    have h2 : (-Int.negSucc m).toNat = m + 1 := rfl
    rw [VolumeConjecture.ModularityAux.twistProduct, qPochhammerInt, Ring.qPochhammer, h1, h2,
      range_zero, prod_empty, one_div, ← prod_range_reflect]
    refine congrArg _ (prod_congr rfl fun t ht => ?_)
    have ht := mem_range.1 ht
    rw [mul_assoc, mul_assoc, ← zpow_natCast, ← zpow_add₀ hζ, ← zpow_add₀ hζ]
    congr 3
    omega

end Published3.Links.TwistProduct
