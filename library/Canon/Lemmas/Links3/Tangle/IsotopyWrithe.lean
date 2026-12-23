/-
The writhe of ribbon graphs without coupons is an isotopy invariant.
-/
import Canon.Lemmas.Links3.Tangle.AdditiveInvariant
import Canon.Published3.Tangle.CouponIsotopy

/-!
# The writhe as an isotopy invariant

Isotopic sliced diagrams without coupons have the same writhe.
-/

universe u v

namespace Published3

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- Isotopic diagrams without coupons have the same writhe. -/
theorem SlicedTangle.Isotopic.writhe_eq [IsEmpty K] {s t : List (TangleEnd I)}
    {T T' : SlicedTangle bot top s t} (h : T.Isotopic T') : T.writhe = T'.writhe := by
  refine LocallyEquivalent.wordSum_eq ElementaryTangle.sign (fun M M' h => ?_) h
  rcases h with h | ⟨-, k, -⟩ | ⟨k, -⟩
  · exact h.wordSum_sign
  · exact isEmptyElim k
  · exact isEmptyElim k

end Published3
