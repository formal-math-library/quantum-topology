import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidSeries

/-!
# The framing numbers of a labelled closure as self-writhes

On a labelled closure the circles of the closed word are the components, and the framing number
of a component is the self-writhe of its circle.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.framingNumber_eq_closedBraidSelfWrithe`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord FiniteType.LMO

/-- The framing number of a component of a labelled closure is the self-writhe of its circle. -/
theorem IsLabelledClosure.framingNumber_eq_closedBraidSelfWrithe {n : ℕ} {w : BraidWord n}
    {F : SpatialFramedLink} {f : Fin n → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F f) (p : Fin n) :
    F.framingNumber (f p) = closedBraidSelfWrithe w (closedBraidCircle w p) := by
  rw [h.framingNumber_eq_crossingLabelSum, closedBraidSelfWrithe, crossingLabelSum_eq_sum,
    crossingLabelSum_eq_sum]
  simp only [Function.comp_apply, h.apply_eq_iff, ← closedBraidCircle_eq_iff, ite_mul, one_mul,
    zero_mul, ite_and]

end Canon.BraidGroup

end
