import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Blow-downs as surgeries on a unit circle

The full twist moves nothing outside the ball of radius two, so removing a split unit circle
framed `±1` is surgery on that circle.

## Main results

* `Canon.SpatialFramedLink.IsUnitCircleAdded.isUnitCircleSurgery`
* `Canon.SpatialFramedLink.IsBlowUp.isUnknotSurgery`
-/

noncomputable section

namespace Canon.SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- A split unit circle framed `±1` is removed by surgery on it. -/
theorem IsUnitCircleAdded.isUnitCircleSurgery (h : A.IsUnitCircleAdded B) :
    B.IsUnitCircleSurgery A := by
  obtain ⟨e, hK, hf, hk⟩ := h
  refine ⟨e, B.framingNumber (e none), hf, hK, rfl, fun k t => ?_⟩
  obtain ⟨hc, hv, hn⟩ := hk k
  rw [hc, hv]
  have he := fullTwist_eventuallyEq_id (-B.framingNumber (e none)) (hn t)
  refine ⟨fun hw => ?_, he.self_of_nhds.symm, by simp [he.fderiv_eq]⟩
  have h4 : ‖A.curve k t‖ ^ 2 = A.curve k t 0 ^ 2 + A.curve k t 1 ^ 2 + A.curve k t 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  have := (sq_le_one_iff_abs_le_one _).2 hw.2
  nlinarith [hn t, hw.1]

/-- A blow-up is the inverse of a surgery on an unknot. -/
theorem IsBlowUp.isUnknotSurgery {L L' : SpatialFramedLink} (h : L.IsBlowUp L') :
    L'.IsUnknotSurgery L :=
  let ⟨A, B, hA, hAB, hB⟩ := h
  ⟨B, A, hB.symm, hAB.isUnitCircleSurgery, hA.symm⟩

end Canon.SpatialFramedLink
