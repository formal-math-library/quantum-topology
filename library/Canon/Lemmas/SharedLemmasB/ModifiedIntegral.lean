import Canon.Kontsevich.FinalFramedKnot
import Canon.Lemmas.LMO.UnknotClass

/-!
# The modified and the final framed integral of a knot

For a framed Morse knot the modified framed Kontsevich integral is the product of the final one and
of the element `ν`. As `ν` is not the unit, the two are never equal.
-/

open scoped Manifold

namespace SharedLemmasB.ModifiedIntegral

open ChordDiagram Kontsevich LMO

/-- For a framed Morse knot the modified framed integral is the final framed integral times `ν`. -/
theorem modifiedIntegral_eq_mul {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsMorse) :
    modifiedIntegral L = finalFramedKnotIntegral L.toLink (L.framing 0) * modifiedIntegral.nu := by
  have h : L.framing = fun _ => L.framing 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [finalFramedKnotIntegral, ← finalFramedIntegral_eq_mul, ← h, mul_comm,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL]
  rfl

/-- The element `ν` is not the unit: its term with two chords is not zero. -/
theorem nu_ne_one : modifiedIntegral.nu ≠ 1 := by
  intro h
  have h2 : (modifiedIntegral.nu 2 : Space ℂ 1) = 0 := by
    rw [h, Space.Completed.one_apply, if_neg (by norm_num)]
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_cross ℂ (0 : Fin 1)
  have h3 := congrArg ε (inverse_framedIntegral_hump_apply_two.symm.trans h2)
  rw [map_smul, map_sub, hε, hε, map_zero, if_neg (by decide), if_pos (by decide)] at h3
  norm_num at h3

/-- The modified and the final framed integral of a framed Morse knot are never equal. -/
theorem modifiedIntegral_ne {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : L.toLink.IsMorse) :
    modifiedIntegral L ≠ finalFramedKnotIntegral L.toLink (L.framing 0) := by
  rw [modifiedIntegral_eq_mul hL]
  intro h
  have hu : IsUnit (finalFramedKnotIntegral L.toLink (L.framing 0)) :=
    Space.Completed.isUnit_of_apply_zero _ (by
      rw [finalFramedKnotIntegral, ← finalFramedIntegral_eq_mul, finalFramedIntegral_apply_zero])
  exact nu_ne_one (hu.mul_left_cancel (h.trans (mul_one _).symm))

end SharedLemmasB.ModifiedIntegral
