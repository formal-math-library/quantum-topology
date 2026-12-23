import Canon.Bridge.Proofs.CGP.State.Multidegree
import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# The parts of a multidegree: the two definitions agree

The vector space of a decorated surface is that of its translation into the other presentation of
decorated surfaces, and the part of the multidegree `k` of the one, `CGP.multidegreePart`, is the
part of the multidegree `-k` of the other, `Canon.multidegreePart`.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.Multidegree

open CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {P : Canon.StatePairing r}

/-- The isomorphism of the vector space of a decorated surface with that of its translation takes
the part of the multidegree `k` to the part of the multidegree `-k`. -/
theorem map_multidegreePart_equiv (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
    (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) :
    (multidegreePart S k).map
        ((isMonoidalTranslation_toOther hr).toIsTranslation.equiv hP hr S).toLinearMap =
      Canon.multidegreePart P S.toOther fun i => -k i := by
  have hF := isMonoidalTranslation_toOther hr
  refine map_multidegreePart_eq (S' := S.toOther)
    (Φ := fun M => haveI := M.1.2; Translation.state (toOtherTranslation r) M.2)
    (fun E hE W => haveI := hE; hF.toIsTranslation.equiv_mk hP hr W) (Equiv.refl _)
    (fun φ M => have := M.1.2; hP.vector_eq_of_isDiffeomorphic
      (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
      (isDiffeomorphic_state_toOther_degreeShift hF φ M.2))
    (fun _ => hP.exists_isStateSpaceMap_of_not_dvd hr _) fun _ => rfl

end SharedLemmasB.Multidegree
