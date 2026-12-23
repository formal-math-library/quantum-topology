import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe

/-!
# Framings of the unknot

Turning the framing of the round circle realises every integer as a framing number.
-/

noncomputable section

namespace Canon.CircleFraming

open HopfPair
open scoped ContDiff

/-- Every integer is the framing number of a framed round circle. -/
theorem exists_framingNumber_unlink_one (n : ℤ) :
    ∃ (F : SpatialFramedLink) (i : Fin F.numComponents),
      F.toLink = Link.unlink 1 ∧ F.framingNumber i = n := by
  have hγ : ∀ i : Fin (Link.unlink 1).numComponents, IsShadowImmersed ((Link.unlink 1).curve i) :=
    fun i => ⟨(Link.unlink 1).smooth i, (Link.unlink 1).periodic i, fun t => by
      rw [curve_unlink_one, deriv_horizontalCircle]
      simp only [Matrix.cons_val]
      rw [show (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) ^ 2 +
          (2 * Real.pi * Real.cos (2 * Real.pi * t)) ^ 2 = (2 * Real.pi) ^ 2 by
        linear_combination (2 * Real.pi) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
      positivity⟩
  have hz : ∀ i t, (Link.unlink 1).curve i t 2 = 0 := fun i t => by
    rw [curve_unlink_one]; simp [horizontalCircle]
  obtain ⟨K, hK⟩ := (hγ ⟨0, Nat.one_pos⟩).exists_hasPushOffLinking_turned
    (fun s t e => ((Link.unlink 1).eq_imp _ _ s t e).2) (t₀ := 0) fun s h₀ h₁ => by
      obtain ⟨k, hk⟩ := ((Link.unlink 1).eq_imp ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ 0 s
        (PiLp.ext fun j => by
          fin_cases j
          exacts [h₀.symm, h₁.symm, (hz _ _).trans (hz _ _).symm])).2
      exact ⟨k, hk⟩
  refine ⟨⟨Link.unlink 1, fun _ => turnedField ((Link.unlink 1).curve ⟨0, Nat.one_pos⟩)
    fun t => ((n - K : ℤ) : ℝ) * (2 * Real.pi) * t, fun i => ?_⟩, ⟨0, Nat.one_pos⟩, rfl, ?_⟩
  · change Fin 1 at i
    fin_cases i
    exact (hγ ⟨0, Nat.one_pos⟩).isFraming_turnedField (contDiff_const.mul contDiff_id)
      (k := n - K) fun t => by ring
  · refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ ?_
    simpa using hK (n - K)

end Canon.CircleFraming
