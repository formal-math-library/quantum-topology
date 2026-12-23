import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber

/-!
# Framings of the round circle

The vertical framing of the horizontal unit circle has framing number zero, and the framing that
turns once from the radial towards the upward direction has framing number `-1`.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon.CircleFraming

open HopfPair GaussIntegral

lemma hasPushOffLinking_up : HasPushOffLinking horizontalCircle (fun _ => up) 0 := by
  simpa [HasPushOffLinking] using eventually_gaussLinkingIntegral_up

lemma hasPushOffLinking_twistField : HasPushOffLinking horizontalCircle twistField (-1) := by
  simpa [HasPushOffLinking] using eventually_gaussLinkingIntegral_twist

lemma framingNumber_flatUnknot (i : Fin flatUnknot.numComponents) :
    flatUnknot.framingNumber i = 0 := by
  refine flatUnknot.framingNumber_eq_of_hasPushOffLinking i ?_
  have e : flatUnknot.curve i = horizontalCircle := curve_unlink_one i
  rw [e]
  exact hasPushOffLinking_up

lemma framingNumber_twistedUnknot (i : Fin twistedUnknot.numComponents) :
    twistedUnknot.framingNumber i = -1 := by
  refine twistedUnknot.framingNumber_eq_of_hasPushOffLinking i ?_
  have e : twistedUnknot.curve i = horizontalCircle := curve_unlink_one i
  rw [e]
  exact hasPushOffLinking_twistField

lemma not_areFramingsHomotopic_twist :
    ¬AreFramingsHomotopic horizontalCircle twistField fun _ => up := by
  rintro ⟨W, hW, hfr, h0, h1⟩
  have h := HasPushOffLinking.of_family (Γ := fun _ => horizontalCircle) (W := W)
    ((contDiff_euclidean.2 fun j => by fin_cases j <;> simp [horizontalCircle] <;> fun_prop :
      ContDiff ℝ ∞ horizontalCircle).comp contDiff_snd) hW
    (fun _ => periodic_horizontalCircle)
    (fun _ s t e => by
      have hc := curve_unlink_one ⟨0, Nat.one_pos⟩
      exact ((Link.unlink 1).eq_imp ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ s t (hc.symm ▸ e)).2)
    (fun _ t =>
      curve_unlink_one ⟨0, Nat.one_pos⟩ ▸ (Link.unlink 1).deriv_ne_zero ⟨0, Nat.one_pos⟩ t) hfr (by rw [h0]; exact hasPushOffLinking_twistField)
  rw [h1] at h
  obtain ⟨ε, a, b⟩ := (h.and hasPushOffLinking_up).exists
  have : ((-1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := a.symm.trans b
  norm_num at this

end Canon.CircleFraming
