/-
A link of the 3-sphere whose last component lies on a meridian, as a link with a meridian added.
-/
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Reparam
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SpaceTube

/-!
# The last component on a meridian

* `Knot.Link.exists_hasMeridian_of_carrier_eq`: if the last component of a link of the 3-sphere has
  the image of a meridian of another component and links it once, then the link is in space the link
  of the other components with this meridian added.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.Link

/-- **The last component on a meridian.**  If the last component of a link of the 3-sphere has the
image of a meridian of the component `j` in a tube of the others, and links `j` once, then the link
is in space the link of the others with the meridian of `j` added. -/
theorem exists_hasMeridian_of_carrier_eq {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (T : Tube (L.sublink Fin.castSuccEmb)) (j : Fin n)
    (hc : (L.component (Fin.last n)).carrier = (T.meridian j).carrier)
    (hlk : L.sphereLinkingNumber j.castSucc (Fin.last n) = 1) :
    ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
      K.toSphere.IsotopicB (L.sublink Fin.castSuccEmb) ∧ K.HasMeridian j K' ∧
        K'.toSphere.IsotopicB L := by
  obtain ⟨K₀, S, hK₀, -, hc₀⟩ := FurtherNotions.PlumbingWRT.exists_tube_space T j hc
  obtain ⟨b, θ, hθ, hpos, hper, hK⟩ := FurtherTheory.exists_reparam_of_carrier_eq
    (K := (K₀.component (Fin.last n)).toSphere) (K' := (S.meridian j).toSphere)
    (by rw [carrier_toSphere, carrier_toSphere, hc₀])
  set S' := S.conjOn fun _ => b
  have hm : ∀ t, K₀ (Fin.last n) t = S'.withMeridianLink j (Fin.last n) (θ t) := fun t => by
    rw [Tube.withMeridianLink_last]
    refine stereoInv_injective ((hK t).trans (congrArg stereoInv ?_))
    show S j (0, Complex.exp (flip b (θ t) * Complex.I)) =
      S j (Tube.discConjIf b (0, Complex.exp (θ t * Complex.I)))
    cases b
    · rfl
    · refine congrArg (fun w => S j (0, w)) ?_
      show _ = (starRingEnd ℂ) _
      rw [← Complex.exp_conj]
      simp [flip]
  have hiso : (S'.withMeridianLink j).IsotopicB K₀ := by
    refine isotopic_of_reparam (Fin.lastCases θ fun _ => id)
      (Fin.lastCases (by simpa using hθ) fun i => by simpa using contDiff_id)
      (Fin.lastCases (by simpa using hpos) fun i => by simp)
      (Fin.lastCases (by simpa using hper) fun i => by simp)
      (Fin.lastCases (fun t => ?_) fun i t => ?_)
    · rw [Fin.lastCases_last, hm]
    · rw [Fin.lastCases_castSucc, Tube.withMeridianLink_castSucc]
      rfl
  refine ⟨K₀.sublink Fin.castSuccEmb, S'.withMeridianLink j, hK₀.sublink _,
    hasMeridian_of_linkingNumber (S'.scale 2 two_ne_zero)
      (fun i t => Tube.withMeridianLink_castSucc _ _ _ _) (fun t => ?_) ?_,
    hiso.toSphere.trans hK₀⟩
  · rw [Tube.withMeridianLink_last, Tube.scale_apply]
    refine congrArg (fun w => S' j (0, w)) ?_
    push_cast
    ring
  · rw [← sphereLinkingNumber_toSphere, (hiso.toSphere.trans hK₀).sphereLinkingNumber_eq, hlk]

end Knot.Link

end
