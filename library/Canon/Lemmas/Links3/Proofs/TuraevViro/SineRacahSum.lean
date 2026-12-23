import Canon.Lemmas.Links3.Proofs.TuraevViro.StateSumWeights
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ShadowSumGrowth

/-!
# The quantum `6j`-symbol as a sum of products of sines

At the parameter `A` with `A ^ 2 = exp (2 π i / r)` the quantum integers are quotients of sines. The
official symbol `TuraevViro.sixJ` of six colours with even sums over the faces is the sum
`TuraevViro.ShadowLink.sineRacahSum r` of products of sines, divided by `2 sin (2 π / r)`.

## Main results

* `sixJ_eq_sineRacahSum_div`
-/

open TuraevViro.ShadowLink QuantumGroup VolumeConjecture

namespace Published3.Links.SineRacahSum

/-- The official quantum `6j`-symbol at `A ^ 2 = exp (2 π i / r)` is the sum in products of sines
divided by `2 sin (2 π / r)`. -/
theorem sixJ_eq_sineRacahSum_div {r : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : A ^ 2 = turaevViroRoot r)
    {i j k l m n : ℕ} (hijk : Even (i + j + k)) (himn : Even (i + m + n))
    (hjln : Even (j + l + n)) (hklm : Even (k + l + m)) :
    TuraevViro.sixJ A i j k l m n =
      ((sineRacahSum r (racahFaceSum i j k l m n) (racahQuadSum i j k l m n) /
        turaevViroZeta r : ℝ) : ℂ) := by
  rw [← quantumSixJ_sq_eq_sixJ, hA]
  refine quantumSixJ_turaevViroRoot hr i j k l m n ?_
  obtain ⟨a, ha⟩ := hijk
  obtain ⟨b, hb⟩ := himn
  obtain ⟨c, hc⟩ := hjln
  obtain ⟨d, hd⟩ := hklm
  omega

end Published3.Links.SineRacahSum
