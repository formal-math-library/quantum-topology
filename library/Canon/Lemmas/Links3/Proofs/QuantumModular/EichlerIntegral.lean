import Canon.Lemmas.EichlerIntegral.HalfWeight
import Canon.Lemmas.EichlerIntegral.KontsevichFunction
import Canon.Lemmas.EichlerIntegral.RationalLimit
import Canon.Lemmas.Links3.Proofs.QuantumModular.EtaSign
import Canon.Published3.QuantumModular.LowerFactor
import Canon.Published3.QuantumModular.RadialLimit
import Canon.Published3.QuantumModular.StrangeIdentity

/-!
# Eichler integrals and Kontsevich's function

The series, limits and factors in the lemmas on Eichler integrals are the official ones. There the
series are functions of a complex number, of which only the values on the upper half-plane matter,
and the factor of automorphy has weight `1 / 2`.

## Main results

* `Published3.Links.EichlerIntegral.series_coe`: partial theta series.
* `Published3.Links.EichlerIntegral.radialValue_eq`: their radial limits.
* `Published3.Links.EichlerIntegral.halfWeight_eq`: the factor of automorphy.
* `Published3.Links.EichlerIntegral.etaEichler_coe`: the Eichler integral of the eta function.
* `Published3.Links.EichlerIntegral.kontsevichPhi_eq`: Kontsevich's function.
-/

noncomputable section

namespace Published3.Links.EichlerIntegral

open Complex _root_.EichlerIntegral
open scoped Real Topology UpperHalfPlane MatrixGroups

variable {M : ℕ}

/-- **Partial theta series.** The two series agree on the upper half-plane. -/
theorem series_coe (j : ℕ) (ψ : ZMod M → ℂ) (τ : ℍ) : series j ψ τ = partialTheta ψ j τ :=
  rfl

/-- **Radial limits.** The limits of the series at the rational numbers agree. -/
theorem radialValue_eq (j : ℕ) (ψ : ZMod M → ℂ) (x : ℚ) :
    radialValue j ψ x = radialLimit (partialTheta ψ j) x := by
  refine congrArg Filter.lim (Filter.map_congr ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < ((x : ℂ) + t * I).im := by simpa using ht
  rw [← series_coe, UpperHalfPlane.ofComplex_apply_of_im_pos h]

/-- **The factor of automorphy** in the lemmas is the one of weight `1 / 2`. -/
theorem halfWeight_eq (γ : SL(2, ℤ)) (z : ℂ) :
    halfWeight γ z = lowerAutomorphyFactor (1 / 2) γ z := by
  rw [halfWeight, lowerAutomorphyFactor, moebDen]
  rcases lt_trichotomy (γ 1 0) 0 with h | h | h
  · rw [if_neg h.not_gt, if_pos h, if_neg h.ne, Int.sign_eq_neg_one_of_neg h]
    push_cast
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  · simp [h]
  · rw [if_pos h, if_neg h.ne', Int.sign_eq_one_of_pos h]
    push_cast
    congr 1
    · congr 1
      ring
    · congr 1
      ring

/-- **The Eichler integral of the eta function.** The two functions agree on the upper
half-plane. -/
theorem etaEichler_coe (τ : ℍ) : etaEichler τ = etaEichlerIntegral τ := by
  refine congrArg (-(1 / 2) * ·) (tsum_congr fun n => ?_)
  have h : (sign12 n : ℂ) = QuantumModular.minimalModelSign 2 3 1 1 (n : ZMod 12).val := by
    rw [← etaSign_natCast, ← EtaSign.etaSign_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h, pow_one]
  congr 2
  push_cast
  ring

/-- **Kontsevich's function.** The two functions on the rational numbers agree. -/
theorem kontsevichPhi_eq (x : ℚ) : kontsevichPhi x = kontsevichFunction x := by
  rw [kontsevichPhi, kontsevichFunction]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun n _ => Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ']

end Published3.Links.EichlerIntegral
