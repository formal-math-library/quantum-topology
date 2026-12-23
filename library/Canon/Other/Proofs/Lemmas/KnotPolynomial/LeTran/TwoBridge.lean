import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.Parity
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalSkeinFinite
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.DegreeBound
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Existence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.TwoBridge
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.UnknotComplement
import Canon.Other.Proofs.Lemmas.Skein.Localized.Transport
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot

/-!
# Two-bridge knots meet the last two conditions of Lê and Tran

For a hyperbolic two-bridge knot the localised skein module is finitely generated, so the coloured
Jones function has a recurrence polynomial; as the knot is knotted and has an adequate diagram,
this has degree more than one in `L`.

## Main results

* `Canon.Knot.finite_and_recurrence_of_isTwoBridge`
-/

noncomputable section

open Polynomial LaurentPolynomial
open Canon.UnorientedVirtualTangleDiagram (denominatorClosure rationalTangle
  odd_of_represents_denominatorClosure)

-- Needed to find the module structure over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon

/-- A hyperbolic knot is knotted. -/
theorem not_isUnknot_of_isHyperbolicKnot {L : Link} (h : IsHyperbolicKnot L.sphereImage) :
    ¬L.IsUnknot := fun hL => by
  obtain ⟨v, hv⟩ := h.2
  obtain ⟨g, -, hg⟩ := hL.areAmbientIsotopic_sphereImage
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image g
    (hg.trans (Knot.sphereImage_unknot : (Link.unlink 1).sphereImage = standardCircle))
  exact not_hasHyperbolicVolume_standardCircle_compl v (hv.congr e)

namespace Knot

/-- A hyperbolic two-bridge knot has a finitely generated localised skein module and recurrence
polynomials of degree more than one in `L`. -/
theorem finite_and_recurrence_of_isTwoBridge {K : Knot} (h : K.1.IsTwoBridge)
    (hK : IsHyperbolicKnot K.1.sphereImage) :
    Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule ∧
      ∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
        IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
            (isUnit_T (R := ℂ) 2).unit
            (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
          1 < α.natDegree := by
  have hu := not_isUnknot_of_isHyperbolicKnot hK
  obtain ⟨l, hl⟩ := h
  have hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings :=
    Nat.pos_of_ne_zero fun h0 => hu (hl.isUnknot_of_numCrossings_le_one
      (hl.numComponents_eq.trans K.2) (h0.le.trans zero_le_one))
  have hd : (continuedFractionPair l).2 ≠ 0 := fun h0 => by
    have := odd_of_represents_denominatorClosure hl hc
    simp [h0] at this
  obtain ⟨p, m, hp, ht⟩ : ∃ p m, p ≠ 0 ∧ K.1.IsTwoBridgeOfType p m := by
    refine ⟨(continuedFractionPair l).2.natAbs, (continuedFractionPair l).2.sign *
      (continuedFractionPair l).1, Int.natAbs_ne_zero.2 hd, l, hl, ?_⟩
    rcases hd.lt_or_gt with hn | hn
    · exact .inr ⟨by omega, .inl (by simp [Int.sign_eq_neg_one_of_neg hn])⟩
    · exact .inl ⟨by omega, .inl (by simp [Int.sign_eq_one_of_pos hn])⟩
  obtain ⟨K', hiso, hK'⟩ := PlatModel.exists_knot_image_platSet_twistWord hl hc
  obtain ⟨X, hX⟩ := K'.exists_meridianAction (isUnit_T (R := ℂ) 1).unit
  have := PlatModel.finite_aeval_meridian_twistWord hK' hd _ _ X hX
  have := localizedSkeinModule_finite X hX
  have hfin := localizedSkeinModule_finite_of_isIsotopic (K := K') (K' := K) hiso.symm
  refine ⟨hfin, fun D hD => ?_⟩
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin (R := LocalizedMeridianRing)
    (M := K.LocalizedSkeinModule)
  obtain ⟨P, hP, -, hann⟩ := exists_annihilator_coloredJones hD g hg
  obtain ⟨α, hα⟩ := exists_isRecurrencePolynomial hP hann
  exact ⟨α, hα, two_le_natDegree_of_isTwoBridgeOfType hu ht hp hD hα⟩

end Knot

end Canon

end
