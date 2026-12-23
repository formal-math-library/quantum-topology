import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.CharacterVariety.Representation
import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Canon.Other.Proofs.Skein.LocalizedSkeinModule
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Conditions
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.CharacterCount
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.Conclusion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelFiniteNegative
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelFinitePositive
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridge
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridgeCharacters
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridgeFamilies

/-!
# Proof of the theorem of Lê and Tran on the AJ conjecture
-/

noncomputable section

open Polynomial LaurentPolynomial

-- Needed to find the module structure over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.KnotPolynomial

open CharacterVariety

/-- The theorem of Lê and Tran on the AJ conjecture, with its two families of knots.

Route: the proof of Lê and Tran. In Theorem 1 the component of the discrete faithful
representation, which they cite from Thurston and from Culler and Shalen, is
`exists_holonomyFamily` with `CharacterVariety.exists_curveModel`; the cited theorem of
Dunfield, that the restriction to the boundary torus is birational, is
`IsTube.exists_finset_character_eq`; the skein module at `t = -1`, cited from Bullock and from
Przytycki and Sikora, is used in `Knot.exists_span_of_character_count`; the recurrences from the
peripheral skeins, cited from Frohman, Gelca, Lofaro and Garoufalidis, and the factor `L - 1`,
cited from Lê, are in `Knot.mEssentiallyEqual_reduceAtNegOne_of_span` and
`eval_one_reduceAtNegOne`. In Theorem 2 the cited theorems of Lê on two-bridge knots are
`CharacterVariety.isReduced_characterRing_of_represents` and
`Knot.finite_and_recurrence_of_isTwoBridge`; those of Macasieb, Petersen and van Luijk, of Burde and
of the appendix are the three cases of
`CharacterVariety.isTwoBridge_ncard_componentIdeals_of_family`; that of Mattman and the reducedness
of the character ring are `PretzelTwoThree.componentIdeals_of_mulEquiv`; the breadth of the
coloured Jones function, cited from Garoufalidis, is replaced by a semi-adequate diagram,
`Knot.exists_semiAdequate_of_isPretzel`; finiteness for the pretzel knots is
`Knot.IsPretzel.finite_localizedSkeinModule` with
`PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_three_le` and
`Knot.IsPretzel.finite_localizedSkeinModule_of_neg`.
Departures: instead of the ideals of the quantum torus and the surjectivity of the peripheral map,
counting characters bounds the rank of the localised skein module, and that bounds the recurrence
polynomial. Birationality is proved from hyperbolic Dehn filling and volumes. Irreducibility and
reducedness for the pretzel knots come from a resultant. Of the lemmas on degrees for their skein
modules, the case `n ≥ 3` is proved by counting crossings with two arcs; for `n ≤ -1`, where the library does not use them as stated, twist recursions reduce it to the parameters `-1` and `0`. -/
theorem hasAJProperty_leTran_proved :
    (∀ K : Knot, IsHyperbolicKnot K.1.sphereImage →
      (∀ x : ↥(K.1.sphereImage)ᶜ,
        HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x)) →
      (∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x))) →
      Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule →
      (∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
        IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
            (isUnit_T (R := ℂ) 2).unit
            (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
          1 < α.natDegree) →
      K.HasAJProperty) ∧
    (∀ K : Knot, IsHyperbolicKnot K.1.sphereImage →
      ((∃ n : ℤ, K.IsPretzel [-2, 3, 6 * n + 1] ∨ K.IsPretzel [-2, 3, 6 * n - 1]) ∨
        (K.1.IsTwoBridge ∧ ∀ x : ↥(K.1.sphereImage)ᶜ,
          (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2)) →
      (∀ x : ↥(K.1.sphereImage)ᶜ,
        HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x)) ∧
      (∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x))) ∧
      Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule ∧
      (∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
        IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
            (isUnit_T (R := ℂ) 2).unit
            (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
          1 < α.natDegree) ∧
      K.HasAJProperty) ∧
    ∀ K : Knot, IsHyperbolicKnot K.1.sphereImage →
      ((∃ k l : ℤ, k ≠ l ∧ K.1.IsDoubleTwist k l) ∨
        (∃ p : ℕ, Odd p ∧ p.Coprime 3 ∧ 3 < p ∧
          (K.1.IsTwoBridgeOfType p 3 ∨ K.1.IsTwoBridgeOfType p (-3))) ∨
        ∃ p m : ℕ, p.Prime ∧ Odd p ∧ Odd m ∧ m < p ∧ p.Coprime m ∧
          Nat.gcd ((p - 1) / 2) ((m - 1) / 2) = 1 ∧
            (K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m))) →
      K.1.IsTwoBridge ∧ ∀ x : ↥(K.1.sphereImage)ᶜ,
        (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  have part1 : ∀ K : Knot, IsHyperbolicKnot K.1.sphereImage →
      (∀ x : ↥(K.1.sphereImage)ᶜ,
        HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x)) →
      (∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x))) →
      Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule →
      (∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
        IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
            (isUnit_T (R := ℂ) 2).unit
            (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
          1 < α.natDegree) →
      K.HasAJProperty := fun K hK hG hR hF hrec => by
    obtain ⟨A, hA, hirr, g, hg⟩ := Knot.exists_irreducible_span hK hG hR
    exact Knot.hasAJProperty_of_span hA g hg hirr hrec
  refine ⟨part1, fun K hK hfam => ?_,
    fun K hK h => isTwoBridge_ncard_componentIdeals_of_family hK h⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ : (∀ x : ↥(K.1.sphereImage)ᶜ,
        HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x)) ∧
      (∀ x : ↥(K.1.sphereImage)ᶜ, IsReduced (characterRing (knotGroup K.1.sphereImage x))) ∧
      Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule ∧
      ∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
        IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
            (isUnit_T (R := ℂ) 2).unit
            (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α ∧
          1 < α.natDegree := by
    rcases hfam with ⟨n, hn⟩ | ⟨htwo, h2⟩
    · have hc := fun x => Knot.IsPretzel.characterConditions hn hK x
      obtain ⟨m, hm⟩ : ∃ m : ℤ, K.IsPretzel [-2, 3, 2 * m + 1] := by
        rcases hn with h | h
        · exact ⟨3 * n, by rwa [show 2 * (3 * n) + 1 = 6 * n + 1 by ring]⟩
        · exact ⟨3 * n - 1, by rwa [show 2 * (3 * n - 1) + 1 = 6 * n - 1 by ring]⟩
      have h2 := hm.two_le_abs_sub_one hK
      have hfin : Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule := by
        rcases le_abs.1 h2 with h | h
        · have := PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_three_le
            (n := m) (by omega)
          exact hm.finite_localizedSkeinModule
        · exact hm.finite_localizedSkeinModule_of_neg (by omega)
      exact ⟨fun x => (hc x).1, fun x => (hc x).2.2, hfin,
        fun D hD => Knot.exists_recurrencePolynomial_of_isPretzel hm hfin hD⟩
    · obtain ⟨hc, hr⟩ := Knot.characterConditions_of_isTwoBridge htwo hK h2
      obtain ⟨hf, hrec⟩ := Knot.finite_and_recurrence_of_isTwoBridge htwo hK
      exact ⟨hc, hr, hf, hrec⟩
  exact ⟨h₁, h₂, h₃, h₄, part1 K hK h₁ h₂ h₃ h₄⟩

end Canon.KnotPolynomial

end
