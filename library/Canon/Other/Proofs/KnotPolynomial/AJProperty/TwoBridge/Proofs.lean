import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.CharacterVariety.MEssentialSets
import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Knot
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalSkeinFinite
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.Assembly
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.KnotZeroSet

/-!
# Proof of the AJ conjecture for two-bridge knots
-/

noncomputable section

open Polynomial LaurentPolynomial

namespace Canon.KnotPolynomial

open CharacterVariety

/-- Lê's theorem on two-bridge knots, with the twist knots as examples.

Route: the skein module of the exterior of `b(p, m)` is finite over the polynomials in the
meridian (`Link.IsTwoBridgeOfType.exists_finite_aeval_meridian`), so that `(p + 1) / 2` elements
span the localised module (`Knot.exists_span_twoBridge`, from the character ring at `t = -1`,
which is the cited theorem of Bullock and of Przytycki and Sikora). The pairing with the coloured
core turns skein relations into recurrences, as cited from Frohman, Gelca, Lofaro and Garoufalidis
(`Knot.exists_annihilator_coloredJones`): this gives existence and (a). For (b) a combination of
boundary curves that vanishes on the eigenvalue pairs has a power in `t + 1` times the module
(`Knot.exists_mEssentiallyEqualSets_reduceAtNegOne`). For (c) the root `L = 1` is the cited limit
of Melvin and Morton (`eval_one_reduceAtNegOne`), the degree is at least two by the breadth
of the coloured Jones function of an adequate diagram (`two_le_natDegree_of_isAdequate`), and
irreducibility leaves one divisor (`Knot.mEssentiallyEqual_reduceAtNegOne_of_span`). The cited
theorem of Hoste and Shanahan is `TwistKnot.exists_isReducedKnotAPolynomial`.
Departure: freeness of the skein module and the equality of the peripheral ideal at `t = -1` with
the kernel on the character ring are not proved: finiteness and the localisation at `t = -1`
suffice. The knot is replaced by an isotopic plat. -/
theorem aj_twoBridge_proved :
    (∀ (p m : ℕ) (K : Knot), Odd p → Odd m → m < p →
      K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m) →
      (∃ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A) ∧
      ∀ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A →
        (∀ D : LinkDiagram, D.Represents K.1 →
          (∃ α : (ℤ[T;T⁻¹])[X][X],
            IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
              (isUnit_T (R := ℂ) 2).unit
              (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α) ∧
          ∀ α : (ℤ[T;T⁻¹])[X][X],
            IsRecurrencePolynomial (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ))
              (isUnit_T (R := ℂ) 2).unit
              (fun n => AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (D.coloredJones n)) α →
            α.natDegree ≤ (p + 1) / 2 ∧
            ∃ S : Set (ℂ × ℂ), planeZariskiClosure S = S ∧
              S ⊆ {x : ℂ × ℂ | (((Polynomial.X - 1) * A).eval (Polynomial.C x.1)).eval x.2 = 0} ∧
              MEssentiallyEqualSets
                {x : ℂ × ℂ | ((reduceAtNegOne α).eval (Polynomial.C x.1)).eval x.2 = 0} S) ∧
        ((∃ B : ℤ[X][X], Irreducible B ∧
            B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A) →
          A.natDegree = (p - 1) / 2 → K.HasAJProperty)) ∧
    ∀ K : Knot, K.IsTwistKnot → ¬ K.1.IsUnknot →
      (∃ p m : ℕ, Odd p ∧ Odd m ∧ m < p ∧
        (K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m)) ∧
        ∃ A : ℂ[X][X], IsReducedKnotAPolynomial K.1.sphereImage A ∧
          (∃ B : ℤ[X][X], Irreducible B ∧
            B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A) ∧
          A.natDegree = (p - 1) / 2) ∧
      K.HasAJProperty := by
  refine and_iff_left_of_imp (fun key K hK hu => ?_) |>.2 ?_
  · obtain ⟨p, m, hp, hm, hmp, h, A, hA, hB, hd⟩ :=
      TwistKnot.exists_isReducedKnotAPolynomial hK hu
    exact ⟨⟨p, m, hp, hm, hmp, h, A, hA, hB, hd⟩,
      ((key p m K hp hm hmp h).2 A hA).2 hB hd⟩
  intro p m K hp hm hmp h
  have h1 : 1 < p := by obtain ⟨k, rfl⟩ := hm; omega
  obtain ⟨m', hm'⟩ : ∃ m' : ℤ, K.1.IsTwoBridgeOfType p m' := h.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨K', hiso, hK'⟩ := hm'.exists_finite_aeval_meridian h1
  have ht : K'.1.IsTwoBridgeOfType p m' := by
    obtain ⟨l, hl, hs⟩ := hm'
    exact ⟨l, hl.of_isIsotopicUnoriented hiso.isIsotopicUnoriented, hs⟩
  obtain ⟨X, hX⟩ := K'.exists_meridianAction (isUnit_T (R := ℂ) 1).unit
  have := hK' _ _ X hX
  refine ⟨exists_isReducedKnotAPolynomial K, fun A hA => ⟨fun D hD => ?_, fun hirr hdeg => ?_⟩⟩
  · have hA' : IsReducedKnotAPolynomial K'.1.sphereImage A :=
      (isKnotAPolynomial_iff_of_isIsotopic hiso _).1 hA
    have hD' := hD.of_isIsotopic hiso
    exact ⟨Knot.exists_isRecurrencePolynomial_twoBridge hX h1 hp ht hD', fun α hα =>
      ⟨Knot.natDegree_recurrencePolynomial_le_twoBridge hX h1 hp ht hD' hα,
        Knot.exists_mEssentiallyEqualSets_reduceAtNegOne hX hD' hA' hα⟩⟩
  · obtain ⟨B, hB, D, hD, hJ⟩ := Knot.hasAJProperty_twoBridge hX h1 hp ht
      ((isKnotAPolynomial_iff_of_isIsotopic hiso _).1 hA) hirr hdeg
    exact ⟨B, (isKnotAPolynomial_iff_of_isIsotopic hiso _).2 hB, D,
      hD.of_isIsotopic hiso.symm, hJ⟩

end Canon.KnotPolynomial

end
