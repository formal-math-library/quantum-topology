import Canon.Other.Proofs.KnotPolynomial.AJProperty
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.KnotConclusion

/-!
# The AJ property from a spanning family of the localised skein module

If the localised skein module of a knot is spanned by as many classes as the degree of the
A-polynomial in `L`, the A-polynomial without `L - 1` is irreducible over `ℤ` and each recurrence
polynomial has degree at least two, then the knot has the AJ property.

## Main results

* `Canon.Knot.hasAJProperty_of_span`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.CharacterVariety

namespace Canon.Knot

/-- A knot whose localised skein module is spanned by as many classes as the degree of its
A-polynomial has the AJ property, if that polynomial without `L - 1` is irreducible over `ℤ` and
the recurrence polynomial has degree at least two. -/
theorem hasAJProperty_of_span {K : Knot} {A : ℂ[X][X]}
    (hA : IsReducedKnotAPolynomial K.1.sphereImage A)
    (g : Fin ((Polynomial.X - 1) * A).natDegree → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤)
    (hirr : ∃ B : ℤ[X][X], Irreducible B ∧
      B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A)
    (hrec : ∀ D : LinkDiagram, D.Represents K.1 → ∃ α : (ℤ[T;T⁻¹])[X][X],
      IsRecurrencePolynomial laurentComplexification variableSquare
          (fun n => laurentComplexification (D.coloredJones n)) α ∧ 1 < α.natDegree) :
    K.HasAJProperty := by
  obtain ⟨D, hD⟩ := K.1.exists_represents
  obtain ⟨α, hα, hdeg⟩ := hrec D hD
  exact ⟨_, hA, D, hD, α, hα,
    mEssentiallyEqual_reduceAtNegOne_of_span hD hA g hg hirr hα fun _ => hdeg⟩

end Canon.Knot

end
