import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.IdealPoint
import Canon.Other.Proofs.CharacterVariety.Representation

/-!
# Lifts of curves of characters to curves of representations

A curve in the character variety is lifted to a curve in the representation variety that maps
densely onto it, and a point of the smooth projective model of the first to one of the second
lying over it. The function field of the lifted curve carries the tautological representation.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G]

variable (G) in
/-- The trace function `I_g` as a regular function on the character variety.

-/
noncomputable def regularTraceFunction (g : G) : coordinateRing G :=
  ⟨traceFunction G g, Algebra.subset_adjoin ⟨g, rfl⟩⟩

variable (G) in
/-- The polynomials in symbols for the group elements, sent to regular functions on the character
variety by `g ↦ I_g`. -/
noncomputable def characterPolynomialMap : MvPolynomial G ℂ →ₐ[ℂ] coordinateRing G :=
  MvPolynomial.aeval (regularTraceFunction G)

variable (G) in
/-- The polynomials in symbols for the group elements, sent to functions on the representation
variety by `g ↦` the trace of the matrix of `g`. -/
noncomputable def representationPolynomialMap : MvPolynomial G ℂ →ₐ[ℂ] representationRing G :=
  MvPolynomial.aeval fun g => (traceElement G g : representationRing G)

/-- The tautological representation of a curve in the representation variety: the universal
representation with its entries restricted to the curve, in `SL₂` of the function field.


-/
noncomputable def tautologicalRepresentation (Q : Ideal (representationRing G)) [Q.IsPrime] :
    G →* SL(2, Q.ResidueField) :=
  (Matrix.SpecialLinearGroup.map (algebraMap (representationRing G) Q.ResidueField)).comp
    (universalRepresentation G)

/-- `(Q, y)` is a lift of the ideal point `x` of the curve of characters `P`: `y` is an ideal point
of a curve `Q` in the representation variety whose image under the character map is dense in the
curve of `P`, and `y` lies over `x`. Density says that a polynomial in trace functions vanishes on
the one curve exactly when it vanishes on the other; lying over says that a quotient of two of
them is regular at `x` exactly when it is regular at `y`.


-/
structure IsLift (P : Ideal (coordinateRing G)) [P.IsPrime] (x : ValuationSubring P.ResidueField)
    (Q : Ideal (representationRing G)) [Q.IsPrime] (y : ValuationSubring Q.ResidueField) :
    Prop where
  isIdealPoint : IsIdealPoint P x
  isIdealPoint_lift : IsIdealPoint Q y
  dominant : P.comap (characterPolynomialMap G) = Q.comap (representationPolynomialMap G)
  lies_over : ∀ f h : MvPolynomial G ℂ, characterPolynomialMap G h ∉ P →
    (algebraMap _ P.ResidueField (characterPolynomialMap G f) /
          algebraMap _ P.ResidueField (characterPolynomialMap G h) ∈ x ↔
      algebraMap _ Q.ResidueField (representationPolynomialMap G f) /
          algebraMap _ Q.ResidueField (representationPolynomialMap G h) ∈ y)

end Canon.CharacterVariety
