import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.DiscFrame

/-!
# Degrees of a bundle on a curve

Let `X` be a smooth projective curve over an algebraically closed field. A rational frame of a
bundle under a split reductive group is regular at each place of `X` after a translation by a point
of a Borel subgroup over the field of rational functions. The parts of these points in the torus
give a linear form on the characters, a degree of the bundle. It depends on the choices by a sum of
coroots.

## Main definition

* `SatakeTheory.MainEquivalence.IsDegree`: the degrees of a bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y}

/-- The linear form `d` is a **degree** of the bundle `T`: a rational frame of `T` is a frame on the
disc at each point, up to points of the Borel subgroup of `b` over the field of rational functions
that have the degrees `d`. -/
def IsDegree (b : D.P.Base)
    (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) (d : Λ →+ ℤ) :
    Prop :=
  ∃ (s : RationalFrame X ⟨.of k k, T⟩) (β : D.BorelForm (FunctionField X) b), β.degree = d ∧
    ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t),
      ∃ r : DiscFrame ht ⟨.of k k, T⟩,
        IsLoop s r (pointsMap k H (FunctionField.expansion ht) (β.point (FunctionField.place x)))⁻¹

end SatakeTheory.MainEquivalence

end
