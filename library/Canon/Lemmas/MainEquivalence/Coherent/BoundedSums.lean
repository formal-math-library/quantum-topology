import Canon.Lemmas.MainEquivalence.CompactValues.RightAdjointCoproducts
import Canon.Lemmas.MainEquivalence.TStructure.RaisedDegrees
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Values of compact objects see finitely many summands

Let an exact functor `c` that preserves coproducts have a fully faithful right adjoint `r`, and let
it kill no object with bounded values other than zero.  If `r` sends some objects and their
coproduct to objects whose values have one bound, then it preserves this coproduct, and each map
from the value `c F` of a compact object to it factors through finitely many summands.

## Main results

* `SatakeTheory.MainEquivalence.exists_sigmaRestrict_eq_of_vanishBelow`
-/

universe w v v' u u' t

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasCoproducts.{w} C] {J ι : Type*}
  {V : J → C ⥤ C} {H : ι → C ⥤ AddCommGrpCat.{t}} {K : Type w}
  [∀ j, PreservesColimitsOfShape (Discrete K) (V j)]
  [∀ i, PreservesColimitsOfShape (Discrete K) (H i)] {a : ι → ℤ}

/-- The values at a coproduct vanish in the degrees in which those at the summands do. -/
theorem vanishBelow_sigma {F : K → C} {i : ι} (hF : ∀ x, vanishBelow V (H i) (a i) (F x)) :
    vanishBelow V (H i) (a i) (∐ F) := fun j m hm =>
  (IsZero.iff_id_eq_zero _).2
    ((isColimitOfPreserves (V j ⋙ shiftFunctor C m ⋙ H i) (coproductIsCoproduct F)).hom_ext
      fun ⟨x⟩ => (hF x j m hm).eq_of_src _ _)

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ j, (V j).CommShift ℤ] [∀ j, (V j).IsTriangulated]
  [∀ i, (H i).IsHomological] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {c : C ⥤ D} [c.CommShift ℤ] [c.IsTriangulated]

/-- **Values of compact objects see finitely many summands.** -/
theorem exists_sigmaRestrict_eq_of_vanishBelow {r : D ⥤ C} (adj : c ⊣ r) [IsIso adj.counit]
    (hc : ∀ T, boundedValues V H T → IsZero (c.obj T) → IsZero T) {E : K → D}
    (hE : ∀ i x, vanishBelow V (H i) (a i) (r.obj (E x)))
    (hE' : ∀ i, vanishBelow V (H i) (a i) (r.obj (∐ E))) {F : C}
    (hF : factorsFiniteSums.{w} C F) (f : c.obj F ⟶ ∐ E) : ∃ s, f ≫ sigmaRestrict E s = f := by
  have := adj.leftAdjoint_preservesColimits
  have := adj.right_adjoint_additive
  have : IsIso (sigmaComparison r E) :=
    isIso_sigmaComparison_of_isZero adj E fun Z g δ hT hZ => by
      obtain ⟨Z', hZ', ⟨e⟩⟩ := (boundedValues V H).ext_of_isTriangulatedClosed₃' _ hT
        (fun i => ⟨a i, vanishBelow_sigma (hE i)⟩) fun i => ⟨a i, hE' i⟩
      exact (hc Z' hZ' (hZ.of_iso (c.mapIso e.symm))).of_iso e
  exact exists_sigmaRestrict_eq_of_adjunction adj E (fun f => hF _ f) f

end SatakeTheory.MainEquivalence
