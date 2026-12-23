import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartCover
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalHomology
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Endomorphisms of constant colours on the tuples of points

Let `c` be a colour over the point.  On the tuples of points of a smooth proper scheme let an
endomorphism of the tensor product with the pullback of `c` agree, on the maps from each shift of
the unit to `c`, with an automorphism that may depend on the shift.  Then it is invertible: `c` is a
coproduct of shifts of the unit, and sheaves on the tuples of points have homology in the category
of D-modules.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_agrees_on_shifts`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral.RankOne
open AlgebraicGeometry.BeilinsonDrinfeld (power property_power_hom)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback preservesCoproducts_tensorRight
  Tori.preservesCoproducts_tensorLeft Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **An endomorphism of a constant colour on the tuples of points** that agrees with automorphisms
on the maps from each shift of the unit is invertible. -/
theorem isIso_of_agrees_on_shifts (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] (J : Type u) [Finite J] {c : ColoursQCoh hm (point k)}
    {z : tensorRight ((pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c) ⟶
      tensorRight ((pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c)}
    (h : ∀ i : ℤ, ∃ a : tensorRight ((pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c) ≅
        tensorRight ((pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c),
      ∀ (τ : (𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⟶ c) (N : ColoursQCoh hm (tuplesDeRham X J)),
        N ◁ (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map τ ≫ z.app N =
          N ◁ (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map τ ≫ a.hom.app N) :
    IsIso z := by
  have := property_power_hom (X := X) @IsProper inferInstance J
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have := property_power_hom (X := X) @Smooth inferInstance J
  obtain ⟨β, d, τ, ⟨hτ⟩⟩ := exists_isColimit_unitShifts c
  let Q := pullbackColourMap hm (toPoint (tuplesDeRham X J))
  refine isIso_of_agrees_of_smooth (power X J) (isPointwiseEquivalence_tuplesToPower X J) (d := d)
    (P := fun b N => N ⊗ Q.obj ((𝟙_ _)⟦d b⟧)) (fun b N => ⟨?_⟩) (s := fun b N => N ◁ Q.map (τ b))
    (fun N => ⟨isColimitCofanMkObjOfIsColimit (Q ⋙ tensorLeft N) _ _ hτ⟩) fun i => ?_
  · exact (tensorLeft N).mapIso ((Q.commShiftIso (d b)).app _ ≪≫
      (shiftFunctor _ (d b)).mapIso (Functor.Monoidal.εIso Q).symm) ≪≫
      ((tensorLeft N).commShiftIso (d b)).app _ ≪≫ (shiftFunctor _ (d b)).mapIso (ρ_ N)
  · obtain ⟨a, ha⟩ := h i
    exact ⟨a, fun b N hb => by subst hb; exact ha (τ b) N⟩

end SatakeTheory.CoarseFunctor
