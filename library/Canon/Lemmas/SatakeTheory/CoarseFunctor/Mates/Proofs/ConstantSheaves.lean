import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ShiftAgreement

/-!
# Constant sheaves

Sheaves pulled back from the point are tested on the shifts of the unit, which are invertible and
generate the sheaves on the point.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_of_agrees_on_unitShifts`: endomorphisms on the tuples of points
  that agree with automorphisms on the shifts of the unit.
* `SatakeTheory.CoarseFunctor.isLeftAdjoint_pullback_tensorRight`: tensor products with constant
  sheaves have a right adjoint.
-/

universe u

open CategoryTheory MonoidalCategory InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral.RankOne CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours
  isTriangulatedRightColours isTriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **An endomorphism of a constant sheaf on the tuples of points** that agrees with automorphisms
on the maps from each shift of the structure sheaf is invertible. -/
theorem isIso_of_agrees_on_unitShifts (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] (J : Type u) [Finite J] {c : ColoursQCoh hm (point k)}
    (z : (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c ⟶
      (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c)
    (h : ∀ i : ℤ, ∃ a : (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c ≅
        (pullbackColourMap hm (toPoint (tuplesDeRham X J))).obj c,
      ∀ τ : (𝟙_ (ColoursQCoh hm (point k)))⟦i⟧ ⟶ c,
        (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map τ ≫ z =
          (pullbackColourMap hm (toPoint (tuplesDeRham X J))).map τ ≫ a.hom) : IsIso z := by
  have : IsIso ((tensoringRight _).map z) := isIso_of_agrees_on_shifts X J fun i =>
    let ⟨a, ha⟩ := h i
    ⟨(tensoringRight _).mapIso a, fun τ N => (whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (N ◁ ·) (ha τ)).trans (whiskerLeft_comp _ _ _))⟩
  have : IsIso (𝟙_ _ ◁ z) := inferInstanceAs (IsIso (((tensoringRight _).map z).app (𝟙_ _)))
  exact (isIso_comp_left_iff (λ_ _).hom z).1 (leftUnitor_naturality z ▸ inferInstance)

/-- The shifts of the unit are invertible. -/
theorem nonempty_unit_shift_tensor_iso {Y : Prestack k} (i : ℤ) :
    Nonempty ((𝟙_ (ColoursQCoh hm Y))⟦i⟧ ⊗ (𝟙_ (ColoursQCoh hm Y))⟦-i⟧ ≅ 𝟙_ _) :=
  ⟨((MonoidalCategory.tensorLeft _).commShiftIso (-i)).app (𝟙_ _) ≪≫
    (shiftFunctor _ (-i)).mapIso (ρ_ _) ≪≫ shiftShiftNeg _ i⟩

/-- Tensor products with constant sheaves have a right adjoint. -/
theorem isLeftAdjoint_pullback_tensorRight {B : Prestack k} [LocallySmall.{u} (ColoursQCoh hm B)]
    (r : B ⟶ point k) (K : ColoursQCoh hm B) :
    (pullbackColourMap hm r ⋙ tensorRight K).IsLeftAdjoint := by
  have hp := isPerfectArtinStack_pointPrestack k
  obtain ⟨L, z, hz, hdet⟩ := exists_dualisable_generators hm hp
  have := quasicategory_qcoh (point k)
  have := locallySmallColours_of_isPresentable hm (isPresentable_qcoh_point this)
  refine isLeftAdjoint_of_compact_generators z (fun i => ?_) hdet
  obtain ⟨P, ⟨_⟩⟩ := hz i 0
  exact (factorsFiniteSums _).prop_of_iso ((shiftFunctorZero _ ℤ).app _)
    (factorsFiniteSums_of_exactPairing hp ((z i)⟦(0 : ℤ)⟧) P)

end SatakeTheory.CoarseFunctor

end
