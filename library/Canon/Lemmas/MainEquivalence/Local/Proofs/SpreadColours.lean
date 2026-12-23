import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules

/-!
# Sheaves on the spread classifying stack as sheaves with strata

Sheaves on the spread prestack are sheaves on the spaces of bundles near the points of a tuple, and
half-twisted sheaves are sheaves on the local Hecke spaces.  A Satake map respects both.  Where two
labels coincide, the sheaves on the spread prestack are pulled back along its diagonal.

## Main definitions and results

* `SatakeTheory.MainEquivalence.hoSpread`: sheaves on the spread prestack.
* `SatakeTheory.MainEquivalence.hoHalfTwisted`: half-twisted sheaves.
* `SatakeTheory.MainEquivalence.nonempty_hoSatake_comp_iso`: the sheaves of a Satake map.
* `SatakeTheory.MainEquivalence.exists_iso_mergeLabels`: the value where two labels coincide.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory InfinityCat FactorisationOperad Simplicial
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Spectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  [InnerFibration (representationFamily.proj X BG)]
  (hr : IsCoCartesianFibration (representationFamily.proj X BG))

variable (X BG) in
/-- Sheaves on the spread prestack, as sheaves with strata. -/
@[reducible] def hoSpread (n : ℕ) :
    StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n))) ⥤
      StableHomotopy (isStableCategory_fibreQCat (representationPoints.toOperation X BG)
        (representationPoints.toAlgebras X BG) (oneColour.{u} n true)) :=
  StableHomotopy.map _ _ (fromSpreadSheaves X BG n)

/-- Where two labels coincide, sheaves on the spread prestack are pulled back along the diagonal. -/
theorem nonempty_hoSpread_mergeLabels :
    Nonempty (hoSpread X BG 1 ⋙ sheafTransport hr (mergeLabels 1) ≅
      StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback
        (spreadDiagonal X BG fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0))) ⋙ hoSpread X BG 0) := by
  have h := carries_spreadDiagonal (X := X) (W := BG) (f := mergeLabels 1) rfl
    (φ := fun _ => ⟨0⟩) (fun _ => rfl) (V := 𝟙 _) (areNaturallyEquivalent_refl _)
  rw [Category.id_comp, Category.id_comp] at h
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso
    (hC := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 1)))
    (hD := isStableCategory_fibreQCat (representationPoints.toOperation X BG)
      (representationPoints.toAlgebras X BG) (steps 1))
    (((carries_chosenTransport hr (mergeLabels 1)).precomp (fromSpreadSheaves X BG 1)).unique
      hr h)
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

/-- **The value where two labels coincide**: if the pullback of `B` along the diagonal is the second
shift of the sheaf of a representation, so is the transport of `B`. -/
theorem exists_iso_mergeLabels [IsSmoothProjectiveCurve X.hom] {A : Type u} [CommRing A]
    [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj} (hη : IsClassifyingStack k A η)
    {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
    {W : FDComod.{u, u} k A} (hR : ∃ v : (representationFamily X BG) _⦋0⦌,
      R.toFunctor.obj W = Truncated.HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule W) v)
    {B₀ : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hW : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule W)
      ((fromSpreadSheaves X BG 0).app _ B₀).1)
    {B : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 1)))}
    (b : (StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback
      (spreadDiagonal X BG fun _ => ⟨0⟩))).obj B ≅ (hoObj B₀ : StableHomotopy
        (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))))⟦(2 : ℤ)⟧) :
    ∃ (A : _) (a : R.toFunctor.obj W ≅ ((spectralRealisation hr).incl _).obj A),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (steps 1)) a.hom ∧ Nonempty
        ((sheafTransport hr (mergeLabels 1)).obj ((hoSpread X BG 1).obj B) ≅ A⟦(2 : ℤ)⟧) := by
  obtain ⟨v, hv, hv'⟩ := hR
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη hv' hW
  obtain ⟨i⟩ := nonempty_hoSpread_mergeLabels (X := X) (BG := BG) hr
  have := quasicategory_qcoh (spreadPrestack X BG (Labels.{u} 0))
  have := quasicategory_fibre (representationFamily.proj X BG) (nerveEquiv.symm (wholeObj.{u} 0))
  have hx : IsExactFunctor (hoSpread X BG 0) := StableHomotopy.isExactFunctor_map.{u, u + 1}
    (isEquivalence_fromSpreadSheaves X BG 0).preservesSmallColimits
  let M : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) := hoObj B₀
  obtain ⟨s⟩ := hx.nonempty_shiftIso (M⟦(1 : ℤ)⟧)
  obtain ⟨s'⟩ := hx.nonempty_shiftIso M
  exact ⟨(hoSpread X BG 0).obj M, eqToIso hv ≪≫ e, (IsHomLift.comp_eqToHom_lift_iff _ _ _ hv).2 he,
    ⟨i.app B ≪≫ (hoSpread X BG 0).mapIso (b ≪≫ (shiftFunctorAdd' _ 1 1 2 rfl).app M) ≪≫ s ≪≫
      (shiftFunctor _ 1).mapIso s' ≪≫ ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app _).symm⟩⟩

end Spectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hG : HopfAlgebra.IsReductive k H)

variable (X) in
/-- Half-twisted sheaves, as sheaves on the local Hecke spaces. -/
@[reducible] def hoHalfTwisted (Y : FactorisationOperad.{u + 1}) :
    StableHomotopy (isStableCategory_fibre_automorphicFamily (X := X) hG (nerveEquiv.symm Y)) ⥤
      StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) Y) :=
  fibreFunctor (fun _ => isStableCategory_fibre_automorphicFamily hG _)
    (isStableCategory_fibreQCat _ _) (S := (automorphicFamily k H X).ι) rfl Y

/-- **The half-twisted sheaves of a Satake map** are its values at sheaves on the spread
prestack. -/
theorem nonempty_hoSatake_comp_iso {BG : Prestack k}
    [InnerFibration (representationFamily.proj X BG)]
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hΦ : PreservesValuesAndColimits
        (representationFamily.proj X BG) (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι)) (n : ℕ) :
    Nonempty (hoSatake hG hS n ⋙ hoHalfTwisted X hG (oneColour.{u} n true) ≅
      hoSpread X BG n ⋙ hoColours hΦ (oneColour.{u} n true)) :=
  ⟨eqToIso ((StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map _ _)
    ((Category.assoc _ _ _).trans (congrArg (fromSpreadSheaves X BG n ≫ ·)
      (InfinityCat.fibreMap_comp _ _ _ _ _).symm))).trans (StableHomotopy.map_comp _ _)))⟩

end SatakeTheory.MainEquivalence

end
