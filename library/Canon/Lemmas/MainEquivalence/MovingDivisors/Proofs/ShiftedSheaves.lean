import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartShifts
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.ShiftedFunctors
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ChartImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts

/-!
# Shifts of sheaves of crystals

The shift of crystals as a functor on the monoidal category of sheaves.  It commutes with pullback,
with left adjoints of pullback and with the complexes at smooth points, and it keeps the parts of
the points over which a sheaf is zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.colourShift`: the shift.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (locusPoints locusPoints_of_hom)
open SatakeTheory.CoarseFunctor (commShiftHoPull hoPull)
open SatakeTheory.CoarseFunctor.Joint (chartComplex nonempty_commShift_chartComplex)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The shift of sheaves. -/
def colourShift (Y : Prestack k) (n : ℤ) : sheafColours Y ⥤ sheafColours Y :=
  have : (toSheafColours Y).IsEquivalence := isEquivalence_toSheafColours Y
  (toSheafColours Y).inv ⋙ shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ⋙
    toSheafColours Y

instance (Y : Prestack k) (n : ℤ) : (colourShift Y n).IsEquivalence :=
  have h : (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n).IsEquivalence :=
    inferInstance
  @Functor.isEquivalence_conjugate _ _ _ _ (toSheafColours Y) (isEquivalence_toSheafColours Y) _ h

/-- Pullback commutes with shifts. -/
theorem nonempty_colourShift_pullback {Y Z : Prestack k} (f : Y ⟶ Z) (n : ℤ) :
    Nonempty (colourShift Z n ⋙ colourPullback f ≅ colourPullback f ⋙ colourShift Y n) := by
  have := isEquivalence_toSheafColours Z
  have := isEquivalence_toSheafColours Y
  have : (hoPull f).CommShift ℤ := commShiftHoPull f
  exact Functor.nonempty_conjugate_square (toSheafColoursIso f) ((hoPull f).commShiftIso n)

/-- Left adjoints of pullback commute with shifts. -/
theorem nonempty_colourShift_leftAdjoint {Y Z : Prestack k} {f : Y ⟶ Z}
    {R : sheafColours Y ⥤ sheafColours Z} (adj : R ⊣ colourPullback f) (n : ℤ) :
    Nonempty (colourShift Y n ⋙ R ≅ R ⋙ colourShift Z n) := by
  obtain ⟨e⟩ := nonempty_colourShift_pullback f n
  exact Functor.nonempty_leftAdjoint_square adj e

/-- The complexes of shifts. -/
theorem nonempty_colourShift_complex {X : ClassicalPrestack k}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (z : X.obj)
    [Algebra.Smooth k (X.p.obj z)] (n : ℤ) :
    Nonempty (colourShift X.deRham n ⋙ colourComplex z ≅ colourComplex z ⋙ shiftFunctor _ n) := by
  have := isEquivalence_toSheafColours X.deRham
  obtain ⟨_⟩ := nonempty_commShift_chartComplex z
  exact Functor.nonempty_conjugate_inv (L := toSheafColours X.deRham)
    ((chartComplex z).commShiftIso n)

/-- Shifts of sheaves that are zero over a part of the points. -/
theorem zeroColours_colourShift {X : ClassicalPrestack k} {O : Set X.obj}
    (hO : ∀ {a b : X.obj}, (a ⟶ b) → IsReduced (X.p.obj a) → IsReduced (X.p.obj b) → a ∈ O → b ∈ O)
    {M : sheafColours X.deRham} (hM : zeroColours O M) (n : ℤ) :
    zeroColours O ((colourShift X.deRham n).obj M) := by
  let ι := DerivedGeometry.ClassicalPrestack.restrictPointsι X (locusPoints O) locusPoints_of_hom
  obtain ⟨i⟩ := nonempty_colourShift_pullback (deRhamMap ι) n
  have h₁ : zeroColours (Set.range ι.obj) M := zeroColours_of_isReduced (by
    rintro _ ⟨y, rfl⟩ h
    exact y.2 _ (𝟙 _) h) hM
  have h₂ := InfinityCat.Operators.isZero_obj_of_isEquivalence (colourShift _ n)
    ((isZero_colourPullback_iff ι).2 h₁)
  refine zeroColours_of_isReduced (fun a ha h => ?_)
    ((isZero_colourPullback_iff ι).1 (h₂.of_iso (i.app M)))
  exact ⟨⟨a, fun c f hc => hO f h hc ha⟩, rfl⟩

end SatakeTheory.MainEquivalence

end
