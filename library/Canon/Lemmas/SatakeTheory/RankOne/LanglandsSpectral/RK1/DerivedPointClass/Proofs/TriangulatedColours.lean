import Canon.Lemmas.InfinityCat.Operators.ColourExact
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection

/-!
# The triangulated monoidal homotopy categories of sheaves

For each prestack over a field of characteristic zero a triangulated structure on the monoidal
homotopy category of sheaves with exact tensor products, compatible with the one of the homotopy
category by suspensions and cofibre sequences.  Pullbacks are exact for any such structures.

See more: Lurie, *Higher algebra*, Theorem 1.1.2.14 and Remark 4.1.1.12.

## Main definitions and results

* `LanglandsSpectral.RankOne.TriangulatedColours`, with `nonempty_triangulatedColours`;
* `LanglandsSpectral.RankOne.TriangulatedColours.exists_isTriangulated_pullback`.
-/

universe u

open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k)

/-- Sheaves form a quasicategory. -/
theorem quasicategory_underlyingSSet_qcohMonoidal :
    Quasicategory (underlyingSSet (qcohMonoidal hm Y)) :=
  (isStableCategory_qcoh Y).quasicategory

/-- The underlying category of the monoidal sheaves is stable. -/
theorem isStableCategory_underlyingSSet_qcohMonoidal :
    IsStableCategory (underlyingSSet (qcohMonoidal hm Y)) :=
  isStableCategory_qcoh Y

attribute [local instance] quasicategory_underlyingSSet_qcohMonoidal

/-- The additive structure of the homotopy category of sheaves. -/
@[reducible] def preadditive_hoQCoh : Preadditive (hoFunctor.obj
    (underlyingSSet (qcohMonoidal hm Y))) :=
  hoPreadditive (isStableCategory_underlyingSSet_qcohMonoidal hm Y)

/-- The shift of the homotopy category of sheaves by suspensions. -/
@[reducible] def hasShift_hoQCoh : HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))
    ℤ :=
  suspensionHasShift (isStableCategory_underlyingSSet_qcohMonoidal hm Y)

attribute [local instance] preadditive_hoQCoh hasShift_hoQCoh

/-- The homotopy category of sheaves has a zero object. -/
theorem hasZeroObject_hoQCoh :
    HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
  hasZeroObject_hoFunctor (isStableCategory_underlyingSSet_qcohMonoidal hm Y).exists_zero

/-- The shifts of the homotopy category of sheaves are additive. -/
theorem additive_shift_hoQCoh (n : ℤ) :
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) n).Additive :=
  additive_shiftFunctor_hoFunctor (isStableCategory_underlyingSSet_qcohMonoidal hm Y) n

attribute [local instance] hasZeroObject_hoQCoh additive_shift_hoQCoh

/-- Suspension is the shift by one. -/
def suspensionHoQCoh : SuspensionIso (underlyingSSet (qcohMonoidal hm Y))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) (1 : ℤ)) :=
  suspensionShiftIso (isStableCategory_underlyingSSet_qcohMonoidal hm Y)

/-- The triangles of cofibre sequences. -/
@[reducible] def pretriangulated_hoQCoh :
    Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
  cofiberPretriangulated (isStableCategory_underlyingSSet_qcohMonoidal hm Y)
    (suspensionHoQCoh hm Y)

attribute [local instance] pretriangulated_hoQCoh

/-- The equivalence of the homotopy category with the monoidal one. -/
abbrev hoToColours : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y)) :=
  underlyingToColours (qcohMonoidal hm Y)

/-- The monoidal homotopy category of sheaves. -/
abbrev ColoursQCoh := Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))

/-- A triangulated structure on the monoidal homotopy category of sheaves with exact tensor
products, along the equivalence with the homotopy category. -/
structure TriangulatedColours where
  /-- The additive structure. -/
  preadditive : Preadditive (ColoursQCoh hm Y)
  /-- The shift. -/
  hasShift : HasShift (ColoursQCoh hm Y) ℤ
  hasZeroObject : HasZeroObject (ColoursQCoh hm Y)
  additive_shift : ∀ n : ℤ, (shiftFunctor (ColoursQCoh hm Y) n).Additive
  /-- The triangles. -/
  pretriangulated : Pretriangulated (ColoursQCoh hm Y)
  monoidalPreadditive : MonoidalPreadditive (ColoursQCoh hm Y)
  /-- Tensoring on the left commutes with the shift. -/
  commShiftLeft : ∀ X : ColoursQCoh hm Y, (tensorLeft X).CommShift ℤ
  isTriangulated_left : ∀ X : ColoursQCoh hm Y,
    letI := commShiftLeft X
    (tensorLeft X).IsTriangulated
  /-- Tensoring on the right commutes with the shift. -/
  commShiftRight : ∀ X : ColoursQCoh hm Y, (MonoidalCategory.tensorRight X).CommShift ℤ
  isTriangulated_right : ∀ X : ColoursQCoh hm Y,
    letI := commShiftRight X
    (MonoidalCategory.tensorRight X).IsTriangulated
  /-- The equivalence commutes with the shift. -/
  commShift : (hoToColours hm Y).CommShift ℤ
  isTriangulated :
    letI := commShift
    (hoToColours hm Y).IsTriangulated

/-- Every prestack has such a structure. -/
theorem nonempty_triangulatedColours : Nonempty (TriangulatedColours hm Y) := by
  obtain ⟨hp, hsh, hz, ha, ht, hmp, hr, L, hc, rfl, hL, hX, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (C := qcohMonoidal hm Y) (isCocomplete_qcoh Y)
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm Y hT)
      (isStableCategory_underlyingSSet_qcohMonoidal hm Y).exists_zero (suspensionHoQCoh hm Y)
      (fun _ => Iff.rfl)
  have key : ∀ X : ColoursQCoh hm Y, ∃ h : (tensorLeft X).CommShift ℤ,
      (tensorLeft X).IsTriangulated := fun X => by
    let e := (BraidedCategory.tensorLeftIsoTensorRight X).symm
    let : (tensorLeft X).CommShift ℤ := Functor.CommShift.ofIso e ℤ
    have := Functor.CommShift.ofIso_compatibility e ℤ
    have := hX X
    exact ⟨inferInstance, Functor.isTriangulated_of_iso e⟩
  choose hl hlt using key
  exact ⟨⟨hp, hsh, hz, ha, ht, hmp, hl, hlt, hr, hX, hc, hL⟩⟩

/-- **Pullback is exact.** -/
theorem TriangulatedColours.exists_isTriangulated_pullback {X : Prestack k} (f : X ⟶ Y)
    (SY : TriangulatedColours hm Y) (SX : TriangulatedColours hm X) :
    letI := SY.preadditive; letI := SY.hasShift; letI := SY.hasZeroObject
    letI := SY.additive_shift; letI := SY.pretriangulated
    letI := SX.preadditive; letI := SX.hasShift; letI := SX.hasZeroObject
    letI := SX.additive_shift; letI := SX.pretriangulated
    ∃ _ : (pullbackColourMap hm f).CommShift ℤ, (pullbackColourMap hm f).IsTriangulated := by
  let := SY.preadditive; let := SY.hasShift; have := SY.hasZeroObject
  have := SY.additive_shift; let := SY.pretriangulated
  let := SX.preadditive; let := SX.hasShift; have := SX.hasZeroObject
  have := SX.additive_shift; let := SX.pretriangulated
  let := SY.commShift; have := SY.isTriangulated
  let := SX.commShift; have := SX.isTriangulated
  obtain ⟨hc, ht, -⟩ := exists_isTriangulated_colourMap.{u} (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm X) (hoToColours hm Y) rfl (hoToColours hm X) rfl
    (isSymMonFunctor_pullback hm f) (suspensionHoQCoh hm Y) (fun _ => Iff.rfl)
    (suspensionHoQCoh hm X) (fun _ => Iff.rfl)
    (isStableCategory_underlyingSSet_qcohMonoidal hm Y).exists_zero
    (isStableCategory_underlyingSSet_qcohMonoidal hm X).exists_zero (isCocomplete_qcoh Y)
    (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨hc, ht⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
