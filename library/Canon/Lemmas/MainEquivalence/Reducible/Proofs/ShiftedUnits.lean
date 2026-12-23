import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.VacuumValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure

/-!
# Maps from shifts of the structure sheaf

On a perfect stack the maps from a shift of the structure sheaf to products with a fixed object form
a homological functor that keeps coproducts.  Left adjoints keep shifts of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.isHomological_tensorRight_comp`
* `SatakeTheory.MainEquivalence.nonempty_leftAdjoint_unit_shift_iso`
-/

noncomputable section

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat Limits Opposite
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours
  monoidalPreadditiveColours commShiftLeftColours isTriangulatedLeftColours commShiftToColours
  Tori.preservesCoproducts_tensorLeft

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

/-- **The maps from a shift of the structure sheaf** of a perfect stack to products with `A` form a
homological functor that keeps coproducts. -/
theorem isHomological_tensorRight_comp (hY : IsPerfectArtinStack Y) (A : ColoursQCoh hm Y) (i : ℤ) :
    let F := tensorRight A ⋙ preadditiveCoyoneda.obj (op ((𝟙_ (ColoursQCoh hm Y))⟦i⟧))
    F.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F := by
  intro F
  let j : tensorLeft A ⋙ preadditiveCoyoneda.obj (op ((𝟙_ (ColoursQCoh hm Y))⟦i⟧)) ≅ F :=
    Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight A) _
  refine ⟨.of_iso j, fun J => ?_⟩
  have := preservesCoproducts_preadditiveCoyoneda ((factorsFiniteSums.{u} _).le_shift i _
    (factorsFiniteSums_of_exactPairing hY (𝟙_ (ColoursQCoh hm Y)) (𝟙_ _))) J
  exact preservesColimitsOfShape_of_natIso j

/-- **Left adjoints keep shifts** of the structure sheaf. -/
theorem nonempty_leftAdjoint_unit_shift_iso {D : SSet.{u + 1}} {hD : IsStableCategory D}
    {c : D ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hD}
    (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh Y) c) (i : ℤ) :
    Nonempty (e.obj ((ofSheafColours Y).obj ((shiftFunctor (ColoursQCoh hm Y) i).obj (𝟙_ _))) ≅
      (e.obj (hoObj (structureSheaf Y)))⟦i⟧) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh Y) hc
  let := adj.leftAdjointCommShift ℤ
  have : (toColours hm Y).IsEquivalence := inferInstance
  let j : (ofSheafColours Y).obj ((shiftFunctor (ColoursQCoh hm Y) i).obj (𝟙_ _)) ≅
      (hoObj (structureSheaf Y))⟦i⟧ :=
    (toColours hm Y).preimageIso ((toColours hm Y).asEquivalence.counitIso.app _ ≪≫
      (shiftFunctor _ i).mapIso (nonempty_toColours_unitObject_iso hm Y).some.symm ≪≫
        (((toColours hm Y).commShiftIso i).app _).symm)
  exact ⟨e.mapIso j ≪≫ (e.commShiftIso i).app _⟩

end SatakeTheory.MainEquivalence
