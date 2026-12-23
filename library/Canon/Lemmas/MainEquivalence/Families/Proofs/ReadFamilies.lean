import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple

/-!
# The functor of readings at all positions

A family maps to the sections of modules over some spaces over operations.  Its objects over
operators are read as tuples of values on a prestack whose points are points of these spaces.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readFamily`: the functor of readings, with its positions
  `readFamily_index`.
* `SatakeTheory.MainEquivalence.moveBase_readFamily`: it is natural in the operators and in the
  prestack.
* `SatakeTheory.MainEquivalence.mapHo_pullValues_of_eq`: inverse images along the identity.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images of values along the identity. -/
theorem mapHo_pullValues_of_eq {Y : Prestack k} {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    mapHo (pullValues f) = 𝟭 _ := by
  subst hf
  have key {g : nerve (Operation (𝟭 FinPtd.{u + 1})) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ _}
      (hg : g = 𝟙 _) (h₁) (h₂) : correspondenceFamily.pullback (moduleFamilyProj k)
        (ω := constantOperations (Prestack.dgPoints Y : SSet.{u + 1}))
          (β := snd _ _ ≫ Prestack.dgPoints.algebra Y) g h₁ h₂ = 𝟙 _ := by
    subst hg
    exact correspondencePullback_id (moduleFamilyProj k)
  exact (congrArg mapHo (key ((congrArg (_ ◁ ·) (Prestack.dgPointsMap_id Y)).trans
    (MonoidalCategory.whiskerLeft_id _ _)) _ _)).trans (FreeSections.mapHo_id _)

variable {O D D' : Type (u + 1)} [Category.{0} O] [Category.{0} D] [Category.{0} D']
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q) {Y Y' : Prestack k} {κ : D ⥤ O}
  {a : nerve (Operation (κ ⋙ π)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y) (hq : IsCoCartesianFibration q)

/-- **The functor of readings** at all positions. -/
def readFamily : BaseChange κ (indexFunctor q) ⥤
    ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory :=
  baseChangeHo κ hq ⋙ mapHo (overOperators hj κ ≫ familyReading (moduleFamilyProj k) a hω hβ)

/-- The positions of readings. -/
theorem readFamily_index :
    readFamily hj hω hβ hq ⋙ valuePositions Y = BaseChange.toBase _ _ ⋙ κ ⋙ π := by
  have e : (overOperators hj κ ≫ familyReading (moduleFamilyProj k) a hω hβ) ≫
      constantFamily.proj _ _ = pullback.fst _ _ ≫ nerveMap (κ ⋙ π) :=
    congrArg (· ≫ nerveMap (κ ⋙ π)) (pullback.lift_fst _ _ _)
  have e₁ := (SegalFibration.mapHo_comp_indexFunctor (constantFamily.proj _ _)
    (overOperators hj κ ≫ familyReading (moduleFamilyProj k) a hω hβ)).trans
      ((congrArg indexFunctor e).trans (indexFunctor_comp_nerveMap _ _))
  exact (congrArg (baseChangeHo κ hq ⋙ ·) e₁).trans
    (congrArg (· ⋙ κ ⋙ π) (baseChangeHo_comp_index κ hq))

/-- **Readings are natural** in the operators and in the prestack. -/
theorem moveBase_readFamily (T : D' ⥤ D)
    {a' : nerve (Operation ((T ⋙ κ) ⋙ π)) ⊗ (Prestack.dgPoints Y' : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y') {t : Y ⟶ Y'}
    (h : nerveMap (Operation.along T (κ ⋙ π)) ▷ _ ≫ a = _ ◁ Prestack.dgPointsMap t ≫ a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ readFamily hj hω hβ hq =
      readFamily hj hω' hβ' hq ⋙ mapHo (pullValues t) := by
  refine moveBase_reading hq rfl ?_
  have key := familyReading_square (p := moduleFamilyProj k) hω hβ T hω' hβ'
    (Prestack.dgPointsMap t) (Prestack.dgPointsMap_algebra t) h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overOperators_along hj κ T)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

end SatakeTheory.MainEquivalence

end
