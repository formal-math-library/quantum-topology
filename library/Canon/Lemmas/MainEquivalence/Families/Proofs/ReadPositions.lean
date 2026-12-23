import Canon.Lemmas.MainEquivalence.Families.PartialReading
import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples
import Canon.Lemmas.MainEquivalence.Families.Proofs.SelectedPositions

/-!
# The functor of readings at some positions

A family maps to the sections of modules over some spaces over operations.  Its objects over
operators are read as tuples of values on a prestack whose points are points of these spaces over
the operations whose output is read.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readPositions`: the functor of readings.
* `SatakeTheory.MainEquivalence.moveBase_readPositions`: it is natural in the operators and in the
  prestack.
* `SatakeTheory.MainEquivalence.isUniversalArrow_readPositions`: it keeps selections of positions.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {O D D' : Type (u + 1)} [Category.{0} O] [Category.{0} D]
  [Category.{0} D'] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q)

/-- A family over operators, as a family of sections. -/
@[reducible] def overOperators (κ : D ⥤ O) : pullback (nerveMap κ) q ⟶
    pullback (nerveMap κ) (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j)
    (pullback.condition.trans ((congrArg (_ ≫ ·) hj.symm).trans (Category.assoc _ _ _).symm))

/-- Changes of the operators. -/
theorem overOperators_along (κ : D ⥤ O) (T : D' ⥤ D) :
    pullback.lift (pullback.fst (nerveMap (T ⋙ κ)) q ≫ nerveMap T) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ overOperators hj κ =
      overOperators hj (T ⋙ κ) ≫ pullback.lift (pullback.fst _ _ ≫ nerveMap T) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (pullback.lift_snd _ _ _)).trans
        (Eq.symm ?_))))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact pullback.lift_snd _ _ _

variable [CharZero k] {Y Y' : Prestack k} {κ : D ⥤ O} {Φ : D ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ (κ ⋙ π) (𝟭 FinPtd.{u + 1}))
  {a : nerve (KeptOperation ι) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  (hq : IsCoCartesianFibration q)

/-- **The functor of readings.** -/
def readPositions : BaseChange κ (indexFunctor q) ⥤
    ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory :=
  baseChangeHo κ hq ⋙ mapHo (overOperators hj κ ≫ partialReading ι (moduleFamilyProj k) a hω hβ)

/-- The positions of readings. -/
theorem readPositions_index :
    readPositions hj ι hω hβ hq ⋙ valuePositions Y = BaseChange.toBase _ _ ⋙ Φ := by
  have e : (overOperators hj κ ≫ partialReading ι (moduleFamilyProj k) a hω hβ) ≫
      constantFamily.proj _ _ = pullback.fst _ _ ≫ nerveMap Φ :=
    congrArg (· ≫ nerveMap Φ) (pullback.lift_fst _ _ _)
  have e₁ := (SegalFibration.mapHo_comp_indexFunctor (constantFamily.proj _ _)
    (overOperators hj κ ≫ partialReading ι (moduleFamilyProj k) a hω hβ)).trans
      ((congrArg indexFunctor e).trans (indexFunctor_comp_nerveMap _ _))
  exact (congrArg (baseChangeHo κ hq ⋙ ·) e₁).trans
    (congrArg (· ⋙ Φ) (baseChangeHo_comp_index κ hq))

/-- **Readings are natural** in the operators and in the prestack. -/
theorem moveBase_readPositions (T : D' ⥤ D)
    {a' : nerve (KeptOperation (ι.along T)) ⊗ (Prestack.dgPoints Y' : SSet.{u + 1}) ⟶ W}
    (hω' : a' ≫ ω = fst _ _ ≫
      nerveMap (KeptOperation.toWhole (ι.along T) ⋙ Operation.along (T ⋙ κ) π))
    (hβ' : a' ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y') {t : Y ⟶ Y'}
    (h : nerveMap (KeptOperation.along ι T) ▷ _ ≫ a = _ ◁ Prestack.dgPointsMap t ≫ a') :
    moveBase (κ := κ) (κ' := T ⋙ κ) (indexFunctor q) T rfl ⋙ readPositions hj ι hω hβ hq =
      readPositions hj (ι.along T) hω' hβ' hq ⋙ mapHo (pullValues t) := by
  refine moveBase_reading hq rfl ?_
  have key := partialReading_square (p := moduleFamilyProj k) ι hω hβ T hω' hβ'
    (Prestack.dgPointsMap t) (Prestack.dgPointsMap_algebra t) h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overOperators_along hj κ T)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

/-- **Readings keep selections** of positions. -/
theorem isUniversalArrow_readPositions {a b : D} (g : a ⟶ b)
    {c : ((SSet.truncation 2).obj 𝒳).HomotopyCategory} (h₁ : (indexFunctor q).obj c = κ.obj a)
    (h₂ : (indexFunctor q).obj c = κ.obj b) (e : (indexFunctor q).IsHomLift (κ.map g) (𝟙 c)) :
    IsUniversalArrow (valuePositions Y) ((readPositions hj ι hω hβ hq).map
      (⟨g, 𝟙 c, e⟩ : (⟨a, c, h₁⟩ : BaseChange _ _) ⟶ ⟨b, c, h₂⟩)) := by
  have := quasicategory_dgAlgebra k
  have hb := Prestack.leftFibrations_dgPointsAlgebra Y
  have hp := (isCoCartesianFamily_moduleFamilyProj k).1
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hS := (isSymmetricMonoidal_constantFamily hb hp hpart).1
  have := hS.1
  have := quasicategory_of_innerFibration
    (constantFamily.proj (Prestack.dgPoints.algebra Y) (moduleFamilyProj k))
  refine isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_baseChangeHo
    (κ' := Φ) (q := constantFamily.proj _ _) hq ?_ (fun e v he => ?_) g h₁ h₂ e)
  · exact congrArg (· ≫ nerveMap Φ) (pullback.lift_fst _ _ _)
  · have hℓ : overOperators hj κ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ j :=
      pullback.lift_snd _ _ _
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hℓ (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, he, σ_naturality_apply] at h₁
    exact isCoCartesianEdge_span_degenerate ι (leftFibrations_constantOperations hb)
      (fun _ θ _ => liftsBackwardsAlong_constantOperations (fun _ => True) θ fun _ => trivial) hp
        hpart _ (partialPoints_operation _ _ hω) (partialPoints_base _ _ hβ) h₁

end SatakeTheory.MainEquivalence

end
