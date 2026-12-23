import Canon.Lemmas.MainEquivalence.Families.ColourPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadFamilies

/-!
# Readings of colours at the local points of chains

Points of the spaces of chains on the curve over the operations between some operators of Hecke
actions give points of the local spaces over the operations of their colours.  The colours are read
there as tuples of sheaves, naturally in the operators and in the prestack of the points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.readLocal`: the functor of readings.
* `SatakeTheory.MainEquivalence.moveBase_readLocal`,
  `SatakeTheory.MainEquivalence.moveBase_readLocal_of_eq`: it is natural.
* `SatakeTheory.MainEquivalence.moveBase_readLocal_square`: readings agree where points do.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet
  ClassicalLanglands DerivedGeometry InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {D D' : Type (u + 1)} [Category.{0} D] [Category.{0} D'] {Ψ : D ⥤ HeckeActionOperad.{u + 1}}
  {Y Y' : Prestack k}
  {a : nerve (Operation (Ψ ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω : a ≫ globalOperations χ hχ = fst _ _ ≫ nerveMap (Operation.along Ψ toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  {a' : nerve (Operation ((Ψ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along (Ψ ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (h : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) hω')
  (hα : IsCoCartesianFibration (automorphicFamily.proj k H X))

/-- **The functor of readings** of colours. -/
@[reducible]
def readLocal : BaseChange (Ψ ⋙ algebraPart) (indexFunctor (automorphicFamily.proj k H X)) ⥤
    ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory :=
  readFamily (j := (automorphicFamily k H X).ι) rfl hω' (h.base (pullback.lift_snd _ _ _) hβ) hα

variable (T : D' ⥤ D)
  {a₁ : nerve (Operation ((T ⋙ Ψ) ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y' : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hβ₁ : a₁ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y')
  {a₁' : nerve (Operation (((T ⋙ Ψ) ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y' : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω₁' : a₁' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along ((T ⋙ Ψ) ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (h₁ : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a₁) hω₁')
  {t : Y ⟶ Y'}

include hω in
/-- **Readings are natural** in the operators and in the prestack. -/
theorem moveBase_readLocal
    (ht : nerveMap (Operation.along T (Ψ ⋙ toFinPtd)) ▷ _ ≫ a = _ ◁ Prestack.dgPointsMap t ≫ a₁) :
    moveBase (κ := Ψ ⋙ algebraPart) (κ' := (T ⋙ Ψ) ⋙ algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) T rfl ⋙ readLocal hβ h hα =
      readLocal hβ₁ h₁ hα ⋙ mapHo (pullValues t) :=
  moveBase_readFamily (κ := Ψ ⋙ algebraPart) rfl hω' _ hα T hω₁' _
    (h.square (keptColourDgPoints_operations χ hχ) hω h₁ ht)

include hω in
/-- Readings at the same points over other operators. -/
theorem moveBase_readLocal_of_eq {a₁ : nerve (Operation ((T ⋙ Ψ) ⋙ toFinPtd)) ⊗
      (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hβ₁ : a₁ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
    {a₁' : nerve (Operation (((T ⋙ Ψ) ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
      (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
    {hω₁' : a₁' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
      fst _ _ ≫ nerveMap (Operation.along ((T ⋙ Ψ) ⋙ algebraPart) FactorisationOperad.toFinPtd)}
    (h₁ : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a₁)
      hω₁') (ht : nerveMap (Operation.along T (Ψ ⋙ toFinPtd)) ▷ _ ≫ a = a₁) :
    moveBase (κ := Ψ ⋙ algebraPart) (κ' := (T ⋙ Ψ) ⋙ algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) T rfl ⋙ readLocal hβ h hα =
      readLocal hβ₁ h₁ hα := by
  refine (moveBase_readLocal hω hβ h hα T hβ₁ h₁ (t := 𝟙 Y) (ht.trans ?_)).trans
    (congrArg (_ ⋙ ·) (mapHo_pullValues_of_eq rfl))
  exact ((congrArg (· ≫ a₁) ((congrArg (_ ◁ ·) (Prestack.dgPointsMap_id Y)).trans
    (MonoidalCategory.whiskerLeft_id _ _))).trans (Category.id_comp _)).symm

section Square

variable {D₀ : Type (u + 1)} [Category.{0} D₀] {Ψ₀ : D₀ ⥤ HeckeActionOperad.{u + 1}}
  {Y₀ : Prestack k}
  {a₀ : nerve (Operation (Ψ₀ ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y₀ : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω₀ : a₀ ≫ globalOperations χ hχ = fst _ _ ≫ nerveMap (Operation.along Ψ₀ toFinPtd))
  (hβ₀ : a₀ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y₀)
  {a₀' : nerve (Operation ((Ψ₀ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y₀ : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω₀' : a₀' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along (Ψ₀ ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (h₀ : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a₀) hω₀')
  {T : D' ⥤ D} {T₀ : D' ⥤ D₀} {Ψ₁ : D' ⥤ HeckeActionOperad.{u + 1}} (hT : T ⋙ Ψ = Ψ₁)
  (hT₀ : T₀ ⋙ Ψ₀ = Ψ₁) {U : Operation (Ψ₁ ⋙ toFinPtd) ⥤ Operation (Ψ ⋙ toFinPtd)}
  (hU : HEq U (Operation.along T (Ψ ⋙ toFinPtd)))
  {U₀ : Operation (Ψ₁ ⋙ toFinPtd) ⥤ Operation (Ψ₀ ⋙ toFinPtd)}
  (hU₀ : HEq U₀ (Operation.along T₀ (Ψ₀ ⋙ toFinPtd))) {t : Y ⟶ Y₀}

include hω hω₀ hU hU₀ in
/-- **Readings agree where points do.** -/
theorem moveBase_readLocal_square
    (ht : nerveMap U ▷ _ ≫ a = _ ◁ Prestack.dgPointsMap t ≫ nerveMap U₀ ▷ _ ≫ a₀) :
    moveBase (κ := Ψ ⋙ algebraPart) (κ' := Ψ₁ ⋙ algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) T (congrArg (· ⋙ algebraPart) hT) ⋙
          readLocal hβ h hα =
      moveBase (κ := Ψ₀ ⋙ algebraPart) (κ' := Ψ₁ ⋙ algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) T₀ (congrArg (· ⋙ algebraPart) hT₀) ⋙
          readLocal hβ₀ h₀ hα ⋙ mapHo (pullValues t) := by
  subst hT₀
  obtain rfl := eq_of_heq hU₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : nerve (Operation ((T₀ ⋙ Ψ₀) ⋙ toFinPtd)) ⊗ _ ⟶ _,
      nerveMap (Operation.along T₀ (Ψ₀ ⋙ toFinPtd)) ▷ _ ≫ a₀ = a₁ := ⟨_, rfl⟩
  have hω₁ : a₁ ≫ globalOperations χ hχ =
      fst _ _ ≫ nerveMap (Operation.along (T₀ ⋙ Ψ₀) toFinPtd) := by
    rw [← ha₁, Category.assoc, hω₀, whiskerRight_fst_assoc]
    rfl
  have hβ₁ : a₁ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y₀ := by
    rw [← ha₁, Category.assoc, hβ₀, whiskerRight_snd_assoc]
    rfl
  obtain ⟨a₁', ⟨hω₁', h₁⟩, -⟩ := existsUnique_colourPoints χ hχ hω₁
  have key {Ψ₁ : D' ⥤ HeckeActionOperad.{u + 1}} (hT : T ⋙ Ψ = Ψ₁)
      {U : Operation (Ψ₁ ⋙ toFinPtd) ⥤ Operation (Ψ ⋙ toFinPtd)}
      (hU : HEq U (Operation.along T (Ψ ⋙ toFinPtd)))
      {a₁ : nerve (Operation (Ψ₁ ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y₀ : SSet.{u + 1}) ⟶
        dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
      (hβ₁ : a₁ ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y₀)
      {a₁' : nerve (Operation ((Ψ₁ ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
        (Prestack.dgPoints Y₀ : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
      {hω₁'} (h₁ : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ)
        (a := a₁) (a' := a₁') hω₁')
      (ht : nerveMap U ▷ _ ≫ a = _ ◁ Prestack.dgPointsMap t ≫ a₁) :
      moveBase (κ := Ψ ⋙ algebraPart) (κ' := Ψ₁ ⋙ algebraPart)
        (indexFunctor (automorphicFamily.proj k H X)) T (congrArg (· ⋙ algebraPart) hT) ⋙
          readLocal hβ h hα = readLocal hβ₁ h₁ hα ⋙ mapHo (pullValues t) := by
    subst hT
    obtain rfl := eq_of_heq hU
    exact moveBase_readLocal hω hβ h hα T hβ₁ h₁ ht
  exact (key hT hU hβ₁ h₁ (ht.trans (congrArg (_ ◁ Prestack.dgPointsMap t ≫ ·) ha₁))).trans
    (congrArg (· ⋙ mapHo (pullValues t))
      (moveBase_readLocal_of_eq hω₀ hβ₀ h₀ hα T₀ hβ₁ h₁ ha₁).symm)

end Square

end SatakeTheory.MainEquivalence

end
