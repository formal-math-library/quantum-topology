/-
Functorial centres of algebras in sets, read on envelopes.
-/
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreSection
import Canon.Models.FurtherTheory.SetCentres.CentresExist
import Canon.Models.FurtherTheory.SetCentres.IntervalFamilies

/-!
# Functorial centres of algebras over the little `0`-cubes in sets

## Main result

* `FurtherNotions.SetEndomorphisms.exists_isEnvelopeHochschildCohomology`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology FurtherTheory FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable {C : SSet.{1}}

/-- Pairs of unions of intervals and points with a parameter, with the parameter moved. -/
def moveParameter : ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1})) ⊗ C ⟶
    ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ C) ⊗ nerve (RectFam.{1} 0) :=
  have := isIso_rectNerve_zero.{1}
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _ ≫ inv (rectNerve.{1} 0))

/-- A reading of a family of functors of two variables is a restriction of the family. -/
theorem moveParameter_comp_readMap
    (S : C ⟶ (ihom (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}))).obj
      (nerve TypeProd))
    (m : (cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1}) ⟶
      nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1})) :
    moveParameter ≫ readMap S m =
      MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre m).app (nerve TypeProd)) := by
  have := isIso_rectNerve_zero.{1}
  rw [SectionKan.uncurry_pre, readMap, ← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry S) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, whiskerRight_fst, ← Category.assoc]
    refine congrArg (· ≫ m) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [moveParameter]
    · simp [moveParameter]
  · simp [moveParameter]

/-- Algebras over the little `0`-cubes in sets have centres that depend functorially on equivalences
of algebras, and the algebras that act form a functor. -/
theorem exists_isEnvelopeHochschildCohomology :
    ∃ HC, IsEnvelopeHochschildCohomology TypeProd.proj 0 HC := by
  have := TypeProd.isSymmetricMonoidal_proj
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  have : KanComplex (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) :
    SSet.{1}) := kanComplex_core_of_innerHorns _
  obtain ⟨S, hS, hSB, hSc⟩ := FieldTheoryResults.DefectTriple.exists_centre_section
    (cubeFamilies.proj.{1} 0) TypeProd.proj exists_isCentre
  obtain ⟨HC, hHC⟩ := exists_algebraPart_at_point TypeProd.proj hS
  refine ⟨HC, S, hS, hSB, fun B => ⟨_, (hSc B).2, rfl⟩, ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left moveParameter
    (areNaturallyEquivalentOver_readMap hS)
  rw [moveParameter_comp_readMap, moveParameter_comp_readMap] at h
  have e : HC ≫ (core _).ι ≫ (FunTensor (cubeFamilies.proj.{1} (0 + 1)) TypeProd.proj).ι ≫
      (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 0))).app (nerve TypeProd) =
        S ≫ (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 0) ≫ intervalsAtPoint)).app
          (nerve TypeProd) := by
    have h' := congrArg (· ≫ (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 0))).app
      (nerve TypeProd)) hHC
    simp only [Category.assoc] at h'
    refine h'.trans (congrArg (S ≫ ·) ?_)
    rw [MonoidalClosed.pre_map]
    rfl
  exact e ▸ h

end FurtherNotions.SetEndomorphisms

end
