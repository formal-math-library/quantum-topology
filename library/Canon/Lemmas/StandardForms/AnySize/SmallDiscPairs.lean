import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.EvalValues
import Canon.Lemmas.HigherCat.MonoidalFunEval
import Canon.Lemmas.StandardForms.AnySize.PairComponents

/-!
# Pairs of a theory and a family of fillings in the lowest universe

In the lowest universe the lifted bordisms and the lifted round discs are isomorphic to the small
ones, so the pairs with values in a target of any universe are there the lifts over the round discs
of `CobordismProgram.circleLifts`.

## Main definitions

* `StandardForms.AnySize.theoriesSmall A C`: theories on the lifted `Γ`-object `A` are the small
  ones.
* `StandardForms.AnySize.familiesSmall K G`: families over the lifted simplicial set `K` are the
  small ones.
* `StandardForms.AnySize.pairsSmall E C hC`: the pairs are the small ones.

## Main results

* `StandardForms.AnySize.evalFillings_pairsSmall`, `StandardForms.AnySize.theoriesSmall_evalPoint`:
  the values on the discs and at the point are the small ones.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
  HigherBord Bundle
open CobordismLurie (liftGamma liftSSet)
open CobordismProgram (ncPart oneDimensional circleLifts evalDiscs)

noncomputable section

namespace StandardForms.AnySize

section Lifts

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- A small `Γ`-object is isomorphic to its lift to the lowest universe. -/
def liftGammaSmall : A ≅ liftGamma.{0} A where
  hom := { app := fun _ => { app := fun _ => { app := fun _ => ↾ULift.up } } }
  inv := { app := fun _ => { app := fun _ => { app := fun _ => ↾ULift.down } } }

/-- Theories on a lifted `Γ`-object are the small ones. -/
def theoriesSmall (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (liftGamma.{0} A) C).core ≅ (symmMonoidalFun A C).core where
  hom := coherentNat.precomp (Functor.uncurry.map (liftGammaSmall A).hom ▷ _) _
  inv := coherentNat.precomp (Functor.uncurry.map (liftGammaSmall A).inv ▷ _) _
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Families over a lifted simplicial set are the small ones. -/
def familiesSmall {D : Type} [SmallCategory D] (K : SSet.{0}) (G : D ⥤ SSet.{0}) :
    coherentNat ((Functor.const D).obj (liftSSet.{0} K)) G ≅
      coherentNat ((Functor.const D).obj K) G where
  hom := coherentNat.precomp ((Functor.const D).map { app := fun _ => ↾ULift.up }) _
  inv := coherentNat.precomp ((Functor.const D).map { app := fun _ => ↾ULift.down }) _
  hom_inv_id := rfl
  inv_hom_id := rfl

end Lifts

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- The components of a pair, as components of a small pair. -/
theorem isPullback_small :
    IsPullback ((fillingPairs.family : fillingPairs E C ⟶ _) ≫ (familiesSmall _ _).hom)
      ((fillingPairs.theory : fillingPairs E C ⟶ _) ≫ (theoriesSmall _ _).hom)
      (lift (CobordismProgram.cellFace E C 0) (CobordismProgram.cellFace E C 1))
      (lift (CobordismProgram.theoryFace E C 0) (CobordismProgram.theoryFace E C 1)) :=
  (fillingPairs.isPullback (E := E) (C := C)).of_iso (Iso.refl _) (familiesSmall _ _)
    (theoriesSmall _ _)
    (familiesSmall _ _ ⊗ᵢ familiesSmall _ _) (Category.id_comp _).symm (Category.id_comp _).symm
    rfl rfl

variable (hC : IsSymmetricMonoidalComplete C)

/-- In the lowest universe the pairs of a theory and a family of fillings are the small ones. -/
def pairsSmall : fillingPairs E C ≅ circleLifts E C hC :=
  (isPullback_small E C).isoPullback

/-- The theory of a pair is that of the small pair. -/
theorem pairsSmall_theory : (pairsSmall E C hC).hom ≫ circleLifts.theory E C hC =
    (fillingPairs.theory : fillingPairs E C ⟶ _) ≫ (theoriesSmall _ _).hom :=
  (isPullback_small E C).isoPullback_hom_snd

/-- The family of a pair is that of the small pair. -/
theorem pairsSmall_family : (pairsSmall E C hC).hom ≫ circleLifts.family E C hC =
    (fillingPairs.family : fillingPairs E C ⟶ _) ≫ (familiesSmall _ _).hom :=
  (isPullback_small E C).isoPullback_hom_fst

/-- The pair of a theory is the small pair. -/
theorem evalFillings_pairsSmall : evalFillings E C ≫ (pairsSmall E C hC).hom =
    (theoriesSmall (ncPart E) C).hom ≫ evalDiscs E C hC := by
  have h₁ : evalDiscs E C hC ≫ circleLifts.family E C hC = CobordismProgram.discValues E C :=
    pullback.lift_fst _ _ _
  have h₂ : evalDiscs E C hC ≫ circleLifts.theory E C hC = CobordismProgram.theoryRestrict E C :=
    pullback.lift_snd _ _ _
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairsSmall_family E C hC)).trans ?_)
    exact (congrArg ((theoriesSmall (ncPart E) C).hom ≫ ·) h₁).symm.trans
      (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairsSmall_theory E C hC)).trans ?_)
    exact (congrArg ((theoriesSmall (ncPart E) C).hom ≫ ·) h₂).symm.trans
      (Category.assoc _ _ _).symm

/-- The value at an oriented point is the small one. -/
theorem theoriesSmall_evalPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (theoriesSmall (oneDimensional E) _).hom ≫ oneDimensional.evalPoint E C x b =
      liftedEvalOrientedPoint E C x b := by
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := liftGamma.{0} (oneDimensional E)) _ _).symm
  exact (congrArg (_ ≫ ·) (symmMonoidalFun.evalObj_eq _ _)).trans (coherentNat.precomp_evalAt _ _ _)

end StandardForms.AnySize
