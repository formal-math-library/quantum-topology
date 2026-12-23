import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence

/-!
# The tuples of an operation, with their points

## Main definitions

* `SatakeTheory.classicalTuples X ρ`: the tuples of an operation, as a prestack in groupoids.
* `SatakeTheory.PointLabels.ofTuples X ρ`: their points.
* `SatakeTheory.classicalTuplesIso X ρ`: its de Rham prestack is the prestack of tuples over it.
* `SatakeTheory.fibreTuples X ρ`: the tuples under its points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp colour Label)
open DerivedGeometry.Prestack (Hom.points)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (ρ : FactorisationOperation.{u + 1})

/-- Restrictions of tuples exist. -/
theorem exists_isHomLift_tuples (a : (operationTupleFunctor X).Elements)
    {d : OperationWithAlgebra k} (f : (CategoryOfElements.π (operationTupleFunctor X)).obj a ⟶ d) :
    ∃ (b : (operationTupleFunctor X).Elements) (φ : a ⟶ b),
      (CategoryOfElements.π (operationTupleFunctor X)).IsHomLift f φ :=
  exists_isHomLift_of_leftFibrations (leftFibrations_nerveMap_π (operationTupleFunctor X)) a f

/-- Restrictions of tuples are unique. -/
theorem existsUnique_factor_tuples {a b c : (operationTupleFunctor X).Elements} (φ : a ⟶ b)
    (g : a ⟶ c) (w : (CategoryOfElements.π (operationTupleFunctor X)).obj b ⟶
      (CategoryOfElements.π (operationTupleFunctor X)).obj c)
    (hw : (CategoryOfElements.π (operationTupleFunctor X)).map φ ≫ w =
      (CategoryOfElements.π (operationTupleFunctor X)).map g) :
    ∃! χ : b ⟶ c, (CategoryOfElements.π (operationTupleFunctor X)).map χ = w ∧ φ ≫ χ = g :=
  existsUnique_factor_of_leftFibrations (leftFibrations_nerveMap_π (operationTupleFunctor X)) φ g w
    hw

/-- The tuples of an operation, as a prestack in groupoids. -/
abbrev classicalTuples : ClassicalPrestack k :=
  operationFibre (CategoryOfElements.π (operationTupleFunctor X)) (exists_isHomLift_tuples X)
    (existsUnique_factor_tuples X) ρ

/-- The points of the tuples. -/
def PointLabels.ofTuples : PointLabels X (classicalTuples X ρ) (Label ρ) where
  point i b := b.1.2.down.1 (labelMap (eqToHom b.2) i)
  map_point i a b φ := by
    refine Eq.trans ?_ (point_tupleLabelMap φ.1 _).symm
    refine congrArg (testHom φ.1.1.2 ≫ a.1.2.down.1 ·) ?_
    refine Eq.trans ?_ (labelMap_comp _ i)
    rw [show φ.1.1.1 = _ from fiber_map_fst (CategoryOfElements.π (operationTupleFunctor X)) φ]
    exact congrArg (labelMap · i) (eqToHom_trans _ _).symm

/-- The tuples over animated algebras are those over the reduced quotients. -/
theorem isPullback_tupleChains : IsPullback (tupleChains X)
    (lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X))
    (lift (smallNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
      CategoryTheory.Prod.fst _ _)) (nerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
        CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) := by
  have := mono_operationChains k
  rw [show lift ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X) =
    (operationTuples X).hom from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)]
  refine IsPullback.mk' ((cancel_mono (operationChains (k := k))).1 ?_)
    (fun T φ φ' h₁ h₂ => pullback.hom_ext h₂ h₁) fun T a b h =>
      ⟨pullback.lift b a ?_, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  · simp only [Category.assoc, operationChains_lift]
    exact pullback.condition.symm
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ operationChains (k := k)) h.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (operationChains_lift _)))

/-- The de Rham prestack of the tuples of an operation is the prestack of tuples over it. -/
abbrev classicalTuplesIso : (classicalTuples X ρ).deRham ≅
    operationPrestack ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)
      (OneLabel.leftFibrations_lift_tuples X) ρ :=
  operationFibreIso (exists_isHomLift_tuples X) (existsUnique_factor_tuples X)
    (isPullback_tupleChains X) (OneLabel.leftFibrations_lift_tuples X) ρ

/-- The tuples under its points. -/
abbrev fibreTuples : (classicalTuples X ρ).deRham.points ⟶ (operationTuples X).left :=
  Hom.points (classicalTuplesIso X ρ).hom ≫ pullback.snd _ _

/-- They keep the algebras. -/
theorem fibreTuples_toAlgebras :
    fibreTuples X ρ ≫ operationTuples.toAlgebras X = (classicalTuples X ρ).deRham.proj :=
  (Category.assoc _ _ _).trans (Prestack.Hom.points_proj (classicalTuplesIso X ρ).hom)

/-- They are the tuples of the prestack. -/
theorem fibreTuples_tupleChains : fibreTuples X ρ ≫ tupleChains X =
    fibreChains (exists_isHomLift_tuples X) (existsUnique_factor_tuples X) ρ :=
  (Category.assoc _ _ _).trans (operationFibreIso_hom_chains (exists_isHomLift_tuples X)
    (existsUnique_factor_tuples X) (isPullback_tupleChains X)
    (OneLabel.leftFibrations_lift_tuples X) ρ)

/-- The tuple under a point. -/
theorem tupleAt_fibreTuples (z : (classicalTuples X ρ).deRham.points _⦋0⦌) :
    OneLabel.tupleAt X ((fibreTuples X ρ).app _ z) =
      (nerveEquiv ((ClassicalPrestack.deRhamPoints (classicalTuples X ρ)).app _ z)).1 :=
  congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreTuples_tupleChains X ρ) (op ⦋0⦌)) z)

end SatakeTheory

end
