import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ChainTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.PointTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.StackTuples

/-!
# The tuples of points of chains on the curve over an operation with the module as output

Over an operation with the module as output the tuples of the dg points of the automorphic spaces
are those of the chains of modifications on the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.ModuleFibre.operationMap_stackTuples`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.SpectralFibration LanglandsTheory.Hecke
open LanglandsSpectral hiding tupleChains

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (ρ : ModuleOperation.{u + 1})

/-- The labels of an operation with the module as output. -/
abbrev outputLabels : Fin (outputSlot (ModuleOperation.toOperation.obj ρ)).labels ≃
    ULift.{u} (Fin ρ.tgt.size) :=
  (finCongr (congrArg Slot.labels (outputSlot_moduleOperation ρ))).trans Equiv.ulift.symm

/-- The tuple of points of the chains with roots over an operation. -/
abbrev rootedTupleFunctor (L : StackLine (bunStack X (hopfGroup k H))) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
      (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory :=
  (forgetCurveRoots L ρ).comp (tupleFunctor X (hopfGroup k H) ρ)

/-- The tuple of a chain over an operation with the module as output. -/
theorem obj_chainTupleFunctor_of_module (z : (chainFibre hG ρ).obj) :
    (chainTupleFunctor χ hχ).obj z.1 =
      (labelledTupleFunctor X (sameCluster_of_module (outputSlot_moduleOperation ρ))
        (outputLabels ρ)).obj ((liftedElements _).obj
          (((chainProjection hG ρ).comp (rootedTupleFunctor ρ L)).obj z)) := by
  obtain ⟨A | B | s, h⟩ := z
  · obtain rfl : A.chain.operation = ρ := eq_of_toOperationObj_eq h
    exact congrArg (Sigma.mk _) (congrArg ULift.up (Subtype.ext (funext fun i => rfl)))
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h)).elim

omit [IsProper X.hom] in
/-- The tuples of dg points of a prestack with a map to the tuples of points of the curve. -/
theorem dgPointsMap_stackTuples_chains {ι : Type u} {σ : HeckeOperation.{u}}
    (hσ : ∀ i j, (outputSlot σ).SameCluster i j) (e : Fin (outputSlot σ).labels ≃ ι)
    {W : ClassicalPrestack k} (Φ : W.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory) :
    (((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ) ≫
        Prestack.dgPointsMap (stackTuples X ι)) ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫
          labelledTuples X hσ e) ≫ tupleChains X =
      ((Prestack.dgPoints W.deRham).ι ≫ fst _ _ ≫ ClassicalPrestack.deRhamPoints W) ≫
        nerveMap (Φ.toFunctor ⋙ liftedElements _ ⋙ labelledTupleFunctor X hσ e) := by
  have hι {U V : Prestack k} (h : U ⟶ V) : Prestack.dgPointsMap h ≫ (Prestack.dgPoints V).ι ≫
      fst _ _ = ((Prestack.dgPoints U).ι ≫ fst _ _) ≫ Prestack.Hom.points h := rfl
  have h₁ : (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ) ≫
      Prestack.dgPointsMap (stackTuples X ι)) ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
        (((Prestack.dgPoints W.deRham).ι ≫ fst _ _) ≫
          Prestack.Hom.points (ClassicalPrestack.deRhamMap Φ)) ≫
            Prestack.Hom.points (stackTuples X ι) := by
    rw [Category.assoc, hι, ← Category.assoc, hι]
  refine (congrArg (fun z => (z ≫ labelledTuples X hσ e) ≫ tupleChains X) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelledTuples_chains X hσ e)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap _) (stackTuples_chains X ι)))).trans ?_))))
  rfl

/-- The tuples of the dg points over an operation with the module as output. -/
theorem chainSpaceIso_hom_tupleChains :
    ((chainSpaceIso hG ρ).hom ≫ pullback.snd _ _ ≫ automorphicDgTuples χ hχ) ≫ tupleChains X =
      ((Prestack.dgPoints (chainFibre hG ρ).deRham).ι ≫ fst _ _ ≫
        ClassicalPrestack.deRhamPoints (chainFibre hG ρ)) ≫
          nerveMap (Functor.Fiber.fiberInclusion ⋙ chainTupleFunctor χ hχ) := by
  have h := congrArg (· ≫ nerveMap (chainTupleFunctor χ hχ)) (fibreSpaceIso_hom_chains
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
    (ModuleOperation.toOperation.obj ρ))
  have h' : automorphicDgTuples χ hχ ≫ tupleChains X =
      (pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ) ≫
        nerveMap (chainTupleFunctor χ hχ) :=
    (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·)
      (automorphicTuples_chains χ hχ)).trans (Category.assoc _ _ _).symm)
  simp only [Category.assoc] at h h' ⊢
  rw [h']
  exact h

/-- **The tuples of the dg points over an operation with the module as output** are those of the
chains on the curve. -/
theorem operationMap_stackTuples :
    operationMap hG (rootedTupleFunctor ρ L) ≫ Prestack.dgPointsMap (stackTuples X _) =
      tuplePoint (automorphicDgTuples_operations χ hχ) (automorphicDgTuples_toAlgebras χ hχ)
        (sameCluster_of_module (outputSlot_moduleOperation ρ)) (outputLabels ρ) := by
  refine (cancel_epi (chainSpaceIso hG ρ).hom).1 (comp_tuplePoint_eq _ _ _ _ ?_ fun v => ?_).symm
  · rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra, operationMap_algebra]
  · rw [chainSpaceIso_hom_tupleChains, chainSpaceIso_hom_operationMap_assoc,
      dgPointsMap_stackTuples_chains]
    exact ComposableArrows.ext₀ (obj_chainTupleFunctor_of_module hG ρ _)

end SatakeTheory.ModuleFibre

end
