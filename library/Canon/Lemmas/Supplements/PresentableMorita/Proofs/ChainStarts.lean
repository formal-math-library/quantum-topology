/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.StrictLifts
import Canon.Lemmas.Supplements.PresentableMorita.FibreChains

/-!
# Lifts to chains, at the start of a shape

A lift of a family of diagrams to chains in a coCartesian fibration is determined by its value at
the start of the shape, a chain in the fibre there.

* `Supplements.chainAtStart`: the chain in the fibre at the start of the shape.
* `Supplements.isWeakEquivalence_chainAtStart`: it determines the lift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  InfinityCat

noncomputable section

namespace Supplements

variable {A : Type (u + 1)} [Category.{u} A] {V W : SSet.{u + 1}}
  (F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V) (w : W ⟶ V)
  (a : (nerve A).Elements) (K : (Fin 3 → SimplexCategory)ᵒᵖ)

/-- The value of a family of diagrams at the start of a shape. -/
def startValue : V _⦋0⦌ :=
  F.app _ (((familyShapes (nerve A) 2).obj (a, (initFunctor 2).op.obj K)).unop.hom.app _
    (shapeStart (a, (initFunctor 2).op.obj K)))

/-- The start of a shape lies over its value. -/
theorem const_shapeStart_comp :
    SSet.const (shapeStart (a, (initFunctor 2).op.obj K)) ≫
      ((familyShapes (nerve A) 2).obj (a, (initFunctor 2).op.obj K)).unop.hom ≫ F =
        (SSet.const (startValue F a K) : Δ[0] ⟶ V) :=
  SSet.const_comp _ _

/-- The chain at the start of a shape. -/
def chainLiftsStart : ((chainLifts F w).obj a).obj K ⟶
    pullback ((fibreChains w (K.unop 2)).ι ≫ snd _ _) (SSet.const (startValue F a K) : Δ[0] ⟶ V) :=
  mapOver.precomp _ (const_shapeStart_comp F a K) _ ≫ (mapOver.pointIso _ _).hom

variable {w} in
/-- **A lift to chains is determined by the chain at the start of the shape.** -/
theorem isWeakEquivalence_chainLiftsStart [SSet.Quasicategory V] (hw : IsCoCartesianFibration w) :
    IsWeakEquivalence (chainLiftsStart F w a K) :=
  ((leftFibrations_fibreChains hw _).isWeakEquivalence_precomp _ (leftAnodyne_shapeStart _)
    (const_shapeStart_comp F a K)).comp (isWeakEquivalence_of_isIso (mapOver.pointIso
      ((fibreChains w (K.unop 2)).ι ≫ snd _ _) (startValue F a K)).hom)

variable {w} [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)

/-- The chain at the start of a shape, in the fibre there. -/
def chainAtStart : ((chainLifts F w).obj a).obj K ⟶
    core ((ihom (SSet.stdSimplex.{u + 1}.obj (K.unop 2))).obj
      (fibre w (startValue F a K) : SSet.{u + 1})) :=
  chainLiftsStart F w a K ≫ (isPullback_coreToChains _ hw _).isoPullback.inv

/-- **The lifts of a family to chains are the chains in the fibre** at the start of the shape. -/
theorem isWeakEquivalence_chainAtStart : IsWeakEquivalence (chainAtStart F a K hw) :=
  (isWeakEquivalence_chainLiftsStart F a K hw).comp (isWeakEquivalence_of_isIso _)

/-- The chain at the start of a shape, among all chains. -/
theorem chainAtStart_comp : chainAtStart F a K hw ≫ coreToChains _ hw _ =
    lift (SSet.const (shapeStart (a, (initFunctor 2).op.obj K))) (𝟙 _) ≫ mapOver.ev _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (chainLiftsStart F w a K ≫ ·)
    (isPullback_coreToChains _ hw _).isoPullback_inv_fst).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (mapOver.precomp _ (const_shapeStart_comp F a K) _
    ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun h => ?_
  rfl

end Supplements

end
