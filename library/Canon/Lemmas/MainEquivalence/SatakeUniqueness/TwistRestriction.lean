import Canon.Lemmas.MainEquivalence.SatakeUniqueness.ProductCentre
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Restrictions of twisted representations

A map `W ⟶ W'` that goes with a map `V ⟶ V'` of what acts on both takes the twist of `W` by a
local system with values in `V` to the twist of `W'` by its image.

## Main results

* `MainEquivalence.twist_comp_representationRestriction`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W W' V V' : Prestack k}
  {m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj}
  {m' : Over.mk (pullback.fst W'.proj V'.proj ≫ W'.proj) ⟶ W'.obj} {r : W ⟶ W'} {v : V ⟶ V'}
  (h : m.left ≫ r.hom.left = pairsMap r v ≫ m'.left) (τ : schemeDeRham X ⟶ V)

include h

/-- Twists go along maps that keep the action. -/
theorem representationTwist_comp_map : representationTwist X m τ ≫ representationMap X r =
    representationMap X r ≫ representationTwist X m' (τ ≫ v) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun x => ?_))
  refine congrArg (MappingSimplex.mk _) ?_
  refine (Category.assoc _ _ _).trans (Over.OverMorphism.ext (pullback.hom_ext ?_
    ((Over.w _).trans (Over.w _).symm)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))).trans ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (pullback.lift_fst _ _ _))).symm
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ m'.left) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r.hom.left) (pullback.lift_fst _ _ _)).trans
        (Category.assoc _ _ _)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (pullback.lift_fst _ _ _))))).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ v.hom.left) (pullback.lift_snd _ _ _)).trans
        (Category.assoc _ _ _)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (pullback.lift_snd _ _ _))))).symm
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

variable [CharZero k]

/-- **Restriction of representations and twists.** -/
theorem twist_comp_representationRestriction :
    representationFamily.twist X m' (τ ≫ v) ≫ representationRestriction X r =
      representationRestriction X r ≫ representationFamily.twist X m τ := by
  have h' := Over.w (representationMap X r ≫ representationTwist X m' (τ ≫ v))
  exact (SatakeTheory.sheafFamilyPullback_comp rfl _ _ _ _
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'))).trans
      (SatakeTheory.sheafFamilyPullback_comp
        (congrArg CommaMorphism.left (representationTwist_comp_map h τ)) _ _ _ _ _ _).symm

end MainEquivalence

end
