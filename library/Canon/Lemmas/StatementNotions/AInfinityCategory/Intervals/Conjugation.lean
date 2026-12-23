/-
Families of embeddings between intervals as families of embeddings of the unit interval.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Families
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.StatementNotions.AInfinityCategory

/-!
# Families of embeddings between intervals, carried over to the unit interval

The affine homeomorphisms of the unit interval to `J` and `J'` carry the families of embeddings of
`J` in `J'` over to families of embeddings of the unit interval in itself, and composites to
composites.

## Main definitions

* `PLBlob.intervalEmbeddings.toUnit T J J'`: the map of simplicial sets.

## Main results

* `PLBlob.intervalEmbeddings.eComp_toUnit`: on chains, composites go to products.
* `PLBlob.intervalEmbeddings.mul_ofUnit`: on chains on the families of embeddings of the unit
  interval in itself, products are composites.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.SimplicialMonoid StatementNotions.ChainPairing
open scoped MonObj

universe w

noncomputable section

namespace PLBlob.intervalEmbeddings

variable (T : Set (Icc (0 : ℝ) 1))

/-- The families of embeddings of `J` in `J'`, carried over to the unit interval by the affine
homeomorphisms. -/
def toUnit (J J' : OneBall) :
    intervalEmbeddings.{w} T J J' ⟶ simplices.{0, w}.obj (embeddings T) where
  app _ := TypeCat.ofHom fun F => ULift.up
    ⟨fun p => (OneBall.param J').1.symm ∘ F.down.1 p ∘ (OneBall.param J).1,
      (OneBall.param J').1.symm.isPL.isPLFamily.comp
        (F.down.2.1.comp (OneBall.param J).1.isPL.isPLFamily),
      fun p => ((OneBall.monotone_symm _).strictMono_of_injective (EquivLike.injective _)).comp
        ((F.down.2.2.1 p).comp ((OneBall.param J).2.strictMono_of_injective
          (EquivLike.injective (OneBall.param J).1))),
      fun p t ht => (congrArg (OneBall.param J').1.symm (F.down.2.2.2 p t ht)).trans
        ((OneBall.param J').1.symm_apply_apply t)⟩

theorem param_unit_symm (t : Icc (0 : ℝ) 1) : (OneBall.param .unit).1.symm t = t :=
  (congrArg _ (OneBall.param_unit t).symm).trans ((OneBall.param .unit).1.symm_apply_apply t)

/-- Nothing changes for families of embeddings of the unit interval. -/
theorem ofUnit_toUnit : ofUnit.{w} T ≫ toUnit T .unit .unit = 𝟙 _ := by
  ext n F : 4
  exact ULift.ext _ _ (Subtype.ext (funext fun p => funext fun x =>
    (param_unit_symm _).trans (congrArg (F.down.1 p) (OneBall.param_unit x))))

theorem toUnit_ofUnit : toUnit.{w} T .unit .unit ≫ ofUnit T = 𝟙 _ := by
  ext n F : 4
  exact ULift.ext _ _ (Subtype.ext (funext fun p => funext fun x =>
    (param_unit_symm _).trans (congrArg (F.down.1 p) (OneBall.param_unit x))))

variable (K : Type w) [CommRing K]

/-- Composites of chains on families of embeddings go to products. -/
theorem eComp_toUnit (X Y Z : FamilyInterval T) :
    eComp (ChainComplex (ModuleCat.{w} K) ℕ) X Y Z ≫
        SSet.chainComplexMap (toUnit T Z.ball X.ball) (ModuleCat.of K K) =
      (SSet.chainComplexMap (toUnit T Y.ball X.ball) (ModuleCat.of K K) ⊗ₘ
        SSet.chainComplexMap (toUnit T Z.ball Y.ball) (ModuleCat.of K K)) ≫
          μ[(embeddingChains K T).X] := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (pontryaginProduct_eq K (embeddings T)).symm)
  refine ezHom_natural K _ (fun _ _ _ => rfl) _ _ _ _ _ fun n σ τ => ULift.ext _ _ <|
    Subtype.ext <| funext fun p => funext fun x => ?_
  exact congrArg (fun y => (OneBall.param X.ball).1.symm (σ.down.1 p y))
    ((OneBall.param Y.ball).1.apply_symm_apply _).symm

/-- Products of chains on families of embeddings of the unit interval in itself are composites. -/
theorem mul_ofUnit :
    μ[(embeddingChains K T).X] ≫ SSet.chainComplexMap (ofUnit T) (ModuleCat.of K K) =
      (SSet.chainComplexMap (ofUnit T) (ModuleCat.of K K) ⊗ₘ
        SSet.chainComplexMap (ofUnit T) (ModuleCat.of K K)) ≫
          eComp (ChainComplex (ModuleCat.{w} K) ℕ) (FamilyInterval.mk (T := T) .unit)
            (.mk .unit) (.mk .unit) := by
  refine (congrArg (· ≫ _) (pontryaginProduct_eq K (embeddings T))).trans ?_
  exact ezHom_natural K _ (fun θ => simplices_map_mul (embeddings T) θ.op) _ (fun _ _ _ => rfl)
    _ _ _ fun n σ τ => rfl

end PLBlob.intervalEmbeddings

end
