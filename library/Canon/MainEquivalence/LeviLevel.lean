import Canon.DerivedGeometry.FibreProductMap
import Canon.Lemmas.LanglandsTheory.LocalSystem.Exponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation

/-!
# Local systems with a reduction at a point

Let `x` be a point of `X_dR` and `i : Z' ⟶ Z` a map of prestacks.  A *local system reduced at `x`*
is a local system on `X` with values in `Z` together with a point of `Z'` and a path in `Z` from
the value at `x` to its image.  For the classifying stacks of a parabolic subgroup `P` and of a Levi
subgroup `M` of it these are the `P`-local systems with a reduction of the fibre at `x` to `M`.

## Main definitions

* `MainEquivalence.reducedSystems x i`: the prestack of local systems reduced at `x`.
* `MainEquivalence.toReducedSystems x i`: local systems with values in `Z'` are reduced at `x`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsTheory LanglandsStatement SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {Z' Z : Prestack k} (i : Z' ⟶ Z)

/-- Local systems on `X` with values in `Z`, with a reduction of the value at `x` along
`i : Z' ⟶ Z`. -/
def reducedSystems : Prestack k := fibreProduct (evaluationAt x Z) i

/-- The value at `x` of the local systems of a map. -/
theorem localSystemsMap_comp_evaluationAt :
    localSystemsMap X i ≫ evaluationAt x Z = evaluationAt x Z' ≫ i := by
  have h : mappingFibration.uncurry (localSystemsMap X i).hom =
      universalLocalSystem X Z' ≫ i.hom :=
    ((congrArg mappingFibration.uncurry (Category.id_comp (localSystemsMap X i).hom).symm).trans
      (localSystemsMap_universalLocalSystem i _)).trans
      (congrArg (· ≫ i.hom) uncurry_id_eq_universalLocalSystem)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine Eq.trans ?_ ((congrArg
    (pullback.lift (𝟙 _) ((localSystems X Z').obj.hom ≫ x.hom.left) _ ≫ ·)
    ((uncurry_eq_pullback_universalLocalSystem (localSystemsMap X i).hom).symm.trans
      (congrArg CommaMorphism.left h))).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (universalLocalSystem X Z).left)
    (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _))
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.comp_id _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Over.w_assoc (localSystemsMap X i).hom _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

/-- A local system with values in `Z'` gives one with values in `Z` that is reduced at `x`. -/
def toReducedSystems : localSystems X Z' ⟶ reducedSystems x i :=
  fibreProduct.lift (localSystemsMap X i) (evaluationAt x Z')
    (localSystemsMap_comp_evaluationAt x i)

end MainEquivalence

end
