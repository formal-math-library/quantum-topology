import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# Classical points and transports of the de Rham prestack of an open

The classical points are strictly natural in the scheme, and a transport on the de Rham prestack
of a scheme restricts strictly to that of an open.

## Main definitions

* `LanglandsStatement.chartPointsMap j`: classical points along a map of schemes.

## Main results

* `LanglandsStatement.classicalPointsMap_natural`
* `LanglandsStatement.exists_chartTransport`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat Simplicial
open SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [Field k] {U X : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)

/-- The classical points along a map of schemes, over animated algebras. -/
def chartPointsMap :
    Over.mk (nerveMap (ReductionPoint.forget U) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  Over.homMk (nerveMap (ReductionPoint.map j)) rfl

/-- **The classical points are natural in the scheme.** -/
theorem classicalPointsMap_natural :
    classicalPointsMap U ≫ chartDeRhamMap j = chartPointsMap j ≫ classicalPointsMap X := by
  refine Over.OverMorphism.ext (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine Subtype.ext (Prod.ext ?_ rfl)
  refine CategoryTheory.Functor.ext (fun i => Sigma.ext rfl (heq_of_eq ?_)) fun i i' f => ?_
  · rfl
  · refine CategoryOfElements.ext _ _ _ ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An open gives a monomorphism of de Rham prestacks. -/
theorem mono_chartDeRhamMap [IsOpenImmersion j.left] : Mono (chartDeRhamMap j).left :=
  have : Mono j.left := inferInstance
  have : Mono j := (Over.forget _).mono_of_mono_map this
  mono_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map j)

/-- **A transport restricts to an open**, strictly. -/
theorem exists_chartTransport [IsOpenImmersion j.left]
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ ρ' : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left,
      ρ' ≫ (schemeDeRham U).obj.hom = arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _) ∧
        constTriple (schemeDeRham U).obj.hom (𝟙 _) ≫ ρ' =
          pullback.fst (schemeDeRham U).obj.hom (𝟙 _) ∧
        ρ' ≫ (chartDeRhamMap j).left =
          arrowTriplesMap (chartDeRhamMap j).left (Over.w (chartDeRhamMap j)) (𝟙 _) ≫ ρ :=
  have := mono_chartDeRhamMap j
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  exists_transport_of_isZariskiOpen _ (chartDeRhamMap j)
    (range_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map j))
    (isZariskiOpen_chart j) (schemeDeRham U).property ρ hρ hρc

end SatakeTheory.RankOne.LanglandsStatement

end
