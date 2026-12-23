import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.SatakeTheory.ModuleFibre.PullbackDescent

/-!
# The dg points over an operation in a prestack that its objects map to

Let a category be cofibred in groupoids over operations and algebras and let its chains give the
points over animated algebras.  A morphism from its fibre over an operation to a prestack in
groupoids gives a map from the dg points over the operation to those of the de Rham prestack.
Sections descend along it when the morphism is an equivalence over reduced algebras.

## Main definitions and results

* `SatakeTheory.LocalHecke.fibreMap`: the map.
* `SatakeTheory.LocalHecke.descends_fibreMap`: descent along it.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {ρ : Operation π} {Z : ClassicalPrestack k}
  (Φ : (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- **The dg points over an operation** in a prestack that the objects over it map to. -/
def fibreMap : operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⟶
    (Prestack.dgPoints Z.deRham : SSet.{u + 1}) :=
  (fibreSpaceIso hlift hfac hc hW ρ).inv ≫
    Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ)

/-- On the dg points of the objects over the operation it is the morphism. -/
@[reassoc]
theorem fibreSpaceIso_hom_fibreMap :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ fibreMap hc hW Φ =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ) := by
  rw [fibreMap, Iso.hom_inv_id_assoc]

/-- It lies over the algebras. -/
theorem fibreMap_algebra :
    fibreMap hc hW Φ ≫ Prestack.dgPoints.algebra Z.deRham =
      operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        ρ := by
  rw [fibreMap, Category.assoc, Prestack.dgPointsMap_algebra, Iso.inv_comp_eq]
  exact (fibreSpaceIso_hom_base hlift hfac hc hW ρ).symm

/-- **Sections descend along it** when the morphism is an equivalence over reduced algebras. -/
theorem descends_fibreMap [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : InnerFibration (moduleFamilyProj k))
    (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence) :
    MarkedPair.Descends (moduleFamilyProj k)
      (lift (Prestack.dgPoints.algebra Z.deRham) (SSet.const (NFin.pt 1))) (fibreMap hc hW Φ) :=
  (ModuleFibre.descends_deRhamMap hp Φ hΦ).comp (MarkedPair.descends_of_isIso hp _)

end SatakeTheory.LocalHecke

end
