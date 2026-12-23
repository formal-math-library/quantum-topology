import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiDescent.Proofs.BasicCovers
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.ConnectedDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.GluedLinearDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# The deformations of a local system glued from two charts

A local system on a scheme covered by two opens is a pair of local systems on the opens with a
path on their intersection.  When deformations over `T ⊕ N[n]` on the opens are connected for
positive `n` and those over vector spaces have tensor products as components and loops, the
deformations on the whole are linear, with the kernels and cokernels of the restrictions.

## Main results

* `LanglandsSpectral.isWeakEquivalence_overFibreMap_chartGluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry AlgebraicGeometry
open InfinityCat.mappingFibration (precomp)
open LanglandsStatement
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S U₀₁ U₀ U₁ : Over (Spec (CommRingCat.of k))} {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} {c : U₀ ⟶ S}
  {d : U₁ ⟶ S} [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
  (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)

omit [CharZero k] [IsOpenImmersion c.left] [IsOpenImmersion d.left] in
include hab in
/-- Restrictions to the intersection through either chart agree. -/
theorem precomp_chartDeRhamMap_comm :
    precomp (chartDeRhamMap c) Z.obj ≫ precomp (chartDeRhamMap a) Z.obj =
      precomp (chartDeRhamMap d) Z.obj ≫ precomp (chartDeRhamMap b) Z.obj := by
  rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp',
    ← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w]

include hcov hη in
/-- **Gluing is a weak equivalence on every fibre.** -/
theorem isWeakEquivalence_overFibreMap_chartGluing (s : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift
      (precomp (chartDeRhamMap c) Z.obj) (precomp (chartDeRhamMap d) Z.obj)
      (precomp_chartDeRhamMap_comm hab)) s) := by
  have := animatedAlgebras.quasicategory k
  have he := isEquivalenceOver_chartGluing hab hcov Z.property
    (restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hη.2.1)
  have hP := pathFibreProduct.leftFibrations_hom (precomp (chartDeRhamMap a) Z.obj)
    (precomp (chartDeRhamMap b) Z.obj) (localSystems U₀ Z).property (localSystems U₁ Z).property
    (localSystems U₀₁ Z).property
  have hS : SSet.leftFibrations (mappingFibration (schemeDeRham S).obj Z.obj).hom :=
    (localSystems S Z).property
  have := hS.innerFibration
  have := hP.innerFibration
  have := InfinityCat.kanComplex_fibre_of_leftFibration hS s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hP s
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1 (he.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

end SatakeTheory.RankOne.LanglandsSpectral
