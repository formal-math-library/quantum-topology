import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.RepresentationSections
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.OneLabelFinal
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.OneLabelFunctions
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.PointHomotopy
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.RegularSection

/-!
# The regular representation over one label

The maps over one label to the object of the regular representation of an affine group are the maps
of the restrictions to the trivial bundles to the structure sheaf of the tuples.

## Main definitions and results

* `SatakeTheory.oneLabelObjects`: the objects over one label of representations.
* `SatakeTheory.exists_isFinalFrom_regular`: the regular representation.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (sheafPullback QCohTensor qcohProj dgPoints)

noncomputable section

namespace SatakeTheory

/-- A functor between fully faithful ones. -/
theorem bijective_comp_map {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {Ψ : A ⥤ B} (hΨ : Ψ.Full ∧ Ψ.Faithful) {v : B ⥤ C} {E : C ⥤ D}
    (hE : E.IsEquivalence) {x y : A} (h : Function.Bijective (v.map : (Ψ.obj x ⟶ Ψ.obj y) → _)) :
    Function.Bijective ((Ψ ⋙ v ⋙ E).map : (x ⟶ y) → _) := by
  obtain ⟨_, _⟩ := hΨ
  exact (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.bijective.comp
    (h.comp (Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv.bijective)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor W : SSet.{u + 1})}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj W) G)
  {π : Prestack.point k ⟶ W} (hπ : IsTrivialTorsorPoint k H η π)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
  (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
    (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card} (hi : ∀ j, j = i)

/-- The objects over one label of representations. -/
@[reducible] def oneLabelObjects : Comod.{u, u, u} k H ⥤
    (indexFunctor (representationFamily.proj X W)).Fiber (steps 1) :=
  representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙
    sheafPullback (valueAtPoint X W) ⋙ colourFiber (leftFibrations_representationPoints X W) hi

include hη hπ hGR hGe hf

/-- **The object of the regular representation** is the source of a final arrow to the structure
sheaf of the tuples over one label, and its maps from other representations are those of
representations. -/
theorem exists_isFinalFrom_regular :
    (∃ c : (mapHo (restrictToTuples (trivialBundles π f))).obj
        ((oneLabelObjects hG (X := X) hi).obj ((Comod.cofree k H).obj (ModuleCat.of k k))).1 ⟶
          (nerveHoFunctor (unitTuples X)).obj (steps 1),
      IsFinalFrom (indexFunctor (representationFamily.proj X W)) (indexFunctor (tupleFamily.proj X))
        (mapHo (restrictToTuples (trivialBundles π f))) (steps 1) c) ∧
      ∀ V, Function.Bijective ((oneLabelObjects hG (X := X) hi).map :
        (V ⟶ (Comod.cofree k H).obj (ModuleCat.of k k)) → _) := by
  obtain ⟨α, hα⟩ := exists_universal_regular hG hπ hs hGR hGe
  obtain ⟨θ⟩ := nonempty_iso_sectionAt hη.2.1.2.1 hf π (i := i)
  obtain ⟨⟨β, hβ⟩, hv⟩ := exists_universal_section hα hη hπ (isEquivalence_valueAtPoint X W) θ
  refine ⟨exists_isFinalFrom_colourFiber hi hβ, fun V => ?_⟩
  have h := hv _ (bijective_pullback_value hG hπ hs hGR hGe (bijective_toPoint_oneLabel X i) V)
  have := (isCoCartesianFibration_representationFamily X W).1
  exact bijective_comp_map (fullyFaithful_representationClass hGe)
    (isEquivalence_colourFiber (leftFibrations_representationPoints X W) hi) h

end SatakeTheory
