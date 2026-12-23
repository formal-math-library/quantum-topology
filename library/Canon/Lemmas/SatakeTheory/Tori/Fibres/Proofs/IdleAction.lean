import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.TensorCarries
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange

/-!
# Base colours acting on half-twisted crystals

An operation without Hecke colours that act takes colours and a half-twisted crystal on the bundles
with a tuple of points to the tensor product of the pullbacks of their values.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `SatakeTheory.ModuleFibre.carries_crystalsToFibre_of_tensor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}

/-- **An operation by which no Hecke colour acts** takes sections to the tensor product of the
pullbacks of their values at the positions that are sent to the module. -/
theorem carries_crystalsToFibre_of_tensor
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {Y : HeckeActionOperad.{u + 1}} {f : Y ⟶ HeckeActionOperad.moduleObject s}
    (hf : IsIdle (mapOperation f)) {K : SSet.{u + 1}}
    {a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {a' : K ⟶ (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι = a' ≫ toFamily _ _ _ _) {r : ℕ}
    {i₀ : Fin r → Fin (HeckeActionOperad.toFinPtd.obj Y).card} (hi₀ : StrictMono i₀)
    (hi : ∀ i, positionMap HeckeActionOperad.toFinPtd f i = some (tuplePosition.{u} s) ↔
      i ∈ Set.range i₀) (v : ∀ j, PositionValue a' (i₀ j))
    {g : ∀ j, (Prestack.dgPoints (rootedTuples L s).deRham : SSet.{u + 1}) ⟶ (v j).space}
    (hg : ∀ j, g j ≫ (v j).base = Prestack.dgPoints.algebra (rootedTuples L s).deRham)
    (hgv : ∀ j, IsTransportedMap (globalAlgebras χ hχ) (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩))
      (v j).base (operationMap hG (startFunctor L (mapOperation f)) ≫ g j) (v j).map)
    {N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
    {V : Fin r → (K ⟶ (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}))}
    (hV : ∀ j, V j ≫ (underlying _).ι = ((v j).sections ≫ (underlying _).ι) ≫
      sectionsPullback (moduleFamilyProj k) (g j) (hg j))
    {x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra (rootedTuples L s).deRham)}
    {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (rootedTuples L s).deRham))}
    {t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (rootedTuples L s).deRham)}
    (h : IsPointwiseTensorOf (coCartesianSectionsProj (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (rootedTuples L s).deRham ▷ NFin.{u + 1})) V x pr
        (N ≫ (halfTwistedProd L _).ι) t) :
    Carries (globalAutomorphicFamily.proj χ hχ) f a (N ≫ crystalsToFibre hG s) := by
  have hE := isEquivalence_fibre_startFunctor hf L
  have hout := isTransportedMap_toEnd hG (f := f) (cutTupleTransport L (toEnd f)
    (GlobalCut.start (identityOperation (HeckeActionOperad.moduleObject.{u + 1} s))))
  rw [cutTuple_lift L hf] at hout
  have hr : (N ≫ crystalsToFibre hG s) ≫ (fibre (globalAutomorphicFamily.proj χ hχ)
      (moduleTuple s)).ι ≫ (globalAutomorphicFamily χ hχ).ι =
        ((N ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG s) ≫
          LanglandsSpectral.toFamily _ _ _ (moduleTuple s) := by
    rw [Category.assoc, crystalsToFibre_ι]
    simp only [Category.assoc]
  exact carries_of_tensor (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (leftFibrations_globalOperations χ hχ hG) (P := automorphicObjects χ hχ) rfl hA
    (c := tuplePosition.{u} s) (fun i => (eq_tuplePosition i).symm) hi₀ hi (a' := a') ha v
    (b' := (N ≫ (halfTwistedProd L _).ι) ≫ tupleSections hG s) hr (tupleValue hG _)
    (descends_operationMap hG _ fun R _ => isEquivalence_fibre_startFunctor
      (isIdle_identityOperation (HeckeActionOperad.moduleObject.{u + 1} s)) L R)
    (J := operationMap hG (startFunctor L (mapOperation f))) (operationMap_algebra hG _)
    (descends_operationMap hG _ fun R _ => hE R) hg hgv hout hV h

end SatakeTheory.ModuleFibre

end
