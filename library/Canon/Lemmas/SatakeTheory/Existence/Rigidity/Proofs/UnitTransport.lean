import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateProducts
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedSupport
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LocusSlices

/-!
# Transports of units on chains are units

On the chains whose bundles all agree, transport of half-twisted crystals to a part with all labels
changes nothing: the roots of the steps become one root for each step of the part.  So the transport
of a sheaf whose crystals are units is the unit, also where labels meet.

## Main results

* `SatakeTheory.isIso_map_idleFibreι`: universal arrows on the chains whose bundles agree.
* `SatakeTheory.IsChainUnit.sheafTransport`: transports of units.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap colour)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  preadditiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- **Universal arrows from a negated crystal supported on the chains whose bundles agree** are
isomorphisms there. -/
theorem isIso_map_idleFibreι (hH : HopfAlgebra.IsReductive k H)
    {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    (hF : IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o)))
    (ho : heckeInputs ρ ⊆ inputsBelow o) (hl : Function.Surjective (labelMap o))
    (hk : (colour σ).isHecke = (colour ρ).isHecke) {M : HoCrystals (localFibre hL ρ)}
    (hM : negatedAtInputs hL ρ M) (hM' : ZeroOver (Kashiwara.avoiding _ (agreeing hL Set.univ)) M)
    {N : HoCrystals (localFibre hL σ)} (hN : negatedAtInputs hL σ N)
    {η : M ⟶ (hoPullback (localTransport hL o)).obj N}
    (hη : (hoPullback (localTransport hL o)).IsUniversalArrowTo η) :
    IsIso ((hoPullback (idleFibreι hL)).map η) := by
  choose _ f _ hf hf' using fun a : heckeInputs ρ => ho a.2
  let f' (a : heckeInputs ρ) : heckeInputs σ := ⟨f a, o.pre.hecke_of_meets (hf a) a.2.1, hf' a⟩
  refine isIso_map_restrictPointsι_of_slices hF (f := f')
    (fun a y => localTransport_map_inputCentre hL a.2.1 o (f' a).2.1 (hf a) y)
    (cutOut_agreeing hL Set.univ) hM (mem_zeroCrystals_iff.2 hM') hN hη
    (fun φ => mem_agreeing_of_hom hL φ) fun w hw => ⟨chainMaps hL w, chainMaps hL _,
      chainImage hL o w, chainMapId hL w, fun y χ => mem_agreeing_of_chainMaps hL χ hw,
      fun y hy => bijective_chainImage_of_mem_agreeing hL hl hk hw hy,
      isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl, ?_⟩
  rw [chainImage_id]
  exact isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl

variable {hH : HopfAlgebra.IsReductive k H} [InnerFibration (sheafFamily.proj
  (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))]

/-- **Transports of half-twisted units are units**, also where labels meet. -/
theorem IsChainUnit.sheafTransport (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y W : FactorisationOperad.{u + 1}} (f : Y ⟶ W) (s : Fin W.index.card)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)} (hT : IsHalfTwisted A.as.as.1)
    (hA : ∀ r, IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as)) :
    IsChainUnit hL hH
      ((colourCrystal hL hH W s).app _ ((SatakeTheory.sheafTransport hq f).obj A).as.as) where
  zeroOver := zeroOver_sheafTransport hq f hA
  pullbackClass_eq := by
    let ρ : FactorisationOperation.{u + 1} := ⟨Y, W, f, s⟩
    let M := ((SatakeTheory.sheafTransport hq f).obj A).as.as
    obtain ⟨_, i, h, _, _, b, _, hi, hb, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f s
    have hE : IsChainUnit hL hH (b.app _ A.as.as) :=
      .of_prod h (fun j => hA (i j)) (sheafClass_eq_prod hb A.as.as)
    have hE' := negatedAtInputs_of_isTensorOf hL hH h hi.injective hT (isTensorOf_app hb A.as.as)
    have := isIso_map_idleFibreι hH (isUniversallyLeftAdjointable_toOutputIdentity hL hH f s)
      (inputsBelow_toOutputPart ρ).ge (fun j => ⟨j, labelMap_toOutputPart ρ j⟩) rfl hE' hE.zeroOver
      (negatedAtInputs_colourCrystal hL hH (x := M)
        ((isStrataClass_halfTwisted hH hq).transport f A hT) s)
      ((Functor.IsUniversalArrowTo.postcomp_iff (φ.app A).symm.hom _).2
        (adj.isUniversalArrowTo_unit (hoObj (b.app _ A.as.as))))
    -- the trivial chains lie among those whose bundles agree
    have key (c : SheafClasses (localFibre hL ρ).deRham) :
        pullbackClass (deRhamMap (trivialFibre hL hH ρ)) c =
          pullbackClass (deRhamMap (trivialIdle hL ρ hH))
            (pullbackClass (deRhamMap (idleFibreι hL)) c) := by
      rw [pullbackClass_pullbackClass, ← deRhamMap_comp]
      rfl
    have e : pullbackClass (deRhamMap (idleFibreι hL)) (sheafClass (b.app _ A.as.as)) =
        pullbackClass (deRhamMap (idleFibreι hL)) (pullbackClass (deRhamMap (localTransport hL
          (toOutputIdentity s f))) (sheafClass ((colourCrystal hL hH W s).app _ M))) := by
      rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass]
      exact sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _ this⟩
    have h' := pullbackClass_trivialFibre (hH := hH) (toOutputIdentity s f)
      (sheafClass ((colourCrystal hL hH W s).app _ M))
    rw [key, ← e, ← key, hE.pullbackClass_eq] at h'
    exact (pullbackClass_based_id _).symm.trans h'.symm

end SatakeTheory

end
