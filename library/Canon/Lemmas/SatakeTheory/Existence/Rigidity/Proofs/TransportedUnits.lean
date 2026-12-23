import Canon.Lemmas.SatakeTheory.Existence.Proofs.AutomorphicTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity

/-!
# Units on chains after transport

Units on chains stay units after transport to an operation with one input, and they are seen after
transport to a part with the same labels, nodes and runs.  So the crystal of a sheaf at a colour of
a tuple is the unit when that of its restriction to this colour is.

## Main results

* `SatakeTheory.IsChainUnit.transport`, `SatakeTheory.IsChainUnit.of_transport`
* `SatakeTheory.IsChainUnit.of_positionMap`: colours of a tuple.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat InfinityCat.Operators
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap dmodPullback
  restrictPointsι classicalPointAt fiberInclusion_comp_eq)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.OneLabel (Crystals crystalPullback ZeroOver zeroColours mem_zeroCrystals_iff)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- Pullback along the identity keeps classes of crystals. -/
theorem pullbackClass_based_id {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    (c : SheafClasses P.deRham) :
    pullbackClass (deRhamMap (BasedFunctor.id P.toBasedCategory)) c = c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  refine (pullbackClass_sheafClass _ _).trans (congrArg sheafClass ?_)
  exact congrArg (fun g => g.app _ x) (dmodPullback_based_id P)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H} {ρ σ : FactorisationOperation.{u + 1}}

/-- **Units are pulled back** along transport that detects agreement. -/
theorem IsChainUnit.transport (o : ρ ⟶ σ) (ho : ∀ w, (localTransport hL o).obj w ∈
      agreeing hL Set.univ → w ∈ agreeing hL Set.univ)
    {D : (QCoh (localFibre hL σ).deRham : SSet.{u + 1}) _⦋0⦌} (hD : IsChainUnit hL hH D) :
    IsChainUnit hL hH ((dmodPullback (localTransport hL o)).app _ D) where
  zeroOver y hy := (mem_zeroCrystals_iff
    (M := hoObj ((dmodPullback (localTransport hL o)).app _ D))).1
      (mem_zeroCrystals_of_sheafClass_eq_prod (fun _ : Unit => localTransport hL o)
        (fun _ _ _ g => mem_agreeing_of_hom hL g) (fun _ => cutOut_agreeing hL Set.univ)
        (D := fun _ => D) (fun _ => hD.zeroOver) (Fintype.prod_unique fun _ =>
          sheafClass ((dmodPullback (localTransport hL o)).app _ D)).symm) y
          fun b g hb hbS => hy b g hb (ho _ (hbS ()))
  pullbackClass_eq :=
    ((congrArg _ (pullbackClass_sheafClass _ _).symm).trans
      (pullbackClass_trivialFibre _ _)).trans ((congrArg _ hD.pullbackClass_eq).trans (map_one _))

/-- Units pass to isomorphic crystals. -/
theorem IsChainUnit.of_iso {D E : (QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : IsChainUnit hL hH D) (e : hoObj D ≅ hoObj E) : IsChainUnit hL hH E where
  zeroOver := hD.zeroOver.of_iso e
  pullbackClass_eq := (congrArg _ (sheafClass_eq_iff.2 ⟨e⟩).symm).trans hD.pullbackClass_eq


include hH in
/-- Transport to a part with the same labels, nodes and runs reaches all chains. -/
theorem coversLocus_localTransport {o : ρ ⟶ σ} (ho : IsBijectivePart o) :
    CoversLocus (localTransport hL o) Set.univ :=
  coversLocus_of_iso (fun _ => trivial) fun a _ => by
    have h := Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ho
        ((localFibre hL σ).p.obj a)
    obtain ⟨b, ⟨i⟩⟩ := h.essSurj.mem_essImage (Functor.Fiber.mk (p := (localFibre hL σ).p) rfl)
    exact ⟨b.1, ⟨Functor.Fiber.fiberInclusion.mapIso i.symm⟩⟩

/-- **Units are seen after transport** that is an equivalence with the same labels. -/
theorem IsChainUnit.of_transport {o : ρ ⟶ σ} (ho : IsBijectivePart o)
    (ho' : Function.Injective (pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X o)))))
    {D : (QCoh (localFibre hL σ).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : IsChainUnit hL hH ((dmodPullback (localTransport hL o)).app _ D)) :
    IsChainUnit hL hH D where
  zeroOver := ZeroOver.of_coversLocus (coversLocus_localTransport (hH := hH) ho)
    (fun _ => transport_mem_agreeing hL o) hD.zeroOver
  pullbackClass_eq := ho' (((pullbackClass_trivialFibre _ _).symm.trans
    (congrArg _ (pullbackClass_sheafClass _ _))).trans (hD.pullbackClass_eq.trans (map_one _).symm))

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- The crystal at a colour of a tuple is the unit when that of a restriction to this colour is. -/
theorem IsChainUnit.of_sheafTransport (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card} {s : Fin W.index.card}
    (hs : ∀ s', s = s')
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    (ho : IsBijectivePart (toInputIdentity ((hf r).2 rfl)))
    (ho' : Function.Injective (pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X
      (toInputIdentity ((hf r).2 rfl)))))))
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (h : IsChainUnit hL hH ((colourCrystal hL hH W s).app _ ((sheafTransport hq f).obj A).as.as)) :
    IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as) := by
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _)
      (areNaturallyEquivalent_colourCrystal hL hH hs hf (carries_chosenTransport hq f))
  exact .of_transport ho ho' ((h.transport (toOutputIdentity s f) fun w hw =>
    mem_agreeing_of_output hL (fun a => (hf a).1) hw).of_iso (i.app A))

/-- **The crystal at a colour of a tuple is the unit** when that of the sheaf at this colour is. -/
theorem IsChainUnit.of_positionMap (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (h : IsChainUnit hL hH ((colourCrystal hL hH (FactorisationOperad.single (Y.colour r))
      (0 : Fin 1)).app _ ((sheafTransport hq (SatakeTheory.positionMap Y r)).obj A).as.as)) :
    IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as) := by
  have key (c : SheafClasses (ofFunctor (colourTuples X (Y.colour r))).deRham) :
      pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X (toInputIdentity
        ((positionMap_eq_some_iff Y r r).2 rfl))))) c = c := pullbackClass_based_id c
  exact .of_sheafTransport hq (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (positionMap_eq_some_iff Y r) (isBijectivePart_toInputIdentity Y r _)
      (fun a b e => (key a).symm.trans (e.trans (key b))) h

end SatakeTheory

end
