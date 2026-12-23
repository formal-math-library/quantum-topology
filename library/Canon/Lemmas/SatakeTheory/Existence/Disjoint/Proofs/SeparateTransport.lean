import Canon.Lemmas.SatakeTheory.Existence.Disjoint.SeparateSteps
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns

/-!
# Half-twisted crystals and joined steps in different clusters

Let a map to a part join steps that lie in different clusters.  The chains over the operation are
then those over the part, with a root for every step in place of one for each joined step.  So the
crystals that are negated at all steps are the same above and below, and universal arrows between
them are isomorphisms.

## Main results

* `SatakeTheory.JoinsApart.bijective_chainImage`: maps of chains.
* `SatakeTheory.JoinsApart.isIso_of_isUniversalArrowTo`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke Opposite SSet
open LanglandsStatement.FactorisationOperation (heckeInputs)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafPullback qcohHo)
open SatakeTheory.LocalHecke (localFibre localTransport inputCentre)

namespace SatakeTheory.JoinsApart

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} (ho : JoinsApart o)

include ho

/-- **Maps of chains over the part** come from unique ones over the operation. -/
theorem bijective_chainImage (w y : (localFibre hL ρ).obj) :
    Function.Bijective ((chainImage hL o w).app y) := by
  have h := congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y)
  have : IsIso (ChainPoint.Hom.map ((RootedChainPoint.toChain k H X).map (toImage hL o y))) :=
    isIso_map_transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
      o y
  exact bijective_chainImage_of_existsUnique hL fun φ _ h₁ h₂ =>
    (ho.of_eq y.2 ((localTransport hL o).obj y).2.symm h).existsUnique_chainHom
      (p := (RootedChainPoint.toChain k H X).map (toImage hL o y)) _ φ h₁ h₂

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

attribute [local instance] preadditiveCrystals

include hH in
/-- **Universal arrows between crystals that are negated at every step**, before and after joining
steps in different clusters, are isomorphisms. -/
theorem isIso_of_isUniversalArrowTo
    (hF : Prestack.IsUniversallyLeftAdjointable (deRhamMap (localTransport hL o)))
    {M : qcohHo.obj (op (localFibre hL ρ).deRham)} (hM : negatedAtInputs hL ρ M)
    {N : qcohHo.obj (op (localFibre hL σ).deRham)} (hN : negatedAtInputs hL σ N)
    {η : M ⟶ (sheafPullback (deRhamMap (localTransport hL o))).obj N}
    (hη : (sheafPullback (deRhamMap (localTransport hL o))).IsUniversalArrowTo η) : IsIso η := by
  choose _ f _ hf hf' using fun a : heckeInputs ρ => ho.subset_inputsBelow a.2
  let f' (a : heckeInputs ρ) : heckeInputs σ := ⟨f a, o.pre.hecke_of_meets (hf a) a.2.1, hf' a⟩
  refine isIso_of_isUniversalArrowTo_of_slices hF (f := f') (fun a y =>
    LocalHecke.localTransport_map_inputCentre hL a.2.1 o (f' a).2.1 (hf a) y) hM hN hη fun w => ?_
  have (y : (localFibre hL ρ).obj) : IsIso ((chainImage hL o w).app y) :=
    (isIso_iff_bijective _).2 (ho.bijective_chainImage hL w y)
  have : IsIso (chainImage hL o w) := NatIso.isIso_of_isIso_app _
  refine ⟨chainMaps hL ((localTransport hL o).obj w), chainMapId hL _,
    isSignSlice_of_chainMaps hH (inv (chainImage hL o w)) (fun y => ?_) ?_,
    isSignSlice_of_chainMaps hH (𝟙 _) (fun _ => Function.injective_id) rfl⟩
  · exact ((isIso_iff_bijective _).1 inferInstance).1
  · rw [← chainImage_id]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (chainImage hL o w)) w) (chainMapId hL w)

end SatakeTheory.JoinsApart

end
