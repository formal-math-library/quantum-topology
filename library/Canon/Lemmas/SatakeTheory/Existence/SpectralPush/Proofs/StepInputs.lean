import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelFunctor
import Canon.Lemmas.SatakeTheory.Existence.JoinedSteps
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CouniversalSquares
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FullSheaves
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.StepTransport
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MiddleSpace

/-!
# The middle spaces over maps with one Hecke input

Let a map of the factorisation operad have at most one Hecke input.  The points of the middle space
over it are those over its output, and at the Hecke input they are a base change of those over the
input.  So final arrows from sheaves pulled back from the local Hecke spaces are transported along
the map, if all labels of the output stay apart.

## Main results

* `SatakeTheory.exists_liftedMaps_middleSpace`: compatible maps to the inputs and the output.
* `SatakeTheory.transportsFinal_fromChains`: transport of final arrows.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (labelMap colour Label)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.LocalHecke (colourIdentity toInputIdentity toOutputIdentity)

namespace SatakeTheory

namespace HasOneStep

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} (hf : HasOneStep f)
include hf

/-- The map to the identity of the output reaches the steps. -/
theorem reachesSteps_toOutputIdentity (c : Fin Z.index.card) :
    ReachesSteps (toOutputIdentity c f) where
  surjective i := ⟨i, rfl⟩
  subset_inputsBelow := fun _ ha => ⟨ha.1, c, trivial, ha.2, rfl⟩
  eq_of_index := fun ha hb _ _ => hf _ _ _ _ ha.1 hb.1 ha.2 hb.2

/-- The map to the identity of the Hecke input covers the output. -/
theorem coversOutput_toInputIdentity {i : Fin Y.index.card} {c : Fin Z.index.card}
    (h : f.index i = some c) (hi : (Y.colour i).isHecke = true) :
    CoversOutput (toInputIdentity (f := f) h) := by
  refine ⟨fun j => ?_, fun _ => hi⟩
  have hc : (Z.colour c).isHecke = true := by
    by_contra hc
    exact absurd (hi.symm.trans (f.isHecke_eq_false i c h (by simpa using hc))) (by decide)
  obtain ⟨a, ha, i', hk, rfl⟩ := f.exists_eq_label c hc j
  obtain rfl := hf a i c c hk hi ha h
  exact ⟨i', rfl⟩

end HasOneStep

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (hP : PreservesFiniteProductsOfPoints W.obj)
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}

include hH hP in
/-- **Compatible maps from the points over an output**, for the local Hecke spaces and the middle
spaces over them. -/
theorem exists_liftedMaps_middleSpace (hf : HasOneStep f) (c : Fin Z.index.card) :
    ∃ (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) (leftFibrations_localPoints hL) f
        c) (N : LiftedMaps (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL)
          (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl M),
      Prestack.IsPointwiseEquivalence M.toOutput ∧ Prestack.IsPointwiseEquivalence N.toOutput ∧
        ∀ i, (Y.colour (M.input i)).isHecke = true →
          ∃ (D : Prestack k) (d : D ⟶ _) (m : D ⟶ _) (e : _ ⟶ D),
            IsPullback (Prestack.Hom.points d) (Prestack.Hom.points m)
              (Prestack.Hom.points (M.toInput i))
              (Prestack.Hom.points (middlePrestackMap hL W (colourIdentity Y (M.input i)))) ∧
                Prestack.IsPointwiseEquivalence e ∧ e ≫ d = middlePrestackMap hL W ⟨Y, Z, f, c⟩ ∧
                  e ≫ m = N.toInput i := by
  obtain ⟨h, w, hh, hw, rfl⟩ :=
    (localLabelledSpace hL hH).exists_transport (hf.reachesSteps_toOutputIdentity c)
  have hE := hw.comp (isPointwiseEquivalence_subprestackMap _ fun x => by
    have := (localLabelledSpace hL hH).mem_locus (colourIdentity Z c)
    exact ⟨fun i j h => (this _).1 i j h, (this _).2⟩)
  obtain ⟨M, hM⟩ := exists_outputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) _ _ hh
  choose t ht ht' hD using fun i => exists_transport_over
    (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl _ (leftFibrations_middleSpace W hL)
    (leftFibrations_toChains k H X W) (M.isOperationMap_toInput i)
  obtain ⟨o, ho, ho', hD'⟩ := exists_transport_over
    (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl _ (leftFibrations_middleSpace W hL)
    (leftFibrations_toChains k H X W) M.isOperationMap_toOutput
  refine ⟨M, ⟨t, ht, ht', o, ho, ho'⟩, hM ▸ hE, ?_, fun i hi => ?_⟩
  · obtain ⟨D, d, m, e, sq, he, -, rfl⟩ := hD' fun _ =>
      transportsFibres_toChains W hP (hf.reachesSteps_toOutputIdentity c).coversOutput
    exact he.comp (isPointwiseEquivalence_baseChange (hM ▸ hE)
      (leftFibrations_operationPrestackMap rfl rfl _ _ (leftFibrations_toChains k H X W) _) sq)
  · exact hD i fun _ => transportsFibres_toChains W hP (hf.coversOutput_toInputIdentity _ hi)

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  (hW : W.IsPerfectArtinStack)
  (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (Prestack.prod.snd W D))

include hL hH hP hW h in
/-- **Final arrows from the local Hecke spaces are transported** along maps with one Hecke input to
a colour in which all labels stay apart. -/
theorem transportsFinal_fromChains (hf : HasOneStep f) {c : Fin Z.index.card}
    (hZ : IsSeparateAt Z c) :
    TransportsFinal (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)))
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (mapHomotopyCategory ((truncation 2).map (middleSheaves.fromChains k H (spectralSpace X W))))
      f := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := innerFibration_sheafFamily_proj (leftFibrations_localPoints hL)
  have := innerFibration_sheafFamily_proj (leftFibrations_middleSpace W hL)
  obtain ⟨M, N, hM, hN, hD⟩ := exists_liftedMaps_middleSpace hL hH W hP hf c
  have hp := leftFibrations_operationPrestackMap rfl rfl (leftFibrations_localPoints hL)
    (leftFibrations_middleSpace W hL) (leftFibrations_toChains k H X W)
  have hu := hasCompactUnits_middleSpace (X := X) hL (hasCompactUnits_of_isPerfectArtinStack hW)
  have hfull := fun {ρ} hρ => fullyFaithful_underlyingPullback hq (isFullyFaithfulPullback_middle
    (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL) h (ρ := ρ) hρ)
  obtain ⟨G, adj, hadj⟩ := exists_projection_of_hasCompactUnits
    (Prestack.leftFibrations_dgPointsMap _ (hp ⟨Y, Z, f, c⟩)) (hu _)
  have hZ' := hfull (ρ := colourIdentity Z c) fun _ => hZ.2
  have hB : ∀ i, ¬ (colourPullbackHo (leftFibrations_localPoints hL)
      (leftFibrations_middleSpace W hL) (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl Y
        (M.input i)).IsEquivalence →
        (Y.colour (M.input i)).isHecke = true := fun i hi => by
    by_contra hi'
    have := isIso_middlePoints (X := X) (leftFibrations_localPoints hL)
      (leftFibrations_middleSpace W hL) (ρ := colourIdentity Y (M.input i)) (by simpa using hi')
    exact hi (StableHomotopy.isEquivalence_map
      (Prestack.isEquivalence_underlying_pullback_of_fibrewise _
        (Prestack.isPointwiseEquivalence_of_rlp
          (@MorphismProperty.rlp_of_isIso _ _ _ _ _ _ this))))
  refine transportsFinal_of_liftedMaps (isCoCartesianFibration_middleSheaves hH W) N
    (fun {x y} γ hγ => keepsAt_fromChainsHo hH W f x γ hγ) hZ.1 hM hN hZ'.1 hZ'.2 adj hadj
    (fun i hi x y θ hθ => ?_) fun i j hi hj => ?_
  · obtain ⟨D, d, m, e, sq, he, hed, hem⟩ := hD i (hB i hi)
    have h₀ := hfull (ρ := ⟨Y, Z, f, c⟩) fun _ => hZ.2
    exact isColocal_map_of_couniversal (hp _) (exists_pushforward_of_hasCompactUnits _
      (Prestack.leftFibrations_dgPointsMap _ (hp _)) (hu _)).1 sq he hed hem h₀.1 h₀.2 θ hθ
  · have key := fun i => ((M.mem_range (M.input i)).2 ⟨i, rfl⟩ : f.index (M.input i) = some c)
    exact M.strictMono.injective (hf _ _ c c (hB i hi) (hB j hj) (key i) (key j))

end SatakeTheory

end
