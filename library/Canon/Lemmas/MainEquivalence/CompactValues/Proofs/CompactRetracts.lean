import Canon.Lemmas.MainEquivalence.CompactValues.NilpotentValues
import Canon.Lemmas.MainEquivalence.CompactValues.OpenPart
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.BundleFrames
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.TruncatedRetracts
import Canon.Lemmas.MainEquivalence.Contraction.GerbeTower
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.HalfTwistedSupport
import Canon.Lemmas.MainEquivalence.DeepBundles.SplitTower
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.NilpotentEndomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Generators

/-!
# Coherent sheaves with nilpotent singular support are retracts of values of compact crystals

Let `c` be an exact functor from half-twisted crystals on the stack of bundles to sheaves on the
stack of local systems, with adjoints `e ⊣ c ⊣ r` and `e` fully faithful, which is exact up to a
shift and bijective on the maps to compact crystals.  A coherent sheaf `M` is a retract of the value
of a truncation of `r M`.  The truncation is compact up to endomorphisms of positive degree of `M`.
These are nilpotent if the singular support of `M` is.

## Main results

* `SatakeTheory.MainEquivalence.exists_retract_of_nilpotentSupport`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry Simplicial Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (connectiveSheaves isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **A coherent sheaf with nilpotent singular support is a retract of the value of a compact
crystal.** -/
theorem exists_retract_of_nilpotentSupport (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η)
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (hL : IsDetLine L)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {c : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    [c.CommShift ℤ] [c.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) c]
    {e r : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ c) (adj' : c ⊣ r) [IsIso adj.unit]
    (hff : ∀ F, factorsFiniteSums.{u} _ F → ∀ G, Function.Bijective (c.map : (G ⟶ F) → _))
    {n : ℤ} (hle : ∀ m F, (halfTwistedTStructure hG L).le m F → T.le (m + n) (c.obj F))
    (hge : ∀ m F, (halfTwistedTStructure hG L).ge m F → T.ge (m - n) (c.obj F))
    (hc : ∀ F, factorsFiniteSums.{u} _ F → coherentSheaves (nilpotentSupport X Hd η) (c.obj F))
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : coherentSheaves (nilpotentSupport X Hd η) M) :
    ∃ F, factorsFiniteSums.{u} _ F ∧ Nonempty (Retract M (c.obj F)) := by
  have := quasicategory_dgAlgebra k
  have : IsIso adj'.counit := (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨adj, adj'⟩).1 ‹_›
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    locallySmall_hoFunctor hp.2.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨hY, u, hu⟩ := LanglandsSpectral.isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη
  have := isTriangulated_coherentSheaves hY (nilpotentSupport X Hd η)
  have huniv (M) (hM : coherentSheaves (nilpotentSupport X Hd η) M) :
      coherentSheaves ⊤ M := coherentSheaves_le (fun _ => Set.subset_univ _) _ hM
  wlog h₀ : T.ge 0 M generalizing M with key
  · obtain ⟨a, ha⟩ := exists_ge_of_coherentSheaves
      (LanglandsSpectral.isArtinStack_localSystems X hGd BG η hη) hu hT (huniv _ hM)
    have : T.IsGE M a := ⟨ha⟩
    obtain ⟨F, hF, ⟨ρ⟩⟩ := key ((coherentSheaves _).le_shift a _ hM) (T.isGE_shift M a a 0).ge
    exact ⟨F⟦-a⟧, (factorsFiniteSums.{u} _).le_shift (-a) _ hF,
      ⟨(Retract.ofIso ((shiftEquiv (StableHomotopy _) a).unitIso.app M)).trans
        ((ρ.map (shiftFunctor _ (-a))).trans (Retract.ofIso ((c.commShiftIso (-a)).symm.app F)))⟩⟩
  obtain ⟨ι, -, -, A, -, -, -, -, hA, hgen⟩ := CoarseFunctor.exists_halfTwisted_generators hG L hL
  obtain ⟨N, d, U, hU⟩ : ∃ N d U, (squareRootGerbe L).IsSplitTower N d U :=
    have ⟨_, _, _, h⟩ := _root_.MainEquivalence.exists_isSplitTower hG X
    ⟨_, _, _, h.squareRootGerbe L⟩
  obtain ⟨τ, hτ⟩ := exists_tStructure_splitTower hG hU
  obtain ⟨m, ⟨ρ⟩⟩ := exists_retract_truncLE_of_coherent hG hGd hη hT adj adj' hff hle hge hU hτ
    (huniv _ hM) h₀
  obtain ⟨F, l, hF, hl, hP, hV⟩ := exists_frames hG (hU.isOpenPart m) (hU.isQuasiCompactPart m)
  have hU' {a b} (f : a ⟶ b) :=
    (hU.isOpenPart m).of_hom ((elementsProj (squareRootGerbe L) F).map f)
  obtain ⟨R, adjF, _, _⟩ := exists_rightAdjoint_elementsPrestack (hU.isOpenPart m)
    (fun a _ => exists_finiteType_squareRootGerbe hG L a) F hU'
  let : r.CommShift ℤ := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have : r.IsTriangulated := adj'.isTriangulated_rightAdjoint
  have : r.Full := adj'.fullyFaithfulROfIsIsoCounit.full
  have : r.Faithful := adj'.fullyFaithfulROfIsIsoCounit.faithful
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (hD := isStableCategory_qcoh ((squareRootGerbe L).elementsPrestack F).deRham)
    (F := Prestack.underlyingPullback (deRhamMap (elementsProj (squareRootGerbe L) F)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh ((squareRootGerbe L).elementsPrestack F).deRham)
    (hD := isStableCategory_qcoh (ClassicalPrestack.restrictPoints _ _ _).deRham)
    (F := Prestack.underlyingPullback (deRhamMap (restrictPointsι _ _ hU')))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (restrictPoints
      ((squareRootGerbe L).elementsPrestack F) _ hU').deRham)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (Prestack.isCocomplete_qcoh _)
    (hC := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (hD := isStableCategory_qcoh ((squareRootGerbe L).elementsPrestack F).deRham)
    (F := Prestack.underlyingPullback (deRhamMap (elementsProj (squareRootGerbe L) F)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (Prestack.isCocomplete_qcoh _)
    (hC := isStableCategory_qcoh ((squareRootGerbe L).elementsPrestack F).deRham)
    (hD := isStableCategory_qcoh (ClassicalPrestack.restrictPoints _ _ _).deRham)
    (F := Prestack.underlyingPullback (deRhamMap (restrictPointsι _ _ hU')))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  exact exists_compact_retract_of_truncLE (halfTwistedTStructure hG L) T hA hgen
    (ge_eq_of_splitTower hτ m) (exists_forall_ge_truncLE hG hU hτ m) hl hP adjF
    (fun G hG => (isZero_pullback_iff _ _).2 fun y ⟨z, hz⟩ =>
      (zeroOver_pullback_iff (O := {a | U m a})).2 (fun y hy => (hτ m 0 G).1 hG y hy.1) y
        (hz ▸ z.2))
    (fun G hG => leftOrthogonal_kernel_pullbackCrystals
      (leftFibrations_pointsMap_elementsProj _ _) hF (hU.isOpenPart m).of_hom
      (leftOrthogonal_kernel_ofHalfTwisted L (hU.isOpenPart m).of_hom (hτ m) hG)) hV
    c (fun K K' _ h => (hff K' h K).2)
    (S := coherentSheaves (nilpotentSupport X Hd η)) hc
    (fun N hN => exists_triangle_of_mem_supportedCoherent hGd hη hT (huniv _ hN))
    (fun b => ⟨_, hge b⟩) (zero_sub n ▸ (halfTwistedTStructure hG L).ge_rightAdjoint T adj' hle h₀)
    (T := (coherentSheaves (nilpotentSupport X Hd η)).map r)
    (fun Z ⟨M, hM, ⟨e⟩⟩ m hm => exists_shiftedPow_eq_zero_of_rightAdjoint adj' ⟨M, ⟨e⟩⟩ fun φ =>
      exists_shiftedPow_eq_zero_of_nilpotentSupport hGd hη ((coherentSheaves _).prop_of_iso
        ((asIso (adj'.counit.app M)).symm ≪≫ c.mapIso e) hM) hm φ)
    ((coherentSheaves _).prop_map_obj r hM) hM ρ

end SatakeTheory.MainEquivalence
