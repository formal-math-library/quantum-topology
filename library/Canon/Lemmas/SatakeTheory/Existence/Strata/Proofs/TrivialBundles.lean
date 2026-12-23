import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LocalPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.TrivialBundles
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MiddleSpace
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps

/-!
# Pullback along the trivial bundles over the local Hecke spaces

Let `W` be the classifying stack of an affine group.  Pullback of sheaves from the middle space to
the local Hecke space along the trivial bundles has at each colour a right adjoint that respects
strata.

## Main results

* `SatakeTheory.hasLocalPush_middleSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {J : Type u} [CommRing J] [HopfAlgebra k J]
  [Algebra.FiniteType k J] {W : Prestack k} {η : classifyingPoints k J ⟶ W.obj}
  {π : Prestack.point k ⟶ W} (hP : PreservesFiniteProductsOfPoints W.obj)

/-- **Pullback along the trivial bundles has right adjoints** at each colour that respect strata. -/
theorem hasLocalPush_middleSpace (hη : IsClassifyingStack k J η)
    (hπ : IsTrivialTorsorPoint k J η π) (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card) :
    HasLocalPush (leftFibrations_localPoints hL)
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
      (middleLabelledSpace hL hH W hP) Y i := by
  have := quasicategory_dgAlgebra k
  have e := automorphicPoints.toTuples_hom k H X
  obtain ⟨Q, l, f, hl, hf, h, hlf⟩ := exists_trivialBundles_factor hη hπ
    (IsPullback.of_hasPullback (spectralSpace X W).hom (automorphicPoints.toTuples k H X))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) e))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) e))
    (leftFibrations_localPoints hL) rfl rfl (leftFibrations_middleSpace W hL)
    (middleSpace.ofSection_toChains k H (spectralSpace.ofPoint_hom X π)) (pullback.lift_fst _ _ _)
    (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
    (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
    (colourIdentity Y i)
  obtain ⟨G, adj, hG⟩ := exists_localPush_of_hasCompactUnits hl
    (Prestack.leftFibrations_dgPointsMap f hf) h
  rw [hlf] at adj hG
  exact ⟨G, adj, fun R _ N hN => hG _ (Prestack.leftFibrations_dgPointsMap_subprestackMap _ _) N hN⟩

end SatakeTheory

end
