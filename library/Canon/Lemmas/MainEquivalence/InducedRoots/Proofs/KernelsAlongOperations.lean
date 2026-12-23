import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedTransports
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelSheaves

/-!
# Kernels where a colour is a part of an operation

Crystals on the chains for `M` are sheaves on induced pairs.  So maps of crystals agree on the
chains of another operation if and only if the maps of their sheaves agree there.

## Main result

* `SatakeTheory.MainEquivalence.map_kernelSheaves_eq_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke SatakeTheory.Tori SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.ModuleFibre (mapOperation)
open _root_.MainEquivalence (toWholeAction imagedPairsPart imagedCurve
  isPointEquivalence_imagedCurve nonempty_imagedCurve_transport)
open _root_.MainEquivalence.PointArrows (transportComp)

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {n : ℕ} {ρ : ModuleOperation.{u + 1}}
  (o : ρ ⟶ mapOperation (heckeMap n))

/-- **Maps of kernels agree on the chains of an operation** if and only if their sheaves do. -/
theorem map_kernelSheaves_eq_iff {M N : StableHomotopy
      (isStableCategory_qcoh (labelsActionFibre L' (id : Fin (n + 1) → Fin (n + 1))).deRham)}
    {f g : M ⟶ N} :
    (pullImaged (ModuleOperation.toOperation.map o)).map ((kernelSheaves i hG hM n).map f) =
        (pullImaged (ModuleOperation.toOperation.map o)).map ((kernelSheaves i hG hM n).map g) ↔
      (hoPull (deRhamMap (rootedCurveTransport L' (o ≫ toWholeAction n)))).map f =
        (hoPull (deRhamMap (rootedCurveTransport L' (o ≫ toWholeAction n)))).map g := by
  obtain ⟨β⟩ := nonempty_imagedCurve_transport i hG hM o
  let γ := transportComp (rootedCurveBase_exists_lift L') (rootedCurveBase_existsUnique_factor L') o
    (toWholeAction n)
  let α : (imagedPairsPart i hG hM o).comp (stepCurve i hG hM n) ⟶
      (imagedCurve i hG hM ρ).comp (rootedCurveTransport L' (o ≫ toWholeAction n)) :=
    BasedCategory.whiskerRight (invTransformation β) (rootedCurveTransport L' (toWholeAction n)) ≫
      BasedCategory.whiskerLeft (imagedCurve i hG hM ρ) γ.hom
  exact map_crystalValues_eq_iff α (isPointEquivalence_imagedCurve i hG hM ρ)

end SatakeTheory.MainEquivalence

end
