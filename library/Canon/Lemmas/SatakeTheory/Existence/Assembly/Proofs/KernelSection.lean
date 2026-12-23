import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelStrata
import Canon.Lemmas.SatakeTheory.Existence.Eigen.CoendSection
import Canon.Lemmas.SatakeTheory.Existence.Representations.SmallSimpleClass
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.StratifiedSections

/-!
# The kernel as a section of the sheaves on the middle spaces

The kernel of two commutative monoidal functors over all tuples of colours comes from a section of
the family of sheaves on the middle spaces, whose value over one label is the coend of the two
functors.

## Main results

* `SatakeTheory.exists_kernelSection`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack AlgebraicGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
  TensorCat FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  [InnerFibration (middleSheaves.proj k H (spectralSpace X W))]
  (hq' : IsCoCartesianFibration (middleSheaves.proj k H (spectralSpace X W)))
  (hP : PreservesFiniteProductsOfPoints W.obj) (τ : PointwiseTensor (moduleFamilyProj k))
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  [RightRigidCategory (FDComod.{u, u} k A)]
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  [PreservesFiniteCoproducts S.toFiber]
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  [PreservesFiniteCoproducts r.toFiber]
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)

include hA hη hr

/-- **The kernel of two commutative functors** is a section of the sheaves on the middle spaces. -/
theorem exists_kernelSection (hSe : S.IsExchanged) (hre : r.IsExchanged)
    (hlin : ∀ (a : SimpleClass (FDComod.{u, u} k A)) (c : k),
      (kernelFunctor hH W S τ r).toFunctor.map ((c • 𝟙 a.out).op ×ₘ 𝟙 a.out) =
        (kernelFunctor hH W S τ r).toFunctor.map (𝟙 (op a.out) ×ₘ (c • 𝟙 a.out)))
    (h𝒬 : ∀ V, halfTwisted k H X (S.toFunctor.obj V))
    (hR : OneLabelFunctor.HasRigidJoins.{u} S (localStrata hL hH hq).realisation
      (halfTwisted k H X)) :
    ∃ (K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W))
      (κ : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶
        (nerveHoFunctor K).obj (steps 1)) (𝒩 : _),
      K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _ ∧
      IsCoendSection (kernelFunctor hH W S τ r) (nerveHoFunctor K) κ ∧
      IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) (steps 1)
        (fun a : SimpleClass (FDComod.{u, u} k A) => κ a.out) ∧
      (middleStrata hL hH hq' hP).realisation.IsStratified 𝒩 (nerveHoFunctor K) := by
  have := hA.isSemisimple_comod
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  obtain ⟨𝒜, ι, h, ⟨E⟩⟩ := exists_kernelAlgebra hH W τ S r hSe hre hlin
  obtain ⟨F, i, 𝒩, hi, hF, h𝒩, hN⟩ :=
    exists_isStratified_kernel hL hH hq hq' hP τ hA hη hr h E h𝒬 hR
  have := quasicategory_middleSheaves (X := X) hH W
  obtain ⟨K, hK, rfl⟩ := hN.exists_section h𝒩
  obtain ⟨s, hs, hκ⟩ := h.exists_isCoendSection hN.isHomLift i hi hF
  let P := indexFunctor (middleSheaves.proj k H (spectralSpace X W))
  have h₀ := h.keepsSums.isSumOver (IsHomLift.codomain_eq P convolvePair 𝒜.mul)
    fun a => h.isHomLift a.out
  exact ⟨K, _, 𝒩, hK, hκ, h₀.isFiberSum.of_iso (fun _ => Iso.refl _) s
    (fun a => IsHomLift.id ((kernelFunctor hH W S τ r).obj_toFunctor (op a.out, a.out))) hs
      fun _ => Category.id_comp _, hN⟩

end SatakeTheory
