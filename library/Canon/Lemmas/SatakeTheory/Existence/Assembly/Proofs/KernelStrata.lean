import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelSums
import Canon.Lemmas.SatakeTheory.Existence.Assembly.PulledStrata
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleSums
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.RigidBundles
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata

/-!
# The kernel over all tuples of colours

The kernel of two monoidal functors is a commutative algebra over one label.  On the trivial bundles
it is a sum of values of the functor to the crystals.  If joins of these values are rigid among the
half-twisted crystals, the algebra extends to all tuples of colours.

## Main definitions and results

* `SatakeTheory.localStrata`: the strata of crystals on the local Hecke spaces.
* `SatakeTheory.keepsAt_toChainsHo`: pullback along the trivial bundles keeps universal arrows.
* `SatakeTheory.exists_isStratified_kernel`: the kernel over all tuples.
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

section Sums

variable {O : Type*} [Category* O] {𝒯 : O → Type*} [∀ X, Category* (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ O} (M : S.Realisation P)

/-- **Coproducts over an object belong to a class** that is closed under those of its fibre. -/
theorem Stratification.Realisation.mem_of_isFiberSum {𝒬 : ObjectProperty 𝒳}
    [𝒬.IsClosedUnderIsomorphisms] {X : O} {Λ : Type*}
    (h𝒬 : ∀ {B : Λ → 𝒯 X} {c : Cofan B}, IsColimit c →
      (∀ l, 𝒬 ((M.incl X).obj (B l))) → 𝒬 ((M.incl X).obj c.pt))
    {x : Λ → 𝒳} {y : 𝒳} {i : ∀ l, x l ⟶ y} (hi : ∀ l, P.IsHomLift (𝟙 X) (i l))
    (h : IsFiberSum P X i) (hy : P.obj y = X) (hx : ∀ l, 𝒬 (x l)) : 𝒬 y := by
  obtain ⟨N, e, he⟩ := M.exists_iso y hy
  obtain ⟨A, j, ⟨hj⟩, ha⟩ := M.exists_isColimit_of_isFiberSum (i := fun l => i l ≫ e.hom)
    (fun l => Category.comp_id (𝟙 X) ▸ (inferInstance : P.IsHomLift (𝟙 X ≫ 𝟙 X) (i l ≫ e.hom)))
    (h.of_iso (fun _ => Iso.refl _) e (fun l => IsHomLift.id (IsHomLift.domain_eq P (𝟙 X) (i l)))
      he fun _ => Category.id_comp _)
  exact 𝒬.prop_of_iso e.symm (h𝒬 hj fun l => (ha l).elim fun a _ => 𝒬.prop_of_iso a (hx l))

end Sums

/-- A class that contains universal images is closed under isomorphisms. -/
theorem IsTupleClass.isClosedUnderIsomorphisms {𝒳 : Type*} [Category* 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u}} {𝒬 : ObjectProperty 𝒳} (h : IsTupleClass P 𝒬) :
    𝒬.IsClosedUnderIsomorphisms :=
  ⟨fun e hx => h.image (f := P.map e.hom) (.of_isIso P (P.map e.hom) e.hom) hx⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k}

include hH in
/-- Pullback along the trivial bundles keeps universal arrows. -/
theorem keepsAt_toChainsHo {π : Prestack.point k ⟶ W} {R T : FactorisationOperad.{u + 1}}
    (f : R ⟶ T)
    (x : ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory) :
    KeepsAt (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))) (toChainsHo k H X π) f x :=
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  KeepsTransports.keepsAt (isCoCartesianFibration_middleSheaves hH W)
    (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π))
    (fun _ _ he => isCoCartesianEdge_toChains hH π he) x

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

/-- The strata of crystals on the local Hecke spaces. -/
@[reducible] def localStrata := hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq

variable [InnerFibration (middleSheaves.proj k H (spectralSpace X W))]
  (hq' : IsCoCartesianFibration (middleSheaves.proj k H (spectralSpace X W)))
  (hP : PreservesFiniteProductsOfPoints W.obj)

/-- The strata of sheaves on the middle spaces. -/
@[reducible] def middleStrata := hasColourStrata_sheafTransport (middleLabelledSpace hL hH W hP) hq'

variable (τ : PointwiseTensor (moduleFamilyProj k)) {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  {S : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hr : ∀ V, ∃ O, r.toFunctor.obj V = HomotopyCategory.mk O ∧
    IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
  [PreservesFiniteCoproducts r.toFiber] [RightRigidCategory (FDComod.{u, u} k A)]
  {𝒜 : StepAlgebra (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}
  {ι : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ 𝒜.obj}
  (h : (kernelFunctor hH W S τ r).IsCoendAlgebra
    (fun a : SimpleClass (FDComod.{u, u} k A) => a.out) 𝒜 ι)

include hA hη hr h in
/-- **The kernel extends to all tuples of colours** when joins of the values of the functor to the
crystals are rigid. -/
theorem exists_isStratified_kernel (E : 𝒜.Exchange)
    (h𝒬 : ∀ V, halfTwisted k H X (S.toFunctor.obj V))
    (hR : OneLabelFunctor.HasRigidJoins.{u} S (localStrata hL hH hq).realisation
      (halfTwisted k H X)) :
    ∃ (K : FactorisationOperad.{u + 1} ⥤
        ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory)
      (i : ∀ p, 𝒜.tuple p ≅ K.obj (steps p)) (𝒩 : _),
      (∀ p, (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps p))
        (i p).hom) ∧
      (∀ {p q : ℕ} (g : steps p ⟶ steps q), (i p).hom ≫ K.map g = 𝒜.map g ≫ (i q).hom) ∧
      (∀ {Y} N, 𝒩 Y N → 𝒩 Y (N⟦(-1 : ℤ)⟧)) ∧
      (middleStrata hL hH hq' hP).realisation.IsStratified 𝒩 K := by
  obtain ⟨π, hπ, hπ'⟩ := exists_forgetsAction (k := k) η
  obtain ⟨Λ, V, κ, hκ, hs⟩ := exists_isFiberSum_toChains hH τ S hη hr hπ' h
  have (Y : FactorisationOperad.{u + 1}) : ObjectProperty.IsClosedUnderIsomorphisms fun J =>
      halfTwisted k H X (((localStrata hL hH hq).realisation.incl Y).obj J) ∧
        S.IsCoveredByJoins (localStrata hL hH hq).realisation J :=
    ⟨fun i hJ => ⟨(isStrataClass_halfTwisted hH hq).of_iso i hJ.1, hJ.2.of_iso i⟩⟩
  have := (isTupleClass_halfTwisted (X := X) hH).isClosedUnderIsomorphisms
  have hR' := isRigid_trivialPullbackHo hL hH hA hη hπ hq hq' hP hR.isClosedOnStrata hR.isRigid
  obtain ⟨K, i, hi, hK, hN⟩ := StepAlgebra.exists_isStratified_of_map
    (fun f x => keepsAt_toChainsHo hH f x) (middleStrata hL hH hq' hP).realisation
    (localStrata hL hH hq).realisation (fun Y B => ⟨Iso.refl _, IsHomLift.id
      ((localStrata hL hH hq).realisation.obj_incl ((trivialPullbackHo k H X π Y).obj B))⟩)
    (toChainsHo_comp π) (hasTuples_middleSheaves hH W) (hasTuples_localHeckeSheaves hH)
    h.isStronglyCocartesian_member (h.isSplitOver_mul (hasTuples_middleSheaves hH W)) hκ
    (keepsSums_localHeckeSheaves hH hκ hs) (isTupleClass_halfTwisted hH)
    (isStrataClass_halfTwisted hH hq) ((localStrata hL hH hq).realisation.mem_of_isFiberSum
      (halfTwisted_of_isColimit_cofan hH (steps 1)) hκ hs
      ((Functor.congr_obj (toChainsHo_comp π) 𝒜.obj).trans
        (IsHomLift.codomain_eq _ convolvePair 𝒜.mul)) fun l => h𝒬 (V l)) E hR'
  exact ⟨K, i, _, hi, hK, hR'.shift, hN⟩

end SatakeTheory
