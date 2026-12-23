/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.Homology.ExtExternalBasis
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionProductUnits
import Canon.Lemmas.LanglandsSatake.Fibre.SwapUnits
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ProductDetection
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Free cohomology over the base

The cohomology of a product `X ⨯ J` with coefficients in a complex from `X` is free on the
cohomology of `J`, by the Künneth formula. Here this is a property of a smooth map, as in the
Leray–Hirsch theorem, and it holds for all complexes with holonomic cohomology.

## Main definitions

* `SatakeTheory.IsLerayHirsch`

## Main results

* `SatakeTheory.isLerayHirsch_fst`: the projection from a product.
* `SatakeTheory.IsLerayHirsch.iso_comp`: the property only depends on the map up to isomorphism.
-/

universe d₂ v₁ v₂ u₁ u₂ s u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake

noncomputable section

/-- **From modules to complexes**: when the sums of composites give all maps to the shifts of the
modules in `S`, they give all maps to the bounded complexes with cohomology in `S`. -/
theorem CategoryTheory.Pretriangulated.bijective_sumMap_of_homology {C : Type u₁} [Category.{v₁} C]
    [Abelian C] [HasDerivedCategory.{d₂} C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : DerivedCategory C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] {ι : Type s}
    [DecidableEq ι] {O : ι → DerivedCategory C} {A : D} (ε : ∀ b, A ⟶ F.obj (O b))
    (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]
    (hS : ∀ M, S M → ∀ n : ℤ, Function.Bijective (sumMap F ε (((singleFunctor C 0).obj M)⟦n⟧)))
    {K : DerivedCategory C} (hK : TStructure.t.bounded K)
    (hK' : ∀ i, S ((homologyFunctor C i).obj K)) (n : ℤ) :
    Function.Bijective (sumMap F ε (K⟦n⟧)) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hK
  let P : ObjectProperty (DerivedCategory C) :=
    fun K => ∀ n : ℤ, Function.Bijective (sumMap F ε (K⟦n⟧))
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h n =>
    bijective_sumMap_of_iso F ε ((shiftFunctor _ n).mapIso e) (h n)⟩
  refine prop_of_homology_mem_interval P
    (fun K hK n => bijective_sumMap_of_isZero F ε ((shiftFunctor _ n).map_isZero hK))
    (fun T hT h₁ h₃ => bijective_sumMap_shift_of_distTriang F ε hT h₁ h₃) S (a := a) (b := b)
    (fun m _ _ M hM n => ?_) K (fun i _ _ => hK' i) n
  exact bijective_sumMap_of_iso F ε ((shiftFunctorAdd _ (-m) n).app _ ≪≫
    (shiftFunctor _ n).mapIso (((singleFunctors C).shiftIso (-m) m 0 (by omega)).app M))
      (hS M hM (-m + n))

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard smooth_prod
  SheafOfModules.isGrothendieckAbelian sectionsAlgebra
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k]

/-- The cohomology of `V` with coefficients in the inverse images of holonomic complexes on `X` is
free over that of `X` on some classes `ε b` of `V`, as in the Leray–Hirsch theorem. -/
def IsLerayHirsch {V X : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth X.hom] (f : V ⟶ X)
    [Smooth f.left] : Prop :=
  ∃ (ι : Type u) (_ : DecidableEq ι) (p : ι → ℤ) (ε : ∀ b, (singleFunctor _ 0).obj
    (structureModule V) ⟶ (modulePullback f).mapDerivedCategory.obj
      (((singleFunctor _ 0).obj (structureModule X))⟦p b⟧)),
    ∀ K, holonomicComplexes X K → ∀ n : ℤ,
      Function.Bijective (sumMap (modulePullback f).mapDerivedCategory ε (K⟦n⟧))

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **The cohomology of a product** with coefficients from the first factor is free on that of the
second. -/
theorem isLerayHirsch_fst {J : Over (Spec (CommRingCat.of k))} [Smooth J.hom] [QuasiCompact X.hom]
    [QuasiCompact J.hom] [IsSeparated X.hom] [IsSeparated J.hom]
    [Smooth (prod.fst : X ⨯ J ⟶ X).left] : IsLerayHirsch (prod.fst : X ⨯ J ⟶ X) := by
  classical
  let B := (externalProduct X J).flip
  let W := structureModule J
  let e := fun p => Module.Basis.ofVectorSpace k (CategoryTheory.Abelian.Ext.{u} W W p)
  obtain ⟨κ, -⟩ := exists_fstProductIso X J (Iso.refl W)
  refine ⟨Σ p, Module.Basis.ofVectorSpaceIndex k (CategoryTheory.Abelian.Ext.{u} W W p),
    inferInstance, fun b => (b.1 : ℤ), _, fun K hK n =>
      bijective_sumMap_of_fullyFaithful (F := (B.obj W).mapDerivedCategory)
        (ε := ExtExternal.basisClass B e (structureModule X)) (𝟭 _) (NatIso.mapDerived κ.symm)
          ((singleFunctor _ 0).mapIso structureProductIso) ?_⟩
  refine bijective_sumMap_of_homology _ _ IsHolonomicDModule (fun M hM n =>
    ExtExternal.bijective_sumMap_basisClass (k := k) B e (fun n => ?_) n) hK.1 hK.2 n
  exact (ExtExternal.bijective_product_flip (externalProduct X J) _ _ _ _ n).2
    (bijective_product_externalProduct hM.1.1 isHolonomicDModule_structureModule.1.1 n)

/-- The property for the composite with an isomorphism. -/
theorem IsLerayHirsch.iso_comp {V' V : Over (Spec (CommRingCat.of k))} [Smooth V'.hom]
    [Smooth V.hom] {f : V ⟶ X} [Smooth f.left] (h : IsLerayHirsch f) (e : V' ⟶ V) [IsIso e.left]
    [Smooth (e ≫ f).left] : IsLerayHirsch (e ≫ f) := by
  obtain ⟨ι, _, p, ε, h⟩ := h
  have := isEquivalence_modulePullback_of_isIso e
  let c : (modulePullback f).mapDerivedCategory ⋙ (modulePullback e).mapDerivedCategory ≅
      (modulePullback (e ≫ f)).mapDerivedCategory :=
    StatementNotions.WebsterWilliamson.derivedCompIso (transferPullbackCompareIso e f rfl).symm
  let i : (singleFunctor _ 0).obj (structureModule V') ≅
      (modulePullback e).mapDerivedCategory.obj ((singleFunctor _ 0).obj (structureModule V)) :=
    (singleFunctor _ 0).mapIso (transferPullbackEvalIso e).symm ≪≫
        ((modulePullback e).mapDerivedCategorySingleFunctor 0).symm.app _
  exact ⟨ι, inferInstance, p, _, fun K hK n =>
    bijective_sumMap_of_fullyFaithful (modulePullback e).mapDerivedCategory c i (h K hK n)⟩

end SatakeTheory

end
