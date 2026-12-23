/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClassRestriction
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyFibre
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPart
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairGysin

/-!
# Restriction to a fibre of the classes on the closed subset of the family of pairs

The classes on the closed subset of the family of pairs restrict bijectively to each fibre.

## Main results

* `SatakeTheory.LoopCoproduct.restrictsBijectively_familyPart`
* `SatakeTheory.LoopCoproduct.holonomicOn_familyPart_of_fibre`: supports.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake
  Abelian
open scoped Polynomial
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

noncomputable section

namespace SatakeTheory.LoopCoproduct

section Spaces

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {Z Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Y.hom] [Smooth Y'.hom] (hY : Y = Y') {p : Y ⟶ Z} {p' : Y' ⟶ Z}
  (hp : p ≍ p') {f : Γ(Y.left, ⊤)} {f' : Γ(Y'.left, ⊤)} (hf : f ≍ f') {i : Z ⟶ Y} {i' : Z ⟶ Y'}
  (hi : i ≍ i')

include hY hp hf hi in
/-- The direct image from a slice, read on an equal space. -/
theorem nonempty_sliceImage_iso_pushforward_of_heq
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (h : Nonempty ((sliceImage p f).obj M ≅ (pushforwardDModule i).obj M)) :
    Nonempty ((sliceImage p' f').obj M ≅ (pushforwardDModule i').obj M) := by
  subst hY
  cases hp
  cases hf
  cases hi
  exact h

variable [(sliceImage p' f').Additive] [PreservesFiniteLimits (sliceImage p' f')]
  [PreservesFiniteColimits (sliceImage p' f')]

omit [CharZero k] [Smooth Z.hom] [Smooth Y.hom] in
include hY hp hf in
/-- Classes in a slice, read on an equal space. -/
theorem bijective_mapExactFunctor_sliceImage_of_heq
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {n : ℕ}
    (h : ∀ [(sliceImage p f).Additive] [PreservesFiniteLimits (sliceImage p f)]
      [PreservesFiniteColimits (sliceImage p f)],
        Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor (sliceImage p f)) :
    Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor (sliceImage p' f') := by
  subst hY
  cases hp
  cases hf
  exact h

end Spaces

attribute [local instance] SheafOfModules.hasExt smooth_line smooth_coordinates

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (L N a : ℕ)

/-- The complement of the closed subset of the family. -/
theorem compl_familyPart : (familyPart ρ L N a).compl =
    pairsOpen ρ a (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) (levelLocus ρ L N).compl
      ((levelLocus ρ L a).preimage (graphLattice ρ 0 a).left.continuous).compl := by
  refine SetLike.ext fun o => (not_and_or.trans (or_congr (not_and_or.trans
    (or_congr Iff.rfl ?_)) Iff.rfl))
  have h : ((levelLocus ρ L N).compl : Set (ρ.latticeAmbient N k).left)ᶜ = levelLocus ρ L N :=
    compl_compl _
  exact not_congr (iff_of_eq (congrArg (fun Z : Set (ρ.latticeAmbient N k).left =>
    _ ∈ _ '' (_ ⁻¹' Z)) h.symm))

attribute [local instance] standardDModuleDerived SheafOfModules.isGrothendieckAbelian

variable {L N} [IsAlgClosed k] [CharZero k] {Q : HolonomicPreservation.{u + 1} k}
  (I : HolonomicInputs Q) (s : k)
  [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom]
  {p : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  (hp : p = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval s))
  {f : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
  (hf : f = pairParameter ρ a (N + a) (X - C s : k[X]))

include I hp hf in
/-- On holonomic modules the slice image is the direct image from the slice. -/
theorem nonempty_cutTarget_iso_pushforward
    {M : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))} (hM : IsHolonomicDModule M) :
    Nonempty ((modulePullback p ⋙ cutTarget f).obj M ≅
      (pushforwardDModule (pairSlice ρ a (N + a) (Polynomial.aeval s))).obj M) := by
  have : Smooth ((graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ⨯ baseOver k k[X]).hom :=
    (prodVariety (windowPairs ρ a (N + a)) (parameterVariety k k[X])).property.1
  refine nonempty_sliceImage_iso_pushforward_of_heq ?_ ?_ ?_ ?_
    (nonempty_sliceImage_pairSlice_iso_pushforward ρ a (N + a) (X : k[X]) (Polynomial.aeval s) I
      (r := X - C s) (by simp) (eq_aeval_of_coordinate_eq_zero s)
        (smoothOfRelativeDimension_line k) hM)
  exacts [rfl, heq_of_eq hp.symm, heq_of_eq hf.symm, HEq.rfl]

variable [(modulePullback p ⋙ cutTarget f).Additive]
  [PreservesFiniteLimits (modulePullback p ⋙ cutTarget f)]
  [PreservesFiniteColimits (modulePullback p ⋙ cutTarget f)]
  {K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf
    (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))}
  {Z : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
  (hZ : (pairSlice ρ a (N + a) (Polynomial.aeval s)).left ⁻¹' familyPart ρ L N a = Z)

include I hp hf hZ in
/-- **Complexes on the fibre go to complexes on the closed subset of the family of pairs.** -/
theorem holonomicOn_familyPart_of_fibre (hK₀ : holonomicOn _ Z K₀) :
    holonomicOn _ (familyPart ρ L N a)
      ((modulePullback p ⋙ cutTarget f).mapDerivedCategory.obj K₀) := by
  have := isClosedImmersion_pairSlice ρ a (N + a) (Polynomial.aeval s : k[X] →ₐ[k] k)
  exact holonomicOn_mapDerivedCategory I (T := familyPairs ρ a (N + a))
    (X := windowPairs ρ a (N + a)) (pairSliceMap ρ a (N + a) s)
    (X' := graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)
    (T' := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) rfl rfl
    (i' := pairSlice ρ a (N + a) (Polynomial.aeval s)) HEq.rfl (modulePullback p ⋙ cutTarget f)
    (fun M hM => nonempty_cutTarget_iso_pushforward ρ a I s hp hf hM) hZ hK₀

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  [PreservesFiniteLimits (modulePullback p)] [PreservesFiniteColimits (modulePullback p)]

include I hp hf hZ hG P in
/-- **Restriction to a fibre of the classes on the closed subset of the family of pairs.** -/
theorem restrictsBijectively_familyPart
    (r : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
      (modulePullback p).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))
    [IsIso r] {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)))}
    {t : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
    (ht : IsConstantComplex (familyPart ρ L N a) t)
    {t₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀} (ht₀ : IsConstantComplex Z t₀) :
    RestrictsBijectively (modulePullback p ⋙ cutTarget f).mapDerivedCategory
      (derivedClass (modulePullback p ⋙ cutTarget f) ((Ext.mk₀ r).comp (cut f
        ((modulePullback p).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))))
          (zero_add 1))) t t₀ := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  have : Smooth ((graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ⨯ baseOver k k[X]).hom :=
    (prodVariety (windowPairs ρ a (N + a)) (parameterVariety k k[X])).property.1
  have := isClosedImmersion_pairSlice ρ a (N + a) (Polynomial.aeval s : k[X] →ₐ[k] k)
  have : (sliceImage p f).Additive := ‹(modulePullback p ⋙ cutTarget f).Additive›
  have : PreservesFiniteLimits (sliceImage p f) :=
    ‹PreservesFiniteLimits (modulePullback p ⋙ cutTarget f)›
  have : PreservesFiniteColimits (sliceImage p f) :=
    ‹PreservesFiniteColimits (modulePullback p ⋙ cutTarget f)›
  refine restrictsBijectively_of_eq I (T := familyPairs ρ a (N + a))
    (X := windowPairs ρ a (N + a)) (pairSliceMap ρ a (N + a) s)
    (pairRetractionMap ρ a (N + a) s) (pairSliceMap_comp ρ a (N + a) s)
    (X' := graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)
    (T' := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) rfl rfl
    (i' := pairSlice ρ a (N + a) (Polynomial.aeval s)) HEq.rfl (modulePullback p ⋙ cutTarget f)
    ?_ ?_ (heq_of_eq (compl_familyPart ρ L N a).symm) ?_ ht hZ ht₀ ?_
  · exact fun M hM => nonempty_cutTarget_iso_pushforward ρ a I s hp hf hM
  · refine fun M M' hM hM' n => bijective_mapExactFunctor_sliceImage_of_heq ?_ ?_ ?_
      (bijective_mapExactFunctor_sliceImage_pairSlice ρ a (N + a) (X : k[X]) (Polynomial.aeval s) I
        (r := X - C s) (by simp) (eq_aeval_of_coordinate_eq_zero s)
          (smoothOfRelativeDimension_line k) hM hM' n)
    exacts [rfl, heq_of_eq hp.symm, heq_of_eq hf.symm]
  · exact bijective_gysinClass_pairs ρ a (N + a) s hp hf r
  · exact fun B K t ht B' => bijective_star_map_pairSliceMap ρ s I hG
      (fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some) a _ _ _ _ ht B'

end SatakeTheory.LoopCoproduct

end
