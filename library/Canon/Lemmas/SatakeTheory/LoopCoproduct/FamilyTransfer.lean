/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ConstantComplex
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Existence
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPartFibres
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyRestriction
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GysinClasses

/-!
# Classes go from one fibre of the family of pairs to another

A class on the products of loops and lattices of a level is the restriction of a class on the family
of pairs, which restricts to a class on the fibre where the roots are apart. It restricts to zero on
the products of a smaller level when that class does.

## Main results

* `SatakeTheory.LoopCoproduct.exists_isFibreClass_root`
* `SatakeTheory.LoopCoproduct.comp_eq_zero_of_root`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake
  Abelian
open scoped Polynomial
open Polynomial (X C)

noncomputable section

namespace SatakeTheory

namespace LoopCoproduct

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived
  SheafOfModules.isGrothendieckAbelian

/-- The derived category of modules over differential operators. -/
abbrev Complexes {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {L L' N : ℕ} (a : ℕ)

/-- The closed subset of the family of pairs grows with the level. -/
theorem familyPart_mono (h : L ≤ L') : familyPart ρ L N a ≤ familyPart ρ L' N a := fun _ hp =>
  ⟨⟨hp.1.1, Set.image_mono (Set.preimage_mono (levelLocus_mono ρ h N)) hp.1.2⟩,
    levelLocus_mono ρ h a hp.2⟩

variable [IsAlgClosed k] [CharZero k]
  [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom]

section Extension

variable {p : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  {f : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
  [(modulePullback p ⋙ cutTarget f).Additive]
  [PreservesFiniteLimits (modulePullback p ⋙ cutTarget f)]
  [PreservesFiniteColimits (modulePullback p ⋙ cutTarget f)] {s : k}
  (hp : p = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval s))
  (hf : f = pairParameter ρ a (N + a) (X - C s : k[X]))
  {Z : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
  (hZ : (pairSlice ρ a (N + a) (Polynomial.aeval s)).left ⁻¹' familyPart ρ L N a = Z)
  {K₀ : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)} (hK₀ : holonomicOn _ Z K₀)

include hp hf hZ hK₀ in
/-- Classes on the closed subset of the family of pairs extend uniquely to values in the direct
image of a complex on a fibre. -/
theorem bijective_comp_fibre (hL : L ≤ L')
    {K : Complexes ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)}
    {t : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
    (ht : IsConstantComplex (familyPart ρ L' N a) t) (i : ℤ) :
    Function.Bijective fun g : ShiftedHom K
      ((modulePullback p ⋙ cutTarget f).mapDerivedCategory.obj K₀) i => t ≫ g := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  exact ht.bijective_shiftedHom (holonomicOn_mono (familyPart_mono ρ a hL) _
    (holonomicOn_familyPart_of_fibre ρ a I s hp hf hZ hK₀)) i

end Extension

variable {p₀ p₁ : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  {f₀ f₁ : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
  [(modulePullback p₀ ⋙ cutTarget f₀).Additive]
  [PreservesFiniteLimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [PreservesFiniteColimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [(modulePullback p₁ ⋙ cutTarget f₁).Additive]
  [PreservesFiniteLimits (modulePullback p₁ ⋙ cutTarget f₁)]
  [PreservesFiniteColimits (modulePullback p₁ ⋙ cutTarget f₁)]
  [PreservesFiniteLimits (modulePullback p₀)] [PreservesFiniteColimits (modulePullback p₀)]
  [PreservesFiniteLimits (modulePullback p₁)] [PreservesFiniteColimits (modulePullback p₁)]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (r₀ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₀).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))
  [IsIso r₀]
  (r₁ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₁).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))
  [IsIso r₁] {K₀ K₀' : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
  {t₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀}
  {t₀' : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀'} {q₀ : K₀ ⟶ K₀'} (h₀ : t₀ ≫ q₀ = t₀')
  {R : Type u} [CommRing R] [Algebra k R] {s : R} {r q : R[X]} (hs : IsUnit s)
  (hq : IsRootMultiplier N a s r q) (ψ : R →ₐ[k] k)
  (hp₀ : p₀ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k)))
  (hp₁ : p₁ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (ψ s)))
  (hf₀ : f₀ = pairParameter ρ a (N + a) (X : k[X]))
  (hf₁ : f₁ = pairParameter ρ a (N + a) (X - C (ψ s) : k[X]))
  {Z₁ : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
  {K : Complexes ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)}
  {t : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
  (ht : IsConstantComplex (familyPart ρ L' N a) t)
  {K₁ : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
  {t₁ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₁} {i : ℤ}

include hp₀ hp₁ hf₀ hf₁ hG P ht in
/-- **Classes go from the fibre at the origin to the fibre where the roots are apart.** -/
theorem exists_isFibreClass_root (hN : L' ≤ N)
    (hZ₁ : (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L' N a =
      Z₁) (ht₀ : IsConstantComplex (windowPart ρ L' N a) t₀) (ht₁ : IsConstantComplex Z₁ t₁)
    (z : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ i) :
    ∃ (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K i)
      (y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₁ i),
      IsFibreClass (modulePullback p₀ ⋙ cutTarget f₀).mapDerivedCategory
        (derivedClass (modulePullback p₀ ⋙ cutTarget f₀) ((Ext.mk₀ r₀).comp (cut f₀
          ((modulePullback p₀).obj (structureModule _))) (zero_add 1))) t t₀ y z ∧
      IsFibreClass (modulePullback p₁ ⋙ cutTarget f₁).mapDerivedCategory
        (derivedClass (modulePullback p₁ ⋙ cutTarget f₁) ((Ext.mk₀ r₁).comp (cut f₁
          ((modulePullback p₁).obj (structureModule _))) (zero_add 1))) t t₁ y y₁ := by
  have I := (nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))).some
  exact RestrictsBijectively.exists_isFibreClass
    (restrictsBijectively_familyPart ρ a I 0 hp₀ (by rw [hf₀, Polynomial.C_0, sub_zero])
      (preimage_familyPart_zero ρ a hG P (Polynomial.aeval_X 0) hN) hG P r₀ ht ht₀)
    (restrictsBijectively_familyPart ρ a I (ψ s) hp₁ hf₁
      ((preimage_familyPart_root ρ a hG P hs hq ψ (Polynomial.aeval_X _) hN).trans hZ₁) hG P r₁
        ht ht₁) z

set_option linter.unusedSectionVars false in -- the linter takes minutes
include hp₀ hp₁ hf₀ hf₁ hG P h₀ ht in
/-- A class on the products of loops and lattices restricts to zero on those of a smaller level when
the class where the roots are apart does. -/
theorem comp_eq_zero_of_root (hL : L ≤ L') (hN : L' ≤ N)
    (hZ₁ : (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L N a = Z₁)
    (ht₀' : IsConstantComplex (windowPart ρ L N a) t₀')
    {K₁' : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
    {t₁' : (singleFunctor _ 0).obj (structureModule _) ⟶ K₁'} {q₁ : K₁ ⟶ K₁'}
    (ht₁' : IsConstantComplex Z₁ t₁') (h₁ : t₁ ≫ q₁ = t₁')
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K i}
    {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ i}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₁ i}
    (hy₀ : IsFibreClass (modulePullback p₀ ⋙ cutTarget f₀).mapDerivedCategory
      (derivedClass (modulePullback p₀ ⋙ cutTarget f₀) ((Ext.mk₀ r₀).comp (cut f₀
        ((modulePullback p₀).obj (structureModule _))) (zero_add 1))) t t₀ y z)
    (hy₁ : IsFibreClass (modulePullback p₁ ⋙ cutTarget f₁).mapDerivedCategory
      (derivedClass (modulePullback p₁ ⋙ cutTarget f₁) ((Ext.mk₀ r₁).comp (cut f₁
        ((modulePullback p₁).obj (structureModule _))) (zero_add 1))) t t₁ y y₁)
    (h₂ : y₁ ≫ q₁⟦i⟧' = 0) : z ≫ q₀⟦i⟧' = 0 := by
  have I := (nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))).some
  have : IsSeparated ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    (familyPairs ρ a (N + a)).property.2.1
  have : QuasiCompact ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    (familyPairs ρ a (N + a)).property.2.2
  have hf₀' : f₀ = pairParameter ρ a (N + a) (X - C (0 : k) : k[X]) := by
    rw [hf₀, Polynomial.C_0, sub_zero]
  have hZ₀ := preimage_familyPart_zero ρ a hG P (Polynomial.aeval_X (0 : k)) (hL.trans hN)
  have hZ := (preimage_familyPart_root ρ a hG P hs hq ψ (Polynomial.aeval_X _) (hL.trans hN)).trans
    hZ₁
  obtain ⟨K', t', ht'⟩ := exists_isConstantComplex ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯
    graphAmbient ρ 0 a) (familyPart ρ L N a)
  obtain ⟨q', hq', -⟩ := ht.2 _ (holonomicOn_mono (familyPart_mono ρ a hL) _ ht'.1) t'
  exact RestrictsBijectively.comp_eq_zero
    (restrictsBijectively_familyPart ρ a I 0 hp₀ hf₀' hZ₀ hG P r₀ ht' ht₀')
    (restrictsBijectively_familyPart ρ a I (ψ s) hp₁ hf₁ hZ hG P r₁ ht' ht₁') hq' h₀ h₁
    (bijective_comp_fibre ρ a hp₀ hf₀' hZ₀ ht₀'.1 hL ht _).1
    (bijective_comp_fibre ρ a hp₁ hf₁ hZ ht₁'.1 hL ht _).1 hy₀ hy₁ h₂

end LoopCoproduct

end SatakeTheory

end
