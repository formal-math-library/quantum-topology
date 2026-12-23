/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.CodimensionClasses
import Canon.Lemmas.ClassicalLanglands.DeRham.ComponentIdempotent
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.ClassDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.FibreProduct
import Canon.Lemmas.LanglandsSatake.Fibre.SliceFibre

/-!
# Readings of the families on a space with two slices

A space with two slices carries families of modules which are given at the first slice and direct
images of an external product at the second one.  A reading names the classes of such a family by
the elements of one vector space: they restrict to given classes at the first slice and are read as
tensors at the second one.  The spaces are variables, and an inductive predicate is compared by its
arguments, so that the property passes at no cost from one spelling of the spaces to another.

## Main definitions

* `SatakeTheory.HasReadings`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k]

/-- **Every family on the space has a reading.**  The space `X₀` has slices along `p₀ : X₀ ⟶ Y` at
`s₀` and along `p₁ : X₀ ⟶ X₁` at `s₁`.  A family is a holonomic module `L` on it which is `N₀` at the
first slice and the direct image of `M ⊠ M'` along `σ` at the second one, such that its classes pass
bijectively through both cuts and are moved injectively to `K` along `g`.  For each Künneth
equivalence `κ` of the second slice, given by a class `G` of `σ`, the classes of `L` are named by
the elements of `W` so that they restrict to `bottom` at the first slice, up to a map of `N₀`, and
that reading their restrictions to the second one by `κ`, up to a map, is a map with property
`R`. -/
structure HasReadings {X₀ X₁ Y Z E F : Over (Spec (CommRingCat.of k))} [Smooth X₀.hom]
    [Smooth X₁.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth E.hom] [Smooth F.hom]
    [Smooth (E ⨯ F).hom]
    (p₀ : X₀ ⟶ Y) (s₀ : Γ(X₀.left, ⊤)) (p₁ : X₀ ⟶ X₁) (s₁ : Γ(X₀.left, ⊤))
    [(sliceImage p₀ s₀).Additive] [(sliceImage p₀ s₀).Linear k]
    [PreservesFiniteLimits (sliceImage p₀ s₀)] [PreservesFiniteColimits (sliceImage p₀ s₀)]
    [(sliceImage p₁ s₁).Additive] [(sliceImage p₁ s₁).Linear k]
    [PreservesFiniteLimits (sliceImage p₁ s₁)] [PreservesFiniteColimits (sliceImage p₁ s₁)]
    (g : Z ⟶ X₀) [left_exact : PreservesFiniteLimits (modulePullback g)]
    [right_exact : PreservesFiniteColimits (modulePullback g)] (δ : ℕ)
    (K : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (σ : E ⨯ F ⟶ X₁) [IsClosedImmersion σ.left] [PreservesFiniteLimits (pushforwardDModule σ)]
    [PreservesFiniteColimits (pushforwardDModule σ)]
    {O₀ N₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (v₀ : structureModule Y ⟶ O₀)
    (M : SheafOfModules.{u} (differentialOperatorSheaf E))
    (M' : SheafOfModules.{u} (differentialOperatorSheaf F))
    {V V' W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    [AddCommGroup W] [Module k W]
    (c : V →ₗ[k] ∀ n, Ext.{u} (structureModule E) M n)
    (c' : V' →ₗ[k] ∀ n, Ext.{u} (structureModule F) M' n)
    {T : Type u} (bottom : W → T) (R : (W → V ⊗[k] V') → Prop) : Prop where
  /-- Each family has a reading. -/
  exists_reading : ∀ {L : SheafOfModules.{u} (differentialOperatorSheaf X₀)}
    (_ : IsHolonomicDModule L)
    (θ₀ : (cutTarget s₀).obj L ≅ (sliceImage p₀ s₀).obj N₀) (_ : Mono ((localisationUnit s₀).app L))
    (_ : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule X₀) L n => x.comp (cut s₀ L) rfl)
    (_ : ∃ Ψ ∈ codimensionClasses g δ L K,
      Function.Injective fun x : ∀ n, Ext.{u} (structureModule X₀) L n =>
        gradedComp (gradedMap (modulePullback g) x) Ψ)
    (θ₁ : (cutTarget s₁).obj L ≅
      (sliceImage p₁ s₁).obj ((pushforwardDModule σ).obj (((externalProduct E F).obj M).obj M')))
    (_ : Mono ((localisationUnit s₁).app L))
    (_ : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule X₀) L n => x.comp (cut s₁ L) rfl)
    (v : structureModule (E ⨯ F) ≅
      ((externalProduct E F).obj (structureModule E)).obj (structureModule F))
    {G : ∀ m, Ext.{u} (structureModule X₁) ((pushforwardDModule σ).obj (structureModule (E ⨯ F))) m}
    (_ : ∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule (E ⨯ F)) M l =>
      gradedComp G (gradedMap (pushforwardDModule σ) x))
    (_ : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ).map (dimensionProjection (E ⨯ F) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule X₁)
        ((pushforwardDModule σ).obj (structureModule (E ⨯ F))))
    (κ : V ⊗[k] V' ≃ₗ[k] ∀ n, Ext.{u} (structureModule X₁)
      ((pushforwardDModule σ).obj (((externalProduct E F).obj M).obj M')) n)
    (_ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ)
      (gradedPre v.hom (productClasses.{u, u} k (externalProduct E F) (structureModule E) M
        (structureModule F) M' (c x) (c' y))))),
    ∃ (hγ₀ : ∀ n, Function.Bijective (gysinClass (sliceImage p₀ s₀)
        ((sliceClass p₀ s₀).comp (Ext.mk₀ ((sliceImage p₀ s₀).map v₀)) (add_zero 1))
          (N := N₀) (m := n) rfl))
      (hγ₁ : ∀ n, Function.Bijective (gysinClass (sliceImage p₁ s₁) (sliceClass p₁ s₁)
        (N := (pushforwardDModule σ).obj (((externalProduct E F).obj M).obj M')) (m := n) rfl))
      (w : (pushforwardDModule σ).obj (((externalProduct E F).obj M).obj M') ⟶
        (pushforwardDModule σ).obj (((externalProduct E F).obj M).obj M'))
      (φ : N₀ ⟶ N₀) (e : W ≃ₗ[k] ∀ n, Ext.{u} (structureModule X₀) L n),
      (∀ x, HEq (fibreRestrict k (sliceImage p₀ s₀) hγ₀
        (((cut s₀ L).comp (Ext.mk₀ θ₀.hom) (add_zero 1)).comp
          (Ext.mk₀ ((sliceImage p₀ s₀).map φ)) (add_zero 1)) (e x)) (bottom x)) ∧
      R fun x => κ.symm (gradedPost ((sliceFactorFibre p₁ s₁ θ₁ hγ₁).restrict (e x)) w)

end SatakeTheory

end
