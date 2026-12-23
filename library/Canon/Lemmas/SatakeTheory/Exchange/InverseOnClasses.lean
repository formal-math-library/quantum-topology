/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Inverses on classes of endomorphisms

An endomorphism of a module that is bijective on finite-dimensional classes has an endomorphism
inverting it there: the operators of endomorphisms form a subspace, closed under following by the
operator of the given one, and that is injective on it.

## Main results

* `SatakeTheory.Exchange.exists_inverse_on_classes`
-/

noncomputable section

universe t w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake

namespace SatakeTheory.Exchange

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {O N : C}

variable (k O N) in
/-- Endomorphisms as operators on classes. -/
def classesAction : (N ⟶ N) →ₗ[k] Module.End k (∀ n, Ext.{w} O N n) where
  toFun u := gradedPostLinear k O u
  map_add' u u' := LinearMap.ext fun z => funext fun n => by
    simp [gradedPostLinear, gradedPost, Ext.mk₀_add]
  map_smul' r u := LinearMap.ext fun z => funext fun n => by
    simp [gradedPostLinear, gradedPost, Ext.mk₀_smul]

/-- **An endomorphism bijective on finite-dimensional classes is inverted there by one.** -/
theorem exists_inverse_on_classes [FiniteDimensional k (∀ n, Ext.{w} O N n)] (φ : N ⟶ N)
    (h : Function.Bijective fun z : ∀ n, Ext.{w} O N n => gradedPost z φ) :
    ∃ χ : N ⟶ N, ∀ z : ∀ n, Ext.{w} O N n, gradedPost (gradedPost z φ) χ = z := by
  have hmem : ∀ g ∈ LinearMap.range (classesAction k O N),
      g * classesAction k O N φ ∈ LinearMap.range (classesAction k O N) := by
    rintro _ ⟨χ, rfl⟩
    exact ⟨φ ≫ χ, LinearMap.ext fun z => (gradedPost_gradedPost z φ χ).symm⟩
  let L : LinearMap.range (classesAction k O N) →ₗ[k] LinearMap.range (classesAction k O N) :=
    (LinearMap.mulRight k (classesAction k O N φ)).restrict hmem
  have hL : Function.Injective L := fun f g hfg => Subtype.ext <| LinearMap.ext fun z => by
    obtain ⟨y, rfl⟩ := h.2 z
    exact LinearMap.congr_fun (congrArg Subtype.val hfg) y
  have h1 : (1 : Module.End k (∀ n, Ext.{w} O N n)) ∈ LinearMap.range (classesAction k O N) :=
    ⟨𝟙 N, LinearMap.ext fun z => gradedPost_id z⟩
  have : FiniteDimensional k (LinearMap.range (classesAction k O N)) :=
    FiniteDimensional.finiteDimensional_submodule _
  have hL' : Function.Surjective L := (IsArtinian.surjective_of_injective_endomorphism L hL)
  obtain ⟨⟨g, χ, rfl⟩, hg⟩ := hL' ⟨1, h1⟩
  exact ⟨χ, fun z => LinearMap.congr_fun (congrArg Subtype.val hg) z⟩

/-- An endomorphism through which a bijection onto finite-dimensional classes factors is inverted
there by one. -/
theorem exists_inverse_of_factor [FiniteDimensional k (∀ n, Ext.{w} O N n)] {W : Type*}
    (φ : N ⟶ N) (f g : W → ∀ n, Ext.{w} O N n) (hf : Function.Surjective f)
    (h : ∀ x, f x = gradedPost (g x) φ) :
    ∃ χ : N ⟶ N, ∀ z : ∀ n, Ext.{w} O N n, gradedPost (gradedPost z φ) χ = z := by
  have hs : Function.Surjective (gradedPostLinear k O φ) := fun z => by
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨g x, (h x).symm⟩
  exact exists_inverse_on_classes (k := k) φ ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

end SatakeTheory.Exchange

end
