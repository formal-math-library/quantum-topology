/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.FamilyExtension
import Canon.Lemmas.SatakeCategory.SimpleSupport

/-!
# Submodules of minimal support

A non-zero quasi-coherent D-module on a Noetherian scheme has a non-zero quasi-coherent submodule
whose support is minimal. A section of that submodule is zero as soon as it vanishes on an open
subset on which the submodule does not, so the support is irreducible, as for a simple module.

## Main results

* `SatakeTheory.exists_minimalSupport`
* `SatakeTheory.isIrreducible_support`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ClassicalLanglands DerivedGeometry
  Opposite TopologicalSpace

namespace SatakeTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- **A non-zero quasi-coherent D-module has a non-zero submodule whose sections are determined on
every open subset on which it does not vanish.** -/
theorem exists_minimalSupport [NoetherianSpace X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (h0 : ¬ IsZero M) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : N ⟶ M), Mono i ∧
      isQuasicoherentDModule X N ∧ ¬ IsZero N ∧
      ∀ W : X.left.Opens, ¬ IsZero (N.over W) → ∀ V : X.left.Opens,
        Function.Injective (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  let supp := fun N : SheafOfModules.{u} (differentialOperatorSheaf X) =>
    (⟨_, isClosed_support N⟩ : Closeds X.left)
  obtain ⟨_, ⟨N, i, hi, hN, hN0, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    {Z : Closeds X.left | ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : N ⟶ M),
      Mono i ∧ isQuasicoherentDModule X N ∧ ¬ IsZero N ∧ supp N = Z}
    ⟨_, M, 𝟙 M, inferInstance, hM, h0, rfl⟩
  refine ⟨N, i, hi, hN, hN0, fun W hW => LanglandsSatake.injective_res_of_forall_mono
    (fun U _ => NoetherianSpace.isCompact _) hN fun K j _ hK hKW => by_contra fun hK0 => hW ?_⟩
  have hle : supp K ≤ supp N := fun x hx U hU hNU => hx U hU <|
    (SheafOfModules.isZero_over_iff K).2 fun V hV =>
      have := (SheafOfModules.isZero_over_iff N).1 hNU V hV
      (app_injective_of_mono j V).subsingleton
  have heq : supp K = supp N := hle.eq_of_not_lt
    (hmin _ ⟨K, j ≫ i, inferInstance, hK, hK0, rfl⟩)
  refine isZero_over_of_locally fun x hx => ?_
  by_contra! hx'
  exact (show x ∈ supp K from heq ▸ fun U hU => hx' U hU) W hx hKW

/-- The support of a module whose sections are determined on every open subset on which it does not
vanish is irreducible. -/
theorem isIrreducible_support {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h0 : ¬ IsZero N)
    (hinj : ∀ W : X.left.Opens, ¬ IsZero (N.over W) → ∀ V : X.left.Opens,
      Function.Injective (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    IsIrreducible {x : X.left | ∀ U : X.left.Opens, x ∈ U → ¬ IsZero (N.over U)} := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have hz : IsZero (N.over ⊤) := isZero_over_of_locally fun x _ => by
      by_contra! hx
      exact h ⟨x, hx⟩
    refine h0 ((IsZero.iff_id_eq_zero N).2 ?_)
    ext V s
    exact ((SheafOfModules.isZero_over_iff N).1 hz V.unop le_top).elim _ _
  · rintro u v hu hv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
    by_contra h
    refine hx ⟨u, hu⟩ hxu ((SheafOfModules.isZero_over_iff N).2 fun V hV =>
      subsingleton_of_forall_eq 0 fun s => hinj ⟨v, hv⟩ (hy _ hyv) V ?_)
    have hz : IsZero (N.over (⟨u, hu⟩ ⊓ ⟨v, hv⟩ : X.left.Opens)) :=
      isZero_over_of_locally fun z hz => by
        by_contra! hz'
        exact h ⟨z, hz', hz⟩
    exact ((SheafOfModules.isZero_over_iff N).1 hz _ (inf_le_inf_right _ hV)).elim _ _

end SatakeTheory
