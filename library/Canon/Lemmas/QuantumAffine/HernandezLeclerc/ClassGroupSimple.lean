/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.QuantumGroup.HernandezLeclerc.Category

/-!
# Spans of classes and simple modules

For a property closed under submodules and quotients, the span of the classes of the modules with
that property is the span of the classes of the simple ones.  The categories `C_ℓ` have these
closure properties, so their groups are spanned by classes of simple modules.

## Main statements

* `QuantumGroup.QuantumAffine.classGroup_mono`.
* `QuantumGroup.QuantumAffine.classGroup_eq_simple`.
* `QuantumGroup.QuantumAffine.classGroup_isInCategoryC_eq_simple`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open QuantumAffineExampleModules (isHighestLWeightVector_map)

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The span is monotone in the property. -/
theorem classGroup_mono {p p' : TypeOneModule C q → Prop} (h : ∀ V, p V → p' V) :
    classGroup C q p ≤ classGroup C q p' :=
  AddSubgroup.closure_mono (Set.image_mono h)

/-- For a property closed under submodules and quotients, the simple modules with the property
give the same span. -/
theorem classGroup_eq_simple (hq : ¬ IsOfFinOrder q) {p : TypeOneModule C q → Prop}
    (hsub : ∀ (V : TypeOneModule C q) (W : Submodule (QuantumAffine C q) V), p V →
      p (V.ofSubmodule hq W))
    (hquot : ∀ (V : TypeOneModule C q) (W : Submodule (QuantumAffine C q) V), p V →
      p (V.ofQuotient W)) :
    classGroup C q p = classGroup C q (fun V => p V ∧ IsSimpleModule (QuantumAffine C q) V) := by
  refine le_antisymm ?_ (classGroup_mono fun V hV => hV.1)
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨M, hM, rfl⟩
  induction hn : finrank ℂ M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    rcases subsingleton_or_nontrivial M with h | h
    · rw [SetLike.mem_coe, RepGroup.of_eq_zero M]
      exact zero_mem _
    by_cases hs : IsSimpleModule (QuantumAffine C q) M
    · exact AddSubgroup.subset_closure ⟨M, ⟨hM, hs⟩, rfl⟩
    obtain ⟨W, hbot, htop⟩ : ∃ W : Submodule (QuantumAffine C q) M, W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hs ((isSimpleModule_iff _ _).mpr ⟨fun W => or_iff_not_imp_left.mpr (hall W)⟩)
    let W' : Submodule ℂ M := W.restrictScalars ℂ
    have h1 : 0 < finrank ℂ W' := Nat.pos_of_ne_zero fun h0 =>
      hbot ((Submodule.restrictScalars_eq_bot_iff ℂ _ _).mp (Submodule.finrank_eq_zero.mp h0))
    have h2 : finrank ℂ W' < finrank ℂ M := Submodule.finrank_lt fun h0 =>
      htop ((Submodule.restrictScalars_eq_top_iff ℂ _ _).mp h0)
    have h3 : finrank ℂ (M ⧸ W') + finrank ℂ W' = finrank ℂ M :=
      Submodule.finrank_quotient_add_finrank _
    rw [SetLike.mem_coe, RepGroup.of_eq_add (N := M.ofSubmodule hq W) (P := M.ofQuotient W)
      W.subtype W.mkQ W.subtype_injective W.mkQ_surjective (LinearMap.exact_subtype_mkQ W)]
    refine add_mem (ih (finrank ℂ W') (hn ▸ h2) _ (hsub M W hM) rfl)
      (ih (finrank ℂ (M ⧸ W')) (by omega) _ (hquot M W hM) ?_)
    exact ((Submodule.Quotient.restrictScalarsEquiv ℂ W).finrank_eq).symm

variable {ξ : I → ℤ} {ℓ : ℕ}

/-- A quotient of a module in `C_ℓ` is in `C_ℓ`. -/
theorem isInCategoryC_ofQuotient (V : TypeOneModule C q)
    (W : Submodule (QuantumAffine C q) V) (h : IsInCategoryC C q ξ ℓ V) :
    IsInCategoryC C q ξ ℓ (V.ofQuotient W) := by
  intro N S hS
  let f : V →ₗ[QuantumAffine C q] (V.ofQuotient W) ⧸ N := N.mkQ.comp W.mkQ
  let e := f.quotKerEquivOfSurjective (N.mkQ_surjective.comp W.mkQ_surjective)
  let e' : S ≃ₗ[QuantumAffine C q] S.map e.symm.toLinearMap := e.symm.submoduleMap S
  obtain ⟨π, v, hv, hπ⟩ := h (LinearMap.ker f) (S.map e.symm.toLinearMap)
    (IsSimpleModule.congr e'.symm)
  exact ⟨π, e'.symm v, isHighestLWeightVector_map e'.symm hv, hπ⟩

/-- A submodule of a module in `C_ℓ` is in `C_ℓ`. -/
theorem isInCategoryC_ofSubmodule (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (W : Submodule (QuantumAffine C q) V) (h : IsInCategoryC C q ξ ℓ V) :
    IsInCategoryC C q ξ ℓ (V.ofSubmodule hq W) := by
  intro N S hS
  let g : (V.ofSubmodule hq W) ⧸ N →ₗ[QuantumAffine C q] V ⧸ N.map W.subtype :=
    Submodule.mapQ N (N.map W.subtype) W.subtype (Submodule.le_comap_map _ _)
  have hg : Function.Injective g := by
    intro a b hab
    obtain ⟨a, rfl⟩ := N.mkQ_surjective a
    obtain ⟨b, rfl⟩ := N.mkQ_surjective b
    obtain ⟨c, hc, hab⟩ := (Submodule.Quotient.eq _).1 hab
    have hc' : c = a - b := W.subtype_injective (hab.trans (map_sub W.subtype a b).symm)
    exact (Submodule.Quotient.eq _).2 (hc' ▸ hc)
  let e' : S ≃ₗ[QuantumAffine C q] S.map g := Submodule.equivMapOfInjective g hg S
  obtain ⟨π, v, hv, hπ⟩ := h (N.map W.subtype) (S.map g) (IsSimpleModule.congr e'.symm)
  exact ⟨π, e'.symm v, isHighestLWeightVector_map e'.symm hv, hπ⟩

/-- The group of `C_ℓ` is spanned by the classes of its simple modules. -/
theorem classGroup_isInCategoryC_eq_simple (hq : ¬ IsOfFinOrder q) (ξ : I → ℤ) (ℓ : ℕ) :
    classGroup C q (IsInCategoryC C q ξ ℓ) =
      classGroup C q (fun V => IsInCategoryC C q ξ ℓ V ∧
        IsSimpleModule (QuantumAffine C q) V) :=
  classGroup_eq_simple hq (isInCategoryC_ofSubmodule hq) isInCategoryC_ofQuotient

/-- The group of `C_ℓ` lies in the group of `C_m` for `ℓ ≤ m`. -/
theorem classGroup_isInCategoryC_mono (ξ : I → ℤ) {ℓ m : ℕ} (hlm : ℓ ≤ m) :
    classGroup C q (IsInCategoryC C q ξ ℓ) ≤ classGroup C q (IsInCategoryC C q ξ m) :=
  classGroup_mono fun V h N S hS => by
    obtain ⟨π, v, hv, hπ⟩ := h N S hS
    refine ⟨π, v, hv, fun i z hz => ?_⟩
    obtain ⟨k, hk, hzk⟩ := hπ i z hz
    exact ⟨k, hk.trans hlm, hzk⟩

end QuantumGroup.QuantumAffine
