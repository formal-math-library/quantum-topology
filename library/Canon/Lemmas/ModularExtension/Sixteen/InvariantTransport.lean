import Canon.Lemmas.ModularExtension.Sixteen.Invariant
import Canon.ModularExtension.EquivalentExtension
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The braiding invariant is an invariant of equivalent extensions

A `ℂ`-linear braided equivalence `F : M ⥤ M'` that carries the image of the fermion under
`ι : sVec ⥤ M` to its image under `ι' : sVec ⥤ M'` maps odd objects to odd objects, and maps a
witness of the braiding invariant `TensorCat.Sixteen.IsInvariant ι ξ` to a witness of
`TensorCat.Sixteen.IsInvariant ι' ξ`.  So equivalent extensions of `sVec` have the same
braiding invariants (`TensorCat.Sixteen.IsInvariant.of_isEquivalentExtension`).
-/

universe v v' u u'

namespace TensorCat

namespace Sixteen

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The braiding of two images under a braided functor `F` is the image of the braiding,
between the comparison isomorphisms of `F`. -/
theorem braiding_map {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
    {M' : Type u'} [Category.{v'} M'] [MonoidalCategory M'] [BraidedCategory M'] (F : M ⥤ M')
    [F.Braided] (X Y : M) :
    (β_ (F.obj X) (F.obj Y)).hom = μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X := by
  rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {M' : Type u'} [Category.{v'} M'] [Preadditive M'] [Linear ℂ M']
  [MonoidalCategory M'] [BraidedCategory M']

omit [Linear ℂ M] [Linear ℂ M'] in
/-- A braided additive functor `F` maps an object that is odd for `ι` to an object that is odd
for `ι'`, when `F` carries the image of the fermion under `ι` to its image under `ι'`. -/
theorem IsOdd.map {ι : SVec.1 ⥤ M} {ι' : SVec.1 ⥤ M'} (F : M ⥤ M') [F.Braided] [F.Additive]
    (e : F.obj (ι.obj SVec.fermion) ≅ ι'.obj SVec.fermion) {X : M} (h : IsOdd ι X) :
    IsOdd ι' (F.obj X) := by
  unfold IsOdd at h ⊢
  have h1 : (β_ (F.obj (ι.obj SVec.fermion)) (F.obj X)).hom ≫
      (β_ (F.obj X) (F.obj (ι.obj SVec.fermion))).hom = -𝟙 _ := by
    rw [braiding_map, braiding_map, Category.assoc, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc, h, F.map_neg, F.map_id,
      Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Functor.Monoidal.μ_δ]
  have h2 : (β_ (ι'.obj SVec.fermion) (F.obj X)).hom ≫
      (β_ (F.obj X) (ι'.obj SVec.fermion)).hom =
      e.inv ▷ F.obj X ≫ ((β_ (F.obj (ι.obj SVec.fermion)) (F.obj X)).hom ≫
        (β_ (F.obj X) (F.obj (ι.obj SVec.fermion))).hom) ≫ e.hom ▷ F.obj X := by
    rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, e.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  rw [h2, h1, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight]

/-- A `ℂ`-linear braided equivalence that carries the image of the fermion under `ι` to its
image under `ι'` carries a braiding invariant of `ι` to a braiding invariant of `ι'`. -/
theorem IsInvariant.map {ι : SVec.1 ⥤ M} {ι' : SVec.1 ⥤ M'} (F : M ⥤ M') [F.Braided]
    [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (e : F.obj (ι.obj SVec.fermion) ≅ ι'.obj SVec.fermion) {ξ : ℂ} (h : IsInvariant ι ξ) :
    IsInvariant ι' ξ := by
  rcases h with ⟨a, ha, hodd, hβ⟩ | ⟨σ, i, j, r₁, r₂, hσ, hodd, hi, hj, hiβ, hjβ, hξ⟩
  · refine Or.inl ⟨F.obj a, simple_obj F a, hodd.map F e, ?_⟩
    rw [braiding_map, hβ, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Functor.Monoidal.μ_δ]
  · refine Or.inr ⟨F.obj σ, ε F ≫ F.map i ≫ δ F σ σ, e.inv ≫ F.map j ≫ δ F σ σ, r₁, r₂,
      simple_obj F σ, hodd.map F e, ?_, ?_, ?_, ?_, hξ⟩
    · intro h0
      apply hi
      apply F.map_injective
      rw [F.map_zero, ← cancel_epi (ε F), ← cancel_mono (δ F σ σ), Category.assoc, h0,
        Limits.comp_zero, Limits.zero_comp]
    · intro h0
      apply hj
      apply F.map_injective
      rw [F.map_zero, ← cancel_epi e.inv, ← cancel_mono (δ F σ σ), Category.assoc, h0,
        Limits.comp_zero, Limits.zero_comp]
    · rw [braiding_map, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc,
        ← F.map_comp_assoc, hiβ, F.map_smul, Linear.smul_comp, Linear.comp_smul]
    · rw [braiding_map, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc,
        ← F.map_comp_assoc, hjβ, F.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- Equivalent extensions of `sVec` have the same braiding invariants. -/
theorem IsInvariant.of_isEquivalentExtension {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ M'}
    [ι'.Braided] (h : IsEquivalentExtension ι ι') {ξ : ℂ} (hξ : IsInvariant ι ξ) :
    IsInvariant ι' ξ := by
  obtain ⟨F, hF, hE, hA, hL, e, -⟩ := h
  exact hξ.map F (e.app SVec.fermion)

end Sixteen

end TensorCat
