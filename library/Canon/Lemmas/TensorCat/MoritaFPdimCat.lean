import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatOne

/-!
# Categorically Morita equivalent fusion categories have the same dimension

* `TensorCat.small_of_isFusion`: the ground field of a fusion category is small with respect to
  the universe of its morphisms.
* `TensorCat.exists_isFusion_isTensorEquivalent_of_small`: a fusion category has a model with
  objects in any universe and morphisms in any universe for which the ground field is small.
* `TensorCat.FPdimCat_eq_of_isMoritaEquivalent`: categorically Morita equivalent fusion
  categories, in any universes, have the same Frobenius–Perron dimension. By Ostrik's theorem
  the second category is the category of bimodules over an algebra of a model of the first one,
  and the bimodules over an algebra of a fusion category have the dimension of that category.
-/

universe w v v₂ u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]

/-- The ground field of a fusion category is small with respect to the universe of the
morphisms: it embeds into the endomorphisms of the unit object. -/
theorem small_of_isFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] : Small.{v} k := by
  have := IsFusion.simple_unit k C
  refine small_of_injective (f := fun a : k => a • 𝟙 (𝟙_ C)) fun a b h => ?_
  by_contra hne
  have h0 : (a - b) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 h
  exact id_nonzero (𝟙_ C) ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne))

/-- A fusion category has a model whose objects form a type of any given universe and whose
morphisms lie in any given universe for which the ground field is small. -/
theorem exists_isFusion_isTensorEquivalent_of_small [Small.{v} k] (D : Type u₂)
    [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] :
    ∃ (D₀ : Type u) (_ : Category.{v} D₀) (_ : Preadditive D₀) (_ : Linear k D₀)
      (_ : MonoidalCategory D₀), IsFusion k D₀ ∧ IsTensorEquivalent k D₀ D := by
  have : LocallySmall.{v} D := ⟨fun X Y =>
    haveI := IsLocallyFinite.finite_hom (k := k) X Y
    Module.Finite.small.{v} k (X ⟶ Y)⟩
  obtain ⟨D₁, _, _, _, _, hD⟩ := exists_isTensorEquivalent_of_locallySmall.{w, v} k D
  have : IsFusion k D₁ := hD.isFusion
  obtain ⟨D₀, _, _, _, _, hD₀, e⟩ := exists_small_isFusion_isTensorEquivalent.{w, v, u} k D₁
  exact ⟨D₀, inferInstance, inferInstance, inferInstance, inferInstance, hD₀, e.trans hD.symm⟩

variable [IsAlgClosed k]

/-- Categorically Morita equivalent fusion categories with morphisms in the same universe have
the same Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_isMoritaEquivalent_of_hom {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) : FPdimCat k C = FPdimCat k D := by
  obtain ⟨C', _, _, _, _, hC', e'⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v, u} k C
  obtain ⟨hmp, hml, hco, hL, hR, B, hfrob, hconn, hfus, hDB⟩ :=
    isAlgebraDual_of_isMoritaEquivalent k e'.symm h
  rw [← FPdimCat_eq_of_isTensorEquivalent k e', FPdimCat_eq_of_isTensorEquivalent k hDB,
    BimodCatB.FPdimCat_eq k B]

/-- **Categorically Morita equivalent fusion categories have the same Frobenius–Perron
dimension.** -/
theorem FPdimCat_eq_of_isMoritaEquivalent {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) : FPdimCat k C = FPdimCat k D := by
  have := small_of_isFusion k C
  obtain ⟨D₀, _, _, _, _, hD₀, e⟩ := exists_isFusion_isTensorEquivalent_of_small.{w, v, v₂, u₂} k D
  obtain ⟨hC, -, M, _, _, _, _, hM, hDM⟩ := h
  have h' : IsMoritaEquivalent k C D₀ :=
    ⟨hC, inferInstance, M, inferInstance, inferInstance, inferInstance, inferInstance, hM,
      e.trans hDM⟩
  rw [FPdimCat_eq_of_isMoritaEquivalent_of_hom k h', FPdimCat_eq_of_isTensorEquivalent k e]

end TensorCat
