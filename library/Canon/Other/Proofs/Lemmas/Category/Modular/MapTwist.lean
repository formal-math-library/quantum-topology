import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# Braided functors preserve twists in positive dimensions

A braided linear functor between pre-modular categories with positive dimensions carries the twist
to the twist: every summand of the image of a simple object has its twist.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D]

/-- A braided linear functor between categories with positive dimensions preserves twists. -/
theorem map_twist_of_braided (hC : HasPositiveDimensions C) (hD : HasPositiveDimensions D)
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] (X : C) :
    F.map (RibbonCategory.twist X).hom = (RibbonCategory.twist (F.obj X)).hom := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass D) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  have hrep : ∀ s : SimpleClass C, (RibbonCategory.twist (F.obj s.rep)).hom =
      twistScalar ℂ s.rep • 𝟙 (F.obj s.rep) := fun s => by
    obtain ⟨n, y, p, q, h⟩ := (isSplittingFamily_simpleRep ℂ (C := D)).exists_sum_eq_id
      (F.obj s.rep)
    rw [← Category.comp_id (RibbonCategory.twist (F.obj s.rep)).hom, ← h, Preadditive.comp_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : q i = 0
    · simp [hq]
    have hy := twistScalar_eq_of_multiplicity_ne_zero F hC hD s (y i) (by
      rw [multiplicity_eq_finrank_hom]
      exact (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hq⟩).ne')
    rw [← RibbonCategory.twist_naturality_assoc, twist_eq_smul (k := ℂ) (y i).rep, hy,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  obtain ⟨n, y, p, q, h⟩ := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  rw [← Category.comp_id (RibbonCategory.twist X).hom,
    ← Category.comp_id (RibbonCategory.twist (F.obj X)).hom, ← F.map_id, ← h, F.map_sum,
    Preadditive.comp_sum, Preadditive.comp_sum, F.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RibbonCategory.twist_naturality_assoc, F.map_comp (p i) (q i),
    ← RibbonCategory.twist_naturality_assoc, hrep, twist_eq_smul (k := ℂ) (y i).rep,
    F.map_comp, F.map_comp]
  simp

end Canon
