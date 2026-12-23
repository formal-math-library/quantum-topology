import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.SuperVector
import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Fermions do not map to the unit

The unit is no fermion, and a braided functor into a fusion category sends no object with
self-braiding `-1` to an object with a non-zero map to the unit.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.Test

universe v u v₂ u₂

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]

/-- The unit is not a fermion. -/
theorem not_isFermion_of_iso_unit {f : D} (e : f ≅ 𝟙_ D) : ¬ IsFermion f := fun hf => by
  have := hf.simple
  have h := congrArg (fun p => (e.inv ⊗ₘ e.inv) ≫ p ≫ (e.hom ⊗ₘ e.hom)) hf.braiding_self
  simp only [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc,
    e.inv_hom_id, id_tensorHom_id, Category.id_comp, Preadditive.neg_comp,
    Preadditive.comp_neg, tensorHom_comp_tensorHom] at h
  rw [show (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ by simp [← unitors_equal]] at h
  have h2 : (2 : ℂ) • 𝟙 (𝟙_ D ⊗ 𝟙_ D) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  have h0 : IsZero (𝟙_ D ⊗ 𝟙_ D) :=
    (IsZero.iff_id_eq_zero _).2 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  exact Simple.not_isZero f (h0.of_iso (e ≪≫ (λ_ (𝟙_ D)).symm))

variable {P : Type u₂} [Category.{v₂} P] [Abelian P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] [RigidCategory P] [BraidedCategory P]
  [IsFusionCategory ℂ P]

omit [Linear ℂ D] in
/-- A braided functor sends an object with self-braiding `-1` to one with no map to the unit. -/
theorem map_hom_unit_eq_zero (F : D ⥤ P) [F.Braided] [F.Additive] {X : D}
    (hX : (β_ X X).hom = -𝟙 (X ⊗ X)) (v : F.obj X ⟶ 𝟙_ P) : v = 0 := by
  by_contra hv
  have hF : (β_ (F.obj X) (F.obj X)).hom = -𝟙 _ := by
    have h := Functor.map_braiding F X X
    rw [hX, F.map_neg, F.map_id] at h
    rw [← cancel_epi (δ F X X), ← cancel_mono (μ F X X), Category.assoc, ← h]
    simp
  have hvv : (v ⊗ₘ v) = 0 := by
    have h : (v ⊗ₘ v) = -(v ⊗ₘ v) := by
      have hn := BraidedCategory.braiding_naturality v v
      rw [hF, show (β_ (𝟙_ P) (𝟙_ P)).hom = 𝟙 _ by simp [← unitors_equal],
        Category.comp_id, Preadditive.neg_comp, Category.id_comp] at hn
      exact hn
    have h2 : (2 : ℂ) • (v ⊗ₘ v) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hs : Simple (𝟙_ P) := simple_unit ℂ
  have : Epi v := epi_of_nonzero_to_simple hv
  have : Epi (v ⊗ₘ v) := by
    rw [MonoidalCategory.tensorHom_def]
    have h₁ : Epi (v ▷ F.obj X) :=
      have := (tensorRightAdjunction (F.obj X) (F.obj X)ᘁ).isLeftAdjoint
      (tensorRight (F.obj X)).map_epi v
    have h₂ : Epi (𝟙_ P ◁ v) := by rw [MonoidalCategory.id_whiskerLeft]; infer_instance
    exact epi_comp _ _
  have hz : IsZero (𝟙_ P ⊗ 𝟙_ P) := IsZero.of_epi_eq_zero (v ⊗ₘ v) hvv
  exact Simple.not_isZero (𝟙_ P) (hz.of_iso (λ_ (𝟙_ P)).symm)

end Canon.Test
