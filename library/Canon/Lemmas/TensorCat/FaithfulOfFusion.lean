/-
Additive monoidal functors out of a fusion category are faithful.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Monoidal functors out of a fusion category are faithful

An additive monoidal functor from a fusion category to a monoidal category whose unit
object is not zero cannot send a non-zero morphism to zero. A morphism `f : X ⟶ Y` is
recovered from its mate `𝟙_ C ⟶ Y ⊗ Xᘁ`; the mate is a morphism from the simple unit object
to a direct sum of simple objects, so each of its components is zero or invertible, and a
functor that does not send the unit object to zero cannot send an invertible component to
zero.

* `TensorCat.IsSemisimpleObject.eq_zero_of_map_eq_zero`: the statement about morphisms from
  a simple object to a direct sum of finitely many simple objects.
* `TensorCat.faithful_of_isFusion`: faithfulness.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Simple

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E]

/-- A morphism `g` from a simple object `S` to a direct sum of finitely many simple objects
is zero as soon as some functor `F` that preserves zero morphisms and does not send the
identity of `S` to zero sends `g` to zero: each component of `g` on a simple summand is zero
or invertible, and an invertible component would force `F.map (𝟙 S) = 0`. -/
theorem IsSemisimpleObject.eq_zero_of_map_eq_zero {S W : C} [Simple S]
    (hW : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (W ≅ b.pt))
    (F : C ⥤ E) [F.PreservesZeroMorphisms]
    (hS : F.map (𝟙 S) ≠ 0) (g : S ⟶ W) (hg : F.map g = 0) : g = 0 := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hW
  have hcomp : ∀ i, g ≫ e.hom ≫ b.π i = 0 := by
    intro i
    by_contra hne
    have := hT i
    have : IsIso (g ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hne
    apply hS
    have h1 : 𝟙 S = g ≫ (e.hom ≫ b.π i) ≫ inv (g ≫ e.hom ≫ b.π i) := by
      simpa only [Category.assoc] using (IsIso.hom_inv_id (g ≫ e.hom ≫ b.π i)).symm
    rw [h1, F.map_comp, hg, zero_comp]
  have htot := IsBilimit.total hb
  calc g = g ≫ e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        rw [htot]
        simp
    _ = ∑ i, (g ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 0 := by
        simp only [hcomp, zero_comp, Finset.sum_const_zero]

end Simple

section Fusion

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {E : Type u₂} [Category.{v₂} E] [Preadditive E] [MonoidalCategory E]
  [MonoidalPreadditive E]

include k in
/-- An additive monoidal functor `F` from a fusion category `C` to a monoidal category `E`
with additive tensor product is faithful, provided the unit object of `E` is not a zero
object (stated as `𝟙 (𝟙_ E) ≠ 0`). -/
theorem faithful_of_isFusion [IsFusion k C] (F : C ⥤ E) [F.Monoidal] [F.Additive]
    (hE : 𝟙 (𝟙_ E) ≠ 0) : F.Faithful := by
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  -- the functor does not kill the identity of the unit object
  have hunit : F.map (𝟙 (𝟙_ C)) ≠ 0 := by
    intro h0
    apply hE
    have h1 : 𝟙 (𝟙_ E) = Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F := by
      rw [F.map_id, Category.id_comp, Functor.Monoidal.ε_η]
    rw [h1, h0, zero_comp, comp_zero]
  -- a morphism killed by the functor is zero
  have key : ∀ {X Y : C} (f : X ⟶ Y), F.map f = 0 → f = 0 := by
    intro X Y f hf
    have hg : F.map (η_ X Xᘁ ≫ f ▷ Xᘁ) = 0 := by
      rw [F.map_comp, Functor.Monoidal.map_whiskerRight, hf, MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero, comp_zero]
    have hg0 : η_ X Xᘁ ≫ f ▷ Xᘁ = 0 :=
      IsSemisimpleObject.eq_zero_of_map_eq_zero (exists_bicone_simple k (Y ⊗ Xᘁ)) F hunit _ hg
    have hzig : f = (λ_ X).inv ≫ (η_ X Xᘁ ≫ f ▷ Xᘁ) ▷ X ≫ (α_ Y Xᘁ X).hom ≫
        Y ◁ ε_ X Xᘁ ≫ (ρ_ Y).hom := by
      rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
        ← whisker_exchange_assoc, rightUnitor_naturality, ← Category.assoc (η_ X Xᘁ ▷ X),
        ← Category.assoc (η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom), Category.assoc (η_ X Xᘁ ▷ X),
        ExactPairing.evaluation_coevaluation]
      simp
    rw [hzig, hg0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  refine ⟨fun {X Y f g} h => ?_⟩
  have h0 : F.map (f - g) = 0 := by rw [F.map_sub, h, sub_self]
  exact sub_eq_zero.mp (key _ h0)

end Fusion

end TensorCat
