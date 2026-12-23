/-
Braided functors that respect the twists are pivotal.
-/
import Canon.Lemmas.Pivotal.DaggerTortile
import Canon.Lemmas.PlaneTangle.Universal
import Canon.Lemmas.Tangle.Ribbon.Uniqueness

/-!
# Pivotal functors between dagger tortile categories

In a dagger tortile category the right curl of an object, closed with the second evaluation of any
exact pairing, is the twist.  So a braided functor between two such categories is pivotal exactly
when it respects the twists.

## Main results

* `CategoryTheory.curl_fe`: the right curl of an exact pairing.
* `CategoryTheory.Functor.isPivotal_iff_map_braidedTwist`: pivotal functors and twists.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory PivotalCategory PivotalUnit PivotalWord
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided functor carries the right curl closed with a morphism to the right curl closed with
its image. -/
theorem Functor.map_curl {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {X Y : C} [ExactPairing X Y] (c : X ⊗ Y ⟶ 𝟙_ C) :
    F.map (ExactPairing.curl c) = @ExactPairing.curl D _ _ _ _ _ (F.mapExactPairing X Y)
      (μ F X Y ≫ F.map c ≫ η F) :=
  Functor.Monoidal.map_curl F X Y (β_ X X).hom c (by simp)

variable [LeftRigidCategory C] [PivotalCategory C] [DaggerCategory C] [IsDaggerTortile C]

attribute [local instance] pairing

/-- The right curl closed with the second evaluation of an exact pairing is the twist. -/
theorem curl_fe {X Y : C} (p : ExactPairing X Y) : ExactPairing.curl (fe p) = braidedTwist X := by
  let u := rightDualIso p (pairing X)
  have h₁ : η_ X Y ≫ (𝟙 X ⊗ₘ u.hom) = η_ X (ᘁX : C) := by
    rw [id_tensorHom]
    exact PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv (pairing X) p
  have h₂ : (𝟙 X ⊗ₘ u.hom) ≫ ε_ (ᘁX : C) X = fe p := by
    rw [← PlaneTangle.fe_dagger, ← pairing_eq_dagger]
    refine tensorHom_comp_fe p (pairing X) (𝟙 X) u.hom ?_
    rw [tensorHom_id]
    exact PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation p (pairing X)
  have h := ExactPairing.curl_naturality (𝟙 X) u.hom h₁ (ε_ (ᘁX : C) X)
  rw [h₂, Category.comp_id, Category.id_comp] at h
  exact h.trans (braidedTwist_eq_rightPartialTrace X).symm

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [LeftRigidCategory D]
  [PivotalCategory D] [DaggerCategory D] [BraidedCategory D] [IsDaggerTortile D]

/-- A braided functor between dagger tortile categories is pivotal exactly when it respects the
twists. -/
theorem Functor.isPivotal_iff_map_braidedTwist (F : C ⥤ D) [F.Braided] :
    F.IsPivotal ↔ ∀ X : C, F.map (braidedTwist X) = braidedTwist (F.obj X) := by
  refine ⟨fun h X => ?_, fun h => ?_⟩
  · rw [← curl_fe (pairing X), F.map_curl, ← h.fe_map, curl_fe]
  · rw [Functor.isPivotal_iff_evaluation]
    intro X
    let _ := F.mapExactPairing (ᘁX : C) X
    change fe (F.mapExactPairing (ᘁX : C) X) = μ F _ _ ≫ F.map (pe X) ≫ η F
    apply ExactPairing.curl_injective
    rw [curl_fe, ← fe_leftDual, ← F.map_curl, curl_fe, h]

end CategoryTheory
