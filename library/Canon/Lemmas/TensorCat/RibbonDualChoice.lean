import Canon.TensorCat.Ribbon
import Canon.Lemmas.Pivotal.RigidDuals

/-!
# Ribbon structures and the choice of duals

Mathlib's `RightRigidCategory` chooses a right dual for every object, and `TensorCat.IsRibbon`
is stated with the chosen one.  The condition does not depend on the choice:

* `TensorCat.isRibbon_iff_forall_exactPairing`: a twist is a ribbon structure exactly when, for
  every exact pairing of `X` with `Y`, the components at `Y` and at `X` slide into one another
  through the evaluation;
* `TensorCat.isRibbon_congr_rightRigid`: two families of right duals give the same ribbon
  structures.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A ribbon structure slides through the evaluation of every exact pairing of `X` with `Y`, not
only through that of the chosen right dual. -/
theorem IsRibbon.app_whiskerRight_comp_evaluation (h : IsRibbon θ) (X Y : C)
    [p : ExactPairing X Y] :
    θ.hom.app Y ▷ X ≫ ε_ X Y = Y ◁ θ.hom.app X ≫ ε_ X Y := by
  let e : Y ≅ (Xᘁ : C) := rightDualIso p HasRightDual.exact
  have he : e.hom ▷ X ≫ ε_ X (Xᘁ : C) = ε_ X Y :=
    Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation p HasRightDual.exact
  have hd : θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) := by
    have hm : (θ.hom.app X)ᘁ ▷ X ≫ ε_ X (Xᘁ : C) =
        (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) :=
      rightAdjointMate_comp_evaluation (θ.hom.app X)
    have h2 : (θ.hom.app X)ᘁ = θ.hom.app (Xᘁ : C) := h.2 X
    rwa [h2] at hm
  have hn : θ.hom.app Y ≫ e.hom = e.hom ≫ θ.hom.app (Xᘁ : C) :=
    (θ.hom.naturality e.hom).symm
  calc
    θ.hom.app Y ▷ X ≫ ε_ X Y = (θ.hom.app Y ≫ e.hom) ▷ X ≫ ε_ X (Xᘁ : C) := by
      rw [← he, comp_whiskerRight, Category.assoc]
    _ = e.hom ▷ X ≫ (Xᘁ : C) ◁ θ.hom.app X ≫ ε_ X (Xᘁ : C) := by
      rw [hn, comp_whiskerRight, Category.assoc, hd]
    _ = Y ◁ θ.hom.app X ≫ ε_ X Y := by
      rw [← whisker_exchange_assoc]
      exact congrArg (Y ◁ θ.hom.app X ≫ ·) he

/-- A twist is a ribbon structure exactly when it slides through the evaluation of every exact
pairing: a condition on the braided category and the twist in which no choice of duals
appears. -/
theorem isRibbon_iff_forall_exactPairing :
    IsRibbon θ ↔ IsTwist θ ∧ ∀ (X Y : C) [ExactPairing X Y],
      θ.hom.app Y ▷ X ≫ ε_ X Y = Y ◁ θ.hom.app X ≫ ε_ X Y := by
  refine ⟨fun h => ⟨h.1, fun X Y _ => h.app_whiskerRight_comp_evaluation X Y⟩,
    fun h => ⟨h.1, fun X => ?_⟩⟩
  refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq
    (B := X) (B' := (Xᘁ : C)) ?_
  exact (rightAdjointMate_comp_evaluation (θ.hom.app X)).trans (h.2 X (Xᘁ : C)).symm

omit [RightRigidCategory C] in
/-- Two choices of right duals give the same ribbon structures. -/
theorem isRibbon_congr_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @IsRibbon C _ _ _ r₁ θ ↔ @IsRibbon C _ _ _ r₂ θ :=
  (@isRibbon_iff_forall_exactPairing C _ _ _ r₁ θ).trans
    (@isRibbon_iff_forall_exactPairing C _ _ _ r₂ θ).symm

end TensorCat
