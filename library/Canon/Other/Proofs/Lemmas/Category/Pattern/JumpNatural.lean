import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CocontinuousExtension
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpFree
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# The jump at every object

In a locally finitely presentable category whose compact objects have left duals the jumps of the
objects with duals extend to exactly one automorphism of the free module functor.

## Main definitions

* `Canon.CoendAlgebra.jumpIso`: the jump as an automorphism of the free module functor.

## Main results

* `Canon.CoendAlgebra.jumpIso_app`: on an object with a left dual it is the jump.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [IsLocallyFinitelyPresentable.{v} C]

/-- The compact objects, as a small category. -/
abbrev smallCompacts : SmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory ⥤
    C :=
  (equivSmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory).inverse ⋙
    (ObjectProperty.isFinitelyPresentable.{v} C).ι

omit [MonoidalCategory C] in
/-- The objects of the small model are compact. -/
theorem isFinitelyPresentable_smallCompacts
    (b : SmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory) :
    IsFinitelyPresentable.{v} ((smallCompacts (C := C)).obj b) :=
  ((equivSmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory).inverse.obj
    b).property

namespace CoendAlgebra

variable [BraidedCategory C]
  {F : CoendAlgebra C} {a : Mon C} (g : F.toMon ⟶ a)

/-- The jumps extend to exactly one automorphism of the free module functor. -/
theorem existsUnique_jumpIso
    (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x)) :
    ∃! J : freeModule a ≅ freeModule a,
      ∀ (V x : C) [ExactPairing V x], J.hom.app x = freeJump g V x := by
  have : PreservesColimitsOfSize.{v, v} (freeModule a) :=
    (freeModuleAdjunction a).leftAdjoint_preservesColimits
  let j := smallCompacts (C := C)
  have d : ∀ b, HasLeftDual (j.obj b) :=
      fun b => (hd _ (isFinitelyPresentable_smallCompacts b)).some
  have : ∀ b, IsIso (freeJump g (ᘁ(j.obj b)) (j.obj b)) := fun b => by
    let _ := BraidedCategory.exactPairing_swap (ᘁ(j.obj b)) (j.obj b)
    exact isIso_freeJump g (j.obj b) (ᘁ(j.obj b)) (j.obj b)
  let τ : j ⋙ freeModule a ≅ j ⋙ freeModule a :=
    NatIso.ofComponents (fun b => asIso (freeJump g (ᘁ(j.obj b)) (j.obj b)))
      fun f => freeJump_naturality g _
  obtain ⟨η, hη⟩ := (whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)).2 τ.hom
  obtain ⟨θ, hθ⟩ := (whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)).2 τ.inv
  let J : freeModule a ≅ freeModule a :=
    { hom := η
      inv := θ
      hom_inv_id := (whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)).1 (by
        simp only at hη hθ ⊢
        rw [Functor.whiskerLeft_comp, hη, hθ, Iso.hom_inv_id]
        rfl)
      inv_hom_id := (whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)).1 (by
        simp only at hη hθ ⊢
        rw [Functor.whiskerLeft_comp, hη, hθ, Iso.inv_hom_id]
        rfl) }
  have hj (b) : J.hom.app (j.obj b) = freeJump g (ᘁ(j.obj b)) (j.obj b) := congr(($hη).app b)
  have happ : ∀ (V x : C) [ExactPairing V x], J.hom.app x = freeJump g V x := fun V x _ => by
    refine (isColimitOfPreserves (freeModule a) (j.denseAt x)).hom_ext fun f => ?_
    have hf : (freeModule a).map f.hom ≫ J.hom.app x =
        (freeModule a).map f.hom ≫ freeJump g V x := by
      rw [J.hom.naturality, freeJump_naturality g (V := ᘁ(j.obj f.left)) (V₁ := V), hj]
    have h0 : ((Functor.LeftExtension.mk (𝟭 C) j.rightUnitor.inv).coconeAt x).ι.app f = f.hom :=
      Category.id_comp f.hom
    simp only [Functor.mapCocone_ι_app, h0]
    exact hf
  refine ⟨J, happ, fun J' h => Iso.ext ?_⟩
  refine (whiskerLeft_bijective_of_isDense j (freeModule a) (freeModule a)).1
    (NatTrans.ext (funext fun b => ?_))
  exact (h (ᘁ(j.obj b)) (j.obj b)).trans (hj b).symm

variable (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

/-- The jump, as an automorphism of the free module functor. -/
def jumpIso : freeModule a ≅ freeModule a :=
  (existsUnique_jumpIso g hd).choose

/-- On an object with a left dual it is the jump. -/
theorem jumpIso_app (V x : C) [ExactPairing V x] : (jumpIso g hd).hom.app x = freeJump g V x :=
  (existsUnique_jumpIso g hd).choose_spec.1 V x

end CoendAlgebra

end Canon

end
