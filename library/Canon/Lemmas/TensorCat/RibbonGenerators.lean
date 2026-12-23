/-
A twist that commutes with duality on a generating object is a ribbon structure.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# Ribbon structures from generators

Let `θ` be a twist of a braided monoidal category with duals. The objects `X` for which `θ`
commutes with duality, `(θ_X)^* = θ_{X^*}`, contain the unit object and are closed under tensor
products (`TensorCat.IsTwist.rightMate_app_unit`,
`TensorCat.IsTwist.rightMate_app_tensor_rightDual`); in a preadditive category they are closed
under retracts of finite direct sums. So a twist that commutes with duality on one object `V` is
a ribbon structure as soon as every object is a retract of a finite direct sum of tensor powers
of `V`.

* `TensorCat.IsTwist.rightAdjointMate_app_tensorPow`: the tensor powers.
* `TensorCat.rightAdjointMate_app_of_sum_comp_eq_id`: the closure under retracts of finite
  direct sums.
* `TensorCat.IsTwist.isRibbon_of_tensorPow`: the criterion.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- If a twist commutes with duality on `X`, it commutes with duality on the tensor powers of
`X`. -/
theorem IsTwist.rightAdjointMate_app_tensorPow (hθ : IsTwist θ) {X : C}
    (hX : rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C)) (n : ℕ) :
    rightAdjointMate (θ.hom.app (BraidRep.tensorPow X n)) =
      θ.hom.app ((BraidRep.tensorPow X n)ᘁ : C) := by
  induction n with
  | zero =>
    let _ : HasRightDual (𝟙_ C) := RightRigidCategory.rightDual (𝟙_ C)
    exact rightMate_twist_of_rightMate_twist (𝟙_ C) (𝟙_ C) ((𝟙_ C)ᘁ : C)
      (hθ.rightMate_app_unit (𝟙_ C))
  | succ n ih => exact hθ.rightMate_app_tensor_rightDual hX ih

variable [Preadditive C] [MonoidalPreadditive C]

omit [BraidedCategory C] in
/-- **Closure under retracts of finite direct sums.** Let the identity of `X` be a finite sum
of morphisms that factor through objects `T j`. If a natural automorphism `θ` of the identity
functor commutes with duality on every `T j`, it commutes with duality on `X`. -/
theorem rightAdjointMate_app_of_sum_comp_eq_id (θ : 𝟭 C ≅ 𝟭 C) {X : C} {J : Type*}
    [Fintype J] (T : J → C) (i : ∀ j, X ⟶ T j) (p : ∀ j, T j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X)
    (hT : ∀ j, rightAdjointMate (θ.hom.app (T j)) = θ.hom.app ((T j)ᘁ : C)) :
    rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C) := by
  have hid : 𝟙 (Xᘁ : C) = ∑ j, rightAdjointMate (p j) ≫ rightAdjointMate (i j) := by
    rw [← rightAdjointMate_id, ← h, rightAdjointMate_sum]
    exact Finset.sum_congr rfl fun j _ => comp_rightAdjointMate
  have key : ∀ j, rightAdjointMate (i j) ≫ rightAdjointMate (θ.hom.app X) =
      rightAdjointMate (i j) ≫ θ.hom.app (Xᘁ : C) := by
    intro j
    have h1 := θ.hom.naturality (i j)
    have h2 := θ.hom.naturality (rightAdjointMate (i j))
    dsimp only [Functor.id_obj, Functor.id_map] at h1 h2
    rw [← comp_rightAdjointMate, ← h1, comp_rightAdjointMate, hT j, h2]
  calc rightAdjointMate (θ.hom.app X) = 𝟙 (Xᘁ : C) ≫ rightAdjointMate (θ.hom.app X) :=
        (Category.id_comp _).symm
    _ = 𝟙 (Xᘁ : C) ≫ θ.hom.app (Xᘁ : C) := by
        rw [hid]
        simp only [Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_congr rfl fun j _ => congrArg _ (key j)
    _ = _ := Category.id_comp _

/-- **A twist that commutes with duality on a generator is a ribbon structure.** Let `θ` be a
twist of a preadditive braided monoidal category with duals, with additive tensor product, and
let `V` be an object with `(θ_V)^* = θ_{V^*}`. If the identity of every object is a finite sum
of morphisms that factor through tensor powers of `V`, then `θ` is a ribbon structure. -/
theorem IsTwist.isRibbon_of_tensorPow (hθ : IsTwist θ) (V : C)
    (hV : rightAdjointMate (θ.hom.app V) = θ.hom.app (Vᘁ : C))
    (hgen : ∀ X : C, ∃ (J : Type) (_ : Fintype J) (a : J → ℕ)
      (i : ∀ j, X ⟶ BraidRep.tensorPow V (a j)) (p : ∀ j, BraidRep.tensorPow V (a j) ⟶ X),
      ∑ j, i j ≫ p j = 𝟙 X) : IsRibbon θ := by
  refine ⟨hθ, fun X => ?_⟩
  obtain ⟨J, _, a, i, p, h⟩ := hgen X
  exact rightAdjointMate_app_of_sum_comp_eq_id θ _ i p h fun j =>
    hθ.rightAdjointMate_app_tensorPow hV (a j)

end TensorCat
