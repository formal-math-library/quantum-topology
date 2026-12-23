/-
The relative product of two monoidal bimodules exists.
-/
import Canon.Lemmas.TensorCat.CentralProduct.Central
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence

/-!
# Existence of the relative product of monoidal bimodules

* `TensorCat.CentralBimodule.exists_relativeProduct`: monoidal bimodules `P` and `Q`, whose carriers
  are finite monoidal categories, over a finite braided category `B` with duals have a relative
  product `P ⊠_B Q`, and its carrier is a finite monoidal category.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory ComparisonTheorems.MonoidalBimodule

universe w v u

attribute [local instance] endofunctorMonoidalCategory sectLUnitMonoidal sectRUnitMonoidal
  leftAction rightAction

section Actions

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] (P : CentralBimodule.{w, v, u} k A B)
  [IsFiniteMonoidal k P.carrier]

/-- The right action on a finite monoidal bimodule is right exact and linear in each variable. -/
theorem isRightExactBilinear_curriedAction_right :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction B P.carrier) :=
  have hP := IsFiniteMonoidal.tensor_bilinear (k := k) (C := P.carrier)
  ⟨fun _ => hP.2 _, fun x => P.isRightExactLinear_right.comp (hP.1 x)⟩

/-- The left action on a finite monoidal bimodule is right exact and linear in each variable. -/
theorem isRightExactBilinear_curriedAction_left :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P.carrier) :=
  have hP := IsFiniteMonoidal.tensor_bilinear (k := k) (C := P.carrier)
  ⟨fun _ => hP.1 _, fun x => P.isRightExactLinear_left.comp (hP.2 x)⟩

end Actions

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {C : Type (max u v)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- **Existence of the relative product.** Monoidal bimodules `P` and `Q` over a finite braided
category `B` with duals, whose carriers are finite monoidal categories, have a relative product
`P ⊠_B Q`, and its carrier is a finite monoidal category. -/
theorem exists_relativeProduct [IsFiniteAbelian k B] (hB : Nonempty (RigidCategory B))
    (P : CentralBimodule.{w, v, max u v} k A B) (Q : CentralBimodule.{w, v, max u v} k B C)
    [IsFiniteMonoidal k P.carrier] [IsFiniteMonoidal k Q.carrier] :
    ∃ R : CentralBimodule.{w, v, max u v} k A C,
      IsFiniteMonoidal k R.carrier ∧ Nonempty (RelativeProduct P Q R) := by
  obtain ⟨R, cR, pR, lR, T, hR, hT, hgen⟩ := exists_isRelativeDeligneProduct (k := k) hB
    P.isRightExactBilinear_curriedAction_right Q.isRightExactBilinear_curriedAction_left
  obtain ⟨aR, haR⟩ := hR.abelian
  subst haR
  let d := productMonoidalData hT hgen
  let := d.monoidalCategory
  let := d.monoidal
  have hd : IsRightExactBilinear k (curriedTensor R) :=
    isRightExactBilinear_productTensorData hT hgen
  have := TensorCat.monoidalPreadditive_of_isRightExactBilinear k R hd
  have := TensorCat.monoidalLinear_of_isRightExactBilinear k R hd
  let E : LinearMonoidalCat.{w, v, max u v} k := { carrier := R }
  have S : IsMonoidalProduct (E := E) T :=
    { isUniversal := hT
      exists_epi := hgen
      tensor_bilinear := hd
      balancing_left := fun b x y Y => productTensorData_balancing hT hgen b x y Y
      balancing_right := fun X b x y => productTensorData_balancing' hT hgen X b x y }
  exact ⟨S.toCentralBimodule, { toIsFiniteAbelian := hR, tensor_bilinear := hd },
    ⟨S.relativeProduct⟩⟩

end TensorCat.CentralBimodule
