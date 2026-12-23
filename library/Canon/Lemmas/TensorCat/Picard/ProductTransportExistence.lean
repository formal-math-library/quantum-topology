/-
Products of module categories over a braided fusion category exist.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.Picard.ProductTransportPure

/-!
# Products of module categories exist

The composite of two induced bimodule categories, with its left action alone, is a product of
module categories: the right lineator is the one that the balancing and the left lineator give.

* `TensorCat.SemisimpleModuleCat.exists_product`: any two module categories have a product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

namespace SemisimpleModuleCat

section Lineator

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P : SemisimpleModuleCat k C} (c : PreComposite M N P)

/-- The right lineator of a product, `m ⊠ (x ⊙ₗ n) ≅ x ⊙ₗ (m ⊠ n)`. -/
def rightLineatorIso (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    ((pureFunctor c).obj m).obj (x ⊙ₗ n) ≅ x ⊙ₗ ((pureFunctor c).obj m).obj n :=
  (balIso c m x n).symm ≪≫ linIso c x m n

/-- The right lineator is natural in the acting object. -/
theorem rightLineatorIso_naturality_middle (m : M.carrier) {x y : C.carrier} (g : x ⟶ y)
    (n : N.carrier) :
    ((pureFunctor c).obj m).map (g ⊵ₗ n) ≫ (rightLineatorIso c m y n).hom =
      (rightLineatorIso c m x n).hom ≫ g ⊵ₗ ((pureFunctor c).obj m).obj n := by
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (balIso c m x n).hom, ← balIso_naturality_middle_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, linIso_naturality_middle]

/-- The right lineator is natural in the second factor. -/
theorem rightLineatorIso_naturality_right (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n')
    (x : C.carrier) :
    ((pureFunctor c).obj m).map (x ⊴ₗ h) ≫ (rightLineatorIso c m x n').hom =
      (rightLineatorIso c m x n).hom ≫ x ⊴ₗ ((pureFunctor c).obj m).map h := by
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (balIso c m x n).hom, ← balIso_naturality_right_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, linIso_naturality_right]

/-- The right lineator is natural in the first factor. -/
theorem rightLineatorIso_naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier)
    (x : C.carrier) :
    ((pureFunctor c).map f).app (x ⊙ₗ n) ≫ (rightLineatorIso c m' x n).hom =
      (rightLineatorIso c m x n).hom ≫ x ⊴ₗ ((pureFunctor c).map f).app n := by
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (balIso c m x n).hom, ← balIso_naturality_left_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, linIso_naturality_left]

/-- The right lineator and the associator of the braided right action. -/
theorem rightLineatorIso_assoc (m : M.carrier) (n : N.carrier) (x y : C.carrier) :
    (rightLineatorIso c m (x ⊗ y) n).hom ≫ (β_ x y).hom ⊵ₗ ((pureFunctor c).obj m).obj n ≫
        (αₗ y x (((pureFunctor c).obj m).obj n)).hom =
      ((pureFunctor c).obj m).map ((β_ x y).hom ⊵ₗ n ≫ (αₗ y x n).hom) ≫
        (rightLineatorIso c m y (x ⊙ₗ n)).hom ≫ y ⊴ₗ (rightLineatorIso c m x n).hom := by
  have h : (rightLineatorIso c m y (x ⊙ₗ n)).hom ≫ y ⊴ₗ (rightLineatorIso c m x n).hom =
      (straightIso c m y x n).inv ≫ (linIso c y (x ⊙ₗ m) n).hom ≫
        y ⊴ₗ (linIso c x m n).hom := by
    simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% linIso_balIso_inv, balIso_pentagon_inv_assoc,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  rw [h]
  simp only [rightLineatorIso, straightIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.app_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc ((pureFunctor c).obj m) (αₗ y x n).hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← linIso_naturality_middle_assoc,
    ← linIso_assoc, ← cancel_epi (balIso c m (x ⊗ y) n).hom, Iso.hom_inv_id_assoc,
    ← balIso_naturality_middle_assoc, Iso.hom_inv_id_assoc]

/-- The right lineator and the unitor. -/
theorem rightLineatorIso_unit (m : M.carrier) (n : N.carrier) :
    (rightLineatorIso c m (𝟙_ C.carrier) n).hom ≫ (λₗ (((pureFunctor c).obj m).obj n)).hom =
      ((pureFunctor c).obj m).map (λₗ n).hom := by
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, linIso_unit]
  rw [Iso.inv_comp_eq, balIso_unit]

/-- The two lineators commute up to the braiding. -/
theorem linIso_rightLineatorIso (a : C.carrier) (m : M.carrier) (n : N.carrier) (x : C.carrier) :
    (linIso c a m (x ⊙ₗ n)).hom ≫ a ⊴ₗ (rightLineatorIso c m x n).hom =
      (rightLineatorIso c (a ⊙ₗ m) x n).hom ≫ x ⊴ₗ (linIso c a m n).hom ≫
        (braidAction a x (((pureFunctor c).obj m).obj n)).inv := by
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% linIso_balIso_inv, cancel_epi,
    ← cancel_mono (braidAction a x (((pureFunctor c).obj m).obj n)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [linIso_braidAction, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

/-- The right lineator commutes with the balancing. -/
theorem balIso_rightLineatorIso (m : M.carrier) (y : C.carrier) (n : N.carrier) (x : C.carrier) :
    (balIso c m y (x ⊙ₗ n)).hom ≫ ((pureFunctor c).obj m).map
          (((αₗ y x n).inv ≫ (β_ y x).hom ⊵ₗ n) ≫ (αₗ x y n).hom) ≫
        (rightLineatorIso c m x (y ⊙ₗ n)).hom =
      (rightLineatorIso c (y ⊙ₗ m) x n).hom ≫ x ⊴ₗ (balIso c m y n).hom := by
  rw [Category.assoc (αₗ y x n).inv, ← braidAction_hom]
  simp only [rightLineatorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [linIso_balIso, ← cancel_epi (balIso c (y ⊙ₗ m) x n).hom, balIso_pentagon_assoc,
    ← straightIso_braidAction_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Iso.hom_inv_id_assoc]
  have h : (straightIso c m x y n).hom = ((pureFunctor c).map (braidAction x y m).hom).app n ≫
      (balIso c (x ⊙ₗ m) y n).hom ≫ (balIso c m x (y ⊙ₗ n)).hom := by
    rw [balIso_pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  simp [h]

end Lineator

section Existence

/-- **Two module categories over a braided fusion category have a product.** -/
theorem exists_product {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (M N : SemisimpleModuleCat k C) :
    ∃ P : SemisimpleModuleCat k C, Nonempty (Product M N P) := by
  obtain ⟨P₀, ⟨c₀⟩⟩ := FinBimodCat.exists_composite M.toBimod N.toBimod
  have : IsFiniteAbelian k M.toBimod.carrier := M.isFiniteAbelian
  have : IsFiniteAbelian k N.toBimod.carrier := N.isFiniteAbelian
  have : IsFiniteAbelian k P₀.carrier := P₀.isFiniteAbelian
  have : IsSemisimple M.toBimod.carrier := M.isSemisimple
  have : IsSemisimple N.toBimod.carrier := N.isSemisimple
  let P : SemisimpleModuleCat k C :=
    { carrier := P₀.carrier
      isFiniteAbelian := P₀.isFiniteAbelian
      isSemisimple := IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, w, w + 1}
        M.toBimod.rightAction_bilinear N.toBimod.leftAction_bilinear c₀.isRelativeDeligneProduct
      leftAction_bilinear := P₀.leftAction_bilinear }
  let q : PreComposite M N P :=
    { functor := c₀.functor
      leftLinear := c₀.leftLinear
      lineator_natural := c₀.isBimoduleBalanced.1
      lineator_balancing := c₀.isBimoduleBalanced.2.2.2.1 }
  let r : ∀ m : M.toBimod.carrier,
      (q.functor.functor.obj m).RightLinear C.carrier := fun m =>
    rightLinearOfLineator (q.functor.functor.obj m) (fun n x => rightLineatorIso q m x n)
      (fun n _ _ g => rightLineatorIso_naturality_middle q m g n)
      (fun g x => rightLineatorIso_naturality_right q m g x)
      (fun n x y => rightLineatorIso_assoc q m n x y)
      (fun n => rightLineatorIso_unit q m n)
  exact ⟨P, ⟨⟨{ functor := q.functor
                isRelativeDeligneProduct := c₀.isRelativeDeligneProduct
                leftLinear := q.leftLinear
                rightLinear := r
                isBimoduleBalanced := ⟨q.lineator_natural,
                  fun f n x => rightLineatorIso_naturality_left q f n x,
                  fun a m n x => linIso_rightLineatorIso q a m n x,
                  q.lineator_balancing,
                  fun m y n x => balIso_rightLineatorIso q m y n x⟩ },
      fun _ _ _ => rfl⟩⟩⟩

end Existence

end SemisimpleModuleCat

end TensorCat

end
