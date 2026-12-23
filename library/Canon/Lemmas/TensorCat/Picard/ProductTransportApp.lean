/-
The transport of a product on the pure objects.
-/
import Canon.Lemmas.TensorCat.Picard.AlphaFunctors
import Canon.Lemmas.TensorCat.Picard.MonodromyTwist
import Canon.Lemmas.TensorCat.Picard.ProductTransportPure

/-!
# Transports on the objects `m ⊠ n` of a product

For transports of `L` on `M` and of `L'` on `N` the objects `(x ⊙ₗ m) ⊠ n` and
`(L (L' x) ⊙ₗ m) ⊠ n` are isomorphic: move `x` to `n`, transport it, move it back and transport
it again. These isomorphisms commute with the balancing and the lineators; on a tensor product
they compose as `L' ⋙ monodromyTwist ⋙ L` does.

* `TensorCat.SemisimpleModuleCat.pureθ`: the isomorphisms.
* `TensorCat.SemisimpleModuleCat.pureθ_balIso`, `linIso_pureθ`, `pureθ_tensor`, `pureθ_unit`:
  their compatibilities.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

section Transport

variable {M : SemisimpleModuleCat k C} {L : C.carrier ⥤ C.carrier} [L.LaxMonoidal]

/-- On `a ⊙ₗ m` a transport is that at `m`, between two exchanges of the acting objects. -/
@[reassoc]
theorem TransportIso.θ_braidAction (e : M.TransportIso L) (x a : C.carrier) (m : M.carrier) :
    (e.θ x (a ⊙ₗ m)).hom =
      (braidAction a x m).inv ≫ a ⊴ₗ (e.θ x m).hom ≫ (braidAction (L.obj x) a m).inv := by
  rw [e.θ_action, braidAction_inv, braidAction_inv]
  simp only [Category.assoc]

end Transport

variable {M N P : SemisimpleModuleCat k C} (c : PreComposite M N P)
  {L L' : C.carrier ⥤ C.carrier} [L.LaxMonoidal] [L'.LaxMonoidal] (eM : M.TransportIso L)
  (eN : N.TransportIso L')

/-- The transport on `(x ⊙ₗ m) ⊠ n`. -/
def pureθ (x : C.carrier) (m : M.carrier) (n : N.carrier) :
    ((pureFunctor c).obj (x ⊙ₗ m)).obj n ≅
      ((pureFunctor c).obj (L.obj (L'.obj x) ⊙ₗ m)).obj n :=
  balIso c m x n ≪≫ ((pureFunctor c).obj m).mapIso (eN.θ x n) ≪≫
    (balIso c m (L'.obj x) n).symm ≪≫ ((pureFunctor c).mapIso (eM.θ (L'.obj x) m)).app n

/-- The transport on the pure objects, unfolded. -/
theorem pureθ_hom (x : C.carrier) (m : M.carrier) (n : N.carrier) :
    (pureθ c eM eN x m n).hom = (balIso c m x n).hom ≫
      ((pureFunctor c).obj m).map (eN.θ x n).hom ≫ (balIso c m (L'.obj x) n).inv ≫
        ((pureFunctor c).map (eM.θ (L'.obj x) m).hom).app n :=
  rfl

/-- Naturality of the inverse balancing in the first factor. -/
@[reassoc]
theorem balIso_inv_naturality_left {m m' : M.carrier} (f : m ⟶ m') (x : C.carrier)
    (n : N.carrier) :
    ((pureFunctor c).map f).app (x ⊙ₗ n) ≫ (balIso c m' x n).inv =
      (balIso c m x n).inv ≫ ((pureFunctor c).map (x ⊴ₗ f)).app n := by
  rw [Iso.comp_inv_eq, Category.assoc, balIso_naturality_left, Iso.inv_hom_id_assoc]

/-- Naturality of the inverse balancing in the acting object. -/
@[reassoc]
theorem balIso_inv_naturality_middle (m : M.carrier) {x y : C.carrier} (g : x ⟶ y)
    (n : N.carrier) :
    ((pureFunctor c).obj m).map (g ⊵ₗ n) ≫ (balIso c m y n).inv =
      (balIso c m x n).inv ≫ ((pureFunctor c).map (g ⊵ₗ m)).app n := by
  rw [Iso.comp_inv_eq, Category.assoc, balIso_naturality_middle, Iso.inv_hom_id_assoc]

/-- Naturality of the inverse balancing in the second factor. -/
@[reassoc]
theorem balIso_inv_naturality_right (m : M.carrier) (x : C.carrier) {n n' : N.carrier}
    (h : n ⟶ n') :
    ((pureFunctor c).obj m).map (x ⊴ₗ h) ≫ (balIso c m x n').inv =
      (balIso c m x n).inv ≫ ((pureFunctor c).obj (x ⊙ₗ m)).map h := by
  rw [Iso.comp_inv_eq, Category.assoc, balIso_naturality_right, Iso.inv_hom_id_assoc]

/-- The transport on the pure objects is natural in the first factor. -/
@[reassoc]
theorem pureθ_naturality_left (x : C.carrier) {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) :
    ((pureFunctor c).map (x ⊴ₗ f)).app n ≫ (pureθ c eM eN x m' n).hom =
      (pureθ c eM eN x m n).hom ≫ ((pureFunctor c).map (L.obj (L'.obj x) ⊴ₗ f)).app n := by
  rw [pureθ_hom, pureθ_hom, balIso_naturality_left_assoc, ← NatTrans.naturality_assoc,
    balIso_inv_naturality_left_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    eM.θ_naturality_right]
  simp

/-- The transport on the pure objects is natural in the second factor. -/
@[reassoc]
theorem pureθ_naturality_right (x : C.carrier) (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n') :
    ((pureFunctor c).obj (x ⊙ₗ m)).map h ≫ (pureθ c eM eN x m n').hom =
      (pureθ c eM eN x m n).hom ≫ ((pureFunctor c).obj (L.obj (L'.obj x) ⊙ₗ m)).map h := by
  rw [pureθ_hom, pureθ_hom, balIso_naturality_right_assoc, ← Functor.map_comp_assoc,
    eN.θ_naturality_right, Functor.map_comp_assoc, balIso_inv_naturality_right_assoc,
    NatTrans.naturality]
  simp

/-- The transport on the pure objects is natural in the acting object. -/
@[reassoc]
theorem pureθ_naturality_middle {x y : C.carrier} (g : x ⟶ y) (m : M.carrier) (n : N.carrier) :
    ((pureFunctor c).map (g ⊵ₗ m)).app n ≫ (pureθ c eM eN y m n).hom =
      (pureθ c eM eN x m n).hom ≫
        ((pureFunctor c).map (L.map (L'.map g) ⊵ₗ m)).app n := by
  rw [pureθ_hom, pureθ_hom, balIso_naturality_middle_assoc, ← Functor.map_comp_assoc,
    eN.θ_naturality_left, Functor.map_comp_assoc, balIso_inv_naturality_middle_assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, eM.θ_naturality_left]
  simp

/-- The balancing of a balanced object. -/
@[reassoc]
theorem balIso_eq_straightIso (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    (balIso c (y ⊙ₗ m) x n).hom =
      (straightIso c m x y n).hom ≫ ((pureFunctor c).obj m).map (braidAction y x n).inv ≫
        (balIso c m y (x ⊙ₗ n)).inv := by
  rw [← cancel_mono (balIso c m y (x ⊙ₗ n)).hom, balIso_pentagon]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (((pureFunctor c).map (braidAction y x m).hom).app n),
    straightIso_braidAction_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp]
  simp

/-- The balancing after two objects have been moved back. -/
theorem straightIso_inv_balIso (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    (straightIso c m x y n).inv ≫ (balIso c (y ⊙ₗ m) x n).hom =
      ((pureFunctor c).obj m).map (braidAction y x n).inv ≫
        (balIso c m y (x ⊙ₗ n)).inv := by
  rw [balIso_eq_straightIso, Iso.inv_hom_id_assoc]

/-- **The transport on the pure objects commutes with the balancing.** -/
theorem pureθ_balIso (x a : C.carrier) (m : M.carrier) (n : N.carrier) :
    (pureθ c eM eN x (a ⊙ₗ m) n).hom ≫
        ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) a m).hom).app n ≫
          (balIso c (L.obj (L'.obj x) ⊙ₗ m) a n).hom =
      ((pureFunctor c).map (braidAction x a m).hom).app n ≫ (balIso c (x ⊙ₗ m) a n).hom ≫
        (pureθ c eM eN x m (a ⊙ₗ n)).hom := by
  have h₁ : ((pureFunctor c).map (braidAction x a m).hom).app n ≫
      (balIso c (x ⊙ₗ m) a n).hom ≫ (balIso c m x (a ⊙ₗ n)).hom = (straightIso c m x a n).hom := by
    rw [balIso_pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  have h₂ : ((pureFunctor c).map (eM.θ (L'.obj x) (a ⊙ₗ m)).hom).app n ≫
      ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) a m).hom).app n ≫
        (balIso c (L.obj (L'.obj x) ⊙ₗ m) a n).hom =
      ((pureFunctor c).map (braidAction a (L'.obj x) m).inv).app n ≫
        (balIso c (L'.obj x ⊙ₗ m) a n).hom ≫
          ((pureFunctor c).map (eM.θ (L'.obj x) m).hom).app (a ⊙ₗ n) := by
    rw [← balIso_naturality_left, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← Functor.map_comp, eM.θ_braidAction]
    simp
  have h₃ : (balIso c (a ⊙ₗ m) (L'.obj x) n).inv ≫
      ((pureFunctor c).map (braidAction a (L'.obj x) m).inv).app n ≫
        (balIso c (L'.obj x ⊙ₗ m) a n).hom =
      (balIso c m a (L'.obj x ⊙ₗ n)).hom ≫
        ((pureFunctor c).obj m).map (braidAction (L'.obj x) a n).inv ≫
          (balIso c m (L'.obj x) (a ⊙ₗ n)).inv := by
    rw [← straightIso_inv_balIso, Iso.inv_comp_eq, balIso_pentagon_assoc, Iso.hom_inv_id_assoc]
  simp only [pureθ_hom, Category.assoc]
  rw [h₂, reassoc_of% h₃, reassoc_of% h₁, balIso_eq_straightIso_assoc, eN.θ_braidAction]
  simp only [Functor.map_comp, Category.assoc]
  rw [← balIso_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]

/-- Left lineators carry the transport on the pure objects to itself. -/
theorem linIso_pureθ (a x : C.carrier) (m : M.carrier) (n : N.carrier) :
    (linIso c a (x ⊙ₗ m) n).hom ≫ a ⊴ₗ (pureθ c eM eN x m n).hom =
      ((pureFunctor c).map (braidAction a x m).hom).app n ≫
        (pureθ c eM eN x (a ⊙ₗ m) n).hom ≫
          ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) a m).hom).app n ≫
            (linIso c a (L.obj (L'.obj x) ⊙ₗ m) n).hom := by
  have h : ((pureFunctor c).map (eM.θ (L'.obj x) (a ⊙ₗ m)).hom).app n ≫
      ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) a m).hom).app n =
      ((pureFunctor c).map (braidAction a (L'.obj x) m).inv).app n ≫
          ((pureFunctor c).map (a ⊴ₗ (eM.θ (L'.obj x) m).hom)).app n := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      eM.θ_braidAction]
    simp
  simp only [pureθ_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [linIso_balIso_assoc, ← linIso_naturality_right_assoc, reassoc_of% linIso_balIso_inv,
    ← linIso_naturality_left, reassoc_of% h]

/-- The transport on `(x ⊙ₗ a ⊙ₗ m) ⊠ n`, followed by an exchange. -/
@[reassoc]
theorem pureθ_braidAction (x a : C.carrier) (m : M.carrier) (n : N.carrier) :
    (pureθ c eM eN x (a ⊙ₗ m) n).hom ≫
        ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) a m).hom).app n =
      (balIso c (a ⊙ₗ m) x n).hom ≫ ((pureFunctor c).obj (a ⊙ₗ m)).map (eN.θ x n).hom ≫
        (balIso c (a ⊙ₗ m) (L'.obj x) n).inv ≫
          ((pureFunctor c).map (braidAction a (L'.obj x) m).inv).app n ≫
            ((pureFunctor c).map (a ⊴ₗ (eM.θ (L'.obj x) m).hom)).app n := by
  simp only [pureθ_hom, Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
  rw [eM.θ_braidAction]
  simp

/-- Two objects moved to the second factor, transported and moved back. -/
theorem balIso_θ_balIso_θ (x y : C.carrier) (m : M.carrier) (n : N.carrier) :
    (balIso c (y ⊙ₗ m) x n).hom ≫ ((pureFunctor c).obj (y ⊙ₗ m)).map (eN.θ x n).hom ≫
        (balIso c (y ⊙ₗ m) (L'.obj x) n).inv ≫
          ((pureFunctor c).map (braidAction y (L'.obj x) m).inv).app n ≫
            (balIso c (L'.obj x ⊙ₗ m) y n).hom ≫
              ((pureFunctor c).obj (L'.obj x ⊙ₗ m)).map (eN.θ y n).hom ≫
                (balIso c (L'.obj x ⊙ₗ m) (L'.obj y) n).inv =
      (straightIso c m x y n).hom ≫
        ((pureFunctor c).obj m).map ((eN.θ x (y ⊙ₗ n)).hom ≫ L'.obj x ⊴ₗ (eN.θ y n).hom) ≫
          (straightIso c m (L'.obj x) (L'.obj y) n).inv ≫
            ((pureFunctor c).map (braidAction (L'.obj x) (L'.obj y) m).hom).app n := by
  have h₁ : (balIso c (y ⊙ₗ m) (L'.obj x) n).inv ≫
      ((pureFunctor c).map (braidAction y (L'.obj x) m).inv).app n ≫
        (balIso c (L'.obj x ⊙ₗ m) y n).hom =
      (balIso c m y (L'.obj x ⊙ₗ n)).hom ≫
        ((pureFunctor c).obj m).map (braidAction (L'.obj x) y n).inv ≫
          (balIso c m (L'.obj x) (y ⊙ₗ n)).inv := by
    rw [← straightIso_inv_balIso, Iso.inv_comp_eq, balIso_pentagon_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₁, balIso_eq_straightIso_assoc, ← balIso_inv_naturality_right_assoc,
    Iso.inv_hom_id_assoc, ← balIso_inv_naturality_right_assoc, balIso_pentagon_inv,
    eN.θ_braidAction x y n]
  simp only [Functor.map_comp, Category.assoc]

/-- **The transport on the pure objects at a tensor product.** -/
theorem pureθ_tensor (x y : C.carrier) (m : M.carrier) (n : N.carrier) :
    (pureθ c eM eN x (y ⊙ₗ m) n).hom ≫
        ((pureFunctor c).map (braidAction (L.obj (L'.obj x)) y m).hom).app n ≫
          (pureθ c eM eN y (L.obj (L'.obj x) ⊙ₗ m) n).hom ≫
            ((pureFunctor c).map (braidAction (L.obj (L'.obj y)) (L.obj (L'.obj x)) m).hom).app n ≫
              ((pureFunctor c).map (αₗ (L.obj (L'.obj x)) (L.obj (L'.obj y)) m).inv).app n ≫
                ((pureFunctor c).map ((μ L (L'.obj x) (L'.obj y) ≫
                  L.map ((β_ (L'.obj y) (L'.obj x)).inv ≫ (β_ (L'.obj x) (L'.obj y)).inv ≫
                    μ L' x y)) ⊵ₗ m)).app n =
      ((pureFunctor c).map (αₗ x y m).inv).app n ≫ (pureθ c eM eN (x ⊗ y) m n).hom := by
  have hθ : (L'.obj y ⊴ₗ (eM.θ (L'.obj x) m).hom) ≫
      (braidAction (L.obj (L'.obj x)) (L'.obj y) m).inv =
      (braidAction (L'.obj y) (L'.obj x) m).hom ≫ (eM.θ (L'.obj x) (L'.obj y ⊙ₗ m)).hom := by
    rw [eM.θ_braidAction, Iso.hom_inv_id_assoc]
  have hM : (braidAction (L'.obj x) (L'.obj y) m).hom ≫
      (braidAction (L'.obj y) (L'.obj x) m).hom =
      (αₗ (L'.obj x) (L'.obj y) m).inv ≫
        ((β_ (L'.obj x) (L'.obj y)).hom ≫ (β_ (L'.obj y) (L'.obj x)).hom) ⊵ₗ m ≫
          (αₗ (L'.obj x) (L'.obj y) m).hom := by
    simp [braidAction_hom]
  rw [pureθ_braidAction_assoc, pureθ_braidAction_assoc, balIso_naturality_left_assoc,
    ← NatTrans.naturality_assoc, balIso_inv_naturality_left_assoc,
    reassoc_of% balIso_θ_balIso_θ]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  rw [reassoc_of% hθ, reassoc_of% hM]
  have hT := eM.θ_tensor (L'.obj x) (L'.obj y) m
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [← reassoc_of% hT, Iso.hom_inv_id_assoc, ← eM.θ_naturality_left]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.hom_inv_actionHomLeft_assoc, pureθ_hom, straightIso, Iso.trans_hom,
    Iso.trans_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.map_comp, NatTrans.comp_app]
  rw [← NatTrans.comp_app_assoc ((pureFunctor c).map (αₗ (L'.obj x) (L'.obj y) m).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, ← balIso_inv_naturality_middle_assoc]
  congr 2
  simp only [← Functor.map_comp_assoc]
  rw [← eN.θ_tensor, Iso.hom_inv_id_assoc]

/-- **The transport on the pure objects at the unit.** -/
theorem pureθ_unit (m : M.carrier) (n : N.carrier) :
    ((pureFunctor c).map (λₗ m).inv).app n ≫ (pureθ c eM eN (𝟙_ C.carrier) m n).hom =
      ((pureFunctor c).map ((λₗ m).inv ≫ (ε L ≫ L.map (ε L')) ⊵ₗ m)).app n := by
  have h : ((pureFunctor c).map (λₗ m).inv).app n ≫ (balIso c m (𝟙_ C.carrier) n).hom =
      ((pureFunctor c).obj m).map (λₗ n).inv := by
    rw [← cancel_mono (((pureFunctor c).obj m).map (λₗ n).hom), Category.assoc, balIso_unit,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
      Iso.inv_hom_id]
    simp
  rw [pureθ_hom, reassoc_of% h, ← Functor.map_comp_assoc, eN.θ_unit, Functor.map_comp_assoc,
    balIso_inv_naturality_middle_assoc]
  have h' : ((pureFunctor c).obj m).map (λₗ n).inv ≫ (balIso c m (𝟙_ C.carrier) n).inv =
      ((pureFunctor c).map (λₗ m).inv).app n := by
    rw [Iso.comp_inv_eq, h]
  rw [reassoc_of% h', ← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp,
    ← Functor.map_comp, eM.θ_naturality_left, ← Category.assoc, eM.θ_unit]
  simp

end SemisimpleModuleCat

end TensorCat

end
