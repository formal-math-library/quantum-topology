/-
The pure objects of a product of module categories over a braided category.
-/
import Canon.Lemmas.TensorCat.AlphaInduction
import Canon.TensorCat.Picard.ModuleCat

/-!
# The objects `m ⊠ n` of a product of module categories

The axioms of a composite of induced bimodule categories, written with the actions and braidings
of the module categories: the balancing `(x ⊙ₗ m) ⊠ n ≅ m ⊠ (x ⊙ₗ n)`, the lineator
`(x ⊙ₗ m) ⊠ n ≅ x ⊙ₗ (m ⊠ n)` and the two acting objects moved across at once. They only use
the part of a composite that does not mention the right lineators, `PreComposite`.

* `TensorCat.SemisimpleModuleCat.PreComposite`: a composite without right lineators.
* `TensorCat.SemisimpleModuleCat.pureFunctor`, `balIso`, `linIso`, `straightIso`.
* `TensorCat.SemisimpleModuleCat.balIso_pentagon`, `linIso_balIso` and their inverse forms
  `balIso_pentagon_inv`, `linIso_balIso_inv`: how they fit together.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P : SemisimpleModuleCat k C}

set_option linter.checkUnivs false in
/-- A balanced functor out of two module categories that commutes with the left action: what a
composite of the induced bimodule categories has besides universality and right lineators. -/
structure PreComposite (M N P : SemisimpleModuleCat k C) where
  /-- The balanced functor. -/
  functor : BalancedFunctor k C.carrier M.toBimod.carrier N.toBimod.carrier P.toBimod.carrier
  /-- It commutes with the left action in the first variable. -/
  leftLinear : ∀ n : N.toBimod.carrier, (functor.functor.flip.obj n).LeftLinear C.carrier
  /-- The lineators are natural in the second variable. -/
  lineator_natural : letI := leftLinear
    ∀ (a : C.carrier) (m : M.toBimod.carrier) {n n' : N.toBimod.carrier} (g : n ⟶ n'),
      (functor.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (functor.functor.flip.obj n') a m =
        δₗ (functor.functor.flip.obj n) a m ≫ a ⊴ₗ (functor.functor.obj m).map g
  /-- The lineators commute with the balancing. -/
  lineator_balancing : letI := leftLinear
    ∀ (a : C.carrier) (m : M.toBimod.carrier) (β : C.carrier) (n : N.toBimod.carrier),
      (functor.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (functor.functor.flip.obj (β ⊙ₗ n)) a m =
        (functor.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (functor.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (functor.balancing m β n).hom

/-- A composite, without universality and right lineators. -/
abbrev _root_.TensorCat.FinBimodCat.Composite.pre (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod) :
    PreComposite M N P where
  functor := c.functor
  leftLinear := c.leftLinear
  lineator_natural := c.isBimoduleBalanced.1
  lineator_balancing := c.isBimoduleBalanced.2.2.2.1

variable (c : PreComposite M N P)

/-- The functor `(m, n) ↦ m ⊠ n`, on the module categories. -/
def pureFunctor : M.carrier ⥤ N.carrier ⥤ P.carrier :=
  c.functor.functor

/-- `- ⊠ n` is linear for an object `n` of the module category. -/
local instance (n : N.carrier) : (c.functor.functor.flip.obj n).LeftLinear C.carrier :=
  c.leftLinear n

/-- The balancing, on the module categories. -/
def balIso (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    ((pureFunctor c).obj (x ⊙ₗ m)).obj n ≅ ((pureFunctor c).obj m).obj (x ⊙ₗ n) :=
  c.functor.balancing m x n

/-- The left lineator, on the module categories. -/
def linIso (x : C.carrier) (m : M.carrier) (n : N.carrier) :
    ((pureFunctor c).obj (x ⊙ₗ m)).obj n ≅ x ⊙ₗ ((pureFunctor c).obj m).obj n :=
  (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) x m).symm

/-- Two acting objects moved across at once. -/
def straightIso (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    ((pureFunctor c).obj (x ⊙ₗ y ⊙ₗ m)).obj n ≅ ((pureFunctor c).obj m).obj (x ⊙ₗ y ⊙ₗ n) :=
  ((pureFunctor c).mapIso (αₗ x y m).symm).app n ≪≫ balIso c m (x ⊗ y) n ≪≫
    ((pureFunctor c).obj m).mapIso (αₗ x y n)

/-- The balancing is natural in the first factor. -/
@[reassoc]
theorem balIso_naturality_left {m m' : M.carrier} (f : m ⟶ m') (x : C.carrier) (n : N.carrier) :
    ((pureFunctor c).map (x ⊴ₗ f)).app n ≫ (balIso c m' x n).hom =
      (balIso c m x n).hom ≫ ((pureFunctor c).map f).app (x ⊙ₗ n) := by
  have h := c.functor.balancing_naturality (m := m) (m' := m') f (𝟙 x) (𝟙 n)
  change ((pureFunctor c).map (x ⊴ₗ f ≫ 𝟙 x ⊵ₗ m')).app n ≫
      ((pureFunctor c).obj (x ⊙ₗ m')).map (𝟙 n) ≫ (balIso c m' x n).hom =
    (balIso c m x n).hom ≫ ((pureFunctor c).map f).app (x ⊙ₗ n) ≫
      ((pureFunctor c).obj m').map (𝟙 x ⊙ₗₘ 𝟙 n) at h
  simpa using h

/-- The balancing is natural in the acting object. -/
@[reassoc]
theorem balIso_naturality_middle (m : M.carrier) {x y : C.carrier} (g : x ⟶ y) (n : N.carrier) :
    ((pureFunctor c).map (g ⊵ₗ m)).app n ≫ (balIso c m y n).hom =
      (balIso c m x n).hom ≫ ((pureFunctor c).obj m).map (g ⊵ₗ n) := by
  have h := c.functor.balancing_naturality (m := m) (m' := m) (𝟙 m) g (𝟙 n)
  change ((pureFunctor c).map (x ⊴ₗ 𝟙 m ≫ g ⊵ₗ m)).app n ≫
      ((pureFunctor c).obj (y ⊙ₗ m)).map (𝟙 n) ≫ (balIso c m y n).hom =
    (balIso c m x n).hom ≫ ((pureFunctor c).map (𝟙 m)).app (x ⊙ₗ n) ≫
      ((pureFunctor c).obj m).map (g ⊙ₗₘ 𝟙 n) at h
  simpa using h

/-- The balancing is natural in the second factor. -/
@[reassoc]
theorem balIso_naturality_right (m : M.carrier) (x : C.carrier) {n n' : N.carrier} (h : n ⟶ n') :
    ((pureFunctor c).obj (x ⊙ₗ m)).map h ≫ (balIso c m x n').hom =
      (balIso c m x n).hom ≫ ((pureFunctor c).obj m).map (x ⊴ₗ h) := by
  have e := c.functor.balancing_naturality (m := m) (m' := m) (𝟙 m) (𝟙 x) h
  change ((pureFunctor c).map (x ⊴ₗ 𝟙 m ≫ 𝟙 x ⊵ₗ m)).app n ≫
      ((pureFunctor c).obj (x ⊙ₗ m)).map h ≫ (balIso c m x n').hom =
    (balIso c m x n).hom ≫ ((pureFunctor c).map (𝟙 m)).app (x ⊙ₗ n) ≫
      ((pureFunctor c).obj m).map (𝟙 x ⊙ₗₘ h) at e
  simpa using e

/-- The lineator is natural in the first factor. -/
@[reassoc]
theorem linIso_naturality_left (x : C.carrier) {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) :
    ((pureFunctor c).map (x ⊴ₗ f)).app n ≫ (linIso c x m' n).hom =
      (linIso c x m n).hom ≫ x ⊴ₗ ((pureFunctor c).map f).app n :=
  δₗ_naturality_right (c.functor.functor.flip.obj n) x f

/-- The lineator is natural in the acting object. -/
@[reassoc]
theorem linIso_naturality_middle {x y : C.carrier} (g : x ⟶ y) (m : M.carrier) (n : N.carrier) :
    ((pureFunctor c).map (g ⊵ₗ m)).app n ≫ (linIso c y m n).hom =
      (linIso c x m n).hom ≫ g ⊵ₗ ((pureFunctor c).obj m).obj n :=
  δₗ_naturality_left (c.functor.functor.flip.obj n) g m

/-- The lineator is natural in the second factor. -/
@[reassoc]
theorem linIso_naturality_right (x : C.carrier) (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n') :
    ((pureFunctor c).obj (x ⊙ₗ m)).map h ≫ (linIso c x m n').hom =
      (linIso c x m n).hom ≫ x ⊴ₗ ((pureFunctor c).obj m).map h :=
  c.lineator_natural x m h

/-- The lineator and the associator of the actions. -/
theorem linIso_assoc (x y : C.carrier) (m : M.carrier) (n : N.carrier) :
    (linIso c (x ⊗ y) m n).hom ≫ (αₗ x y (((pureFunctor c).obj m).obj n)).hom =
      ((pureFunctor c).map (αₗ x y m).hom).app n ≫ (linIso c x (y ⊙ₗ m) n).hom ≫
        x ⊴ₗ (linIso c y m n).hom :=
  δₗ_associativity (c.functor.functor.flip.obj n) x y m

/-- The lineator and the unitor of the actions. -/
theorem linIso_unit (m : M.carrier) (n : N.carrier) :
    (linIso c (𝟙_ C.carrier) m n).hom ≫ (λₗ (((pureFunctor c).obj m).obj n)).hom =
      ((pureFunctor c).map (λₗ m).hom).app n :=
  δₗ_unitality_hom (c.functor.functor.flip.obj n) m

/-- The lineators of two objects exchanged by the braiding. -/
@[reassoc]
theorem linIso_braidAction (x y : C.carrier) (m : M.carrier) (n : N.carrier) :
    (linIso c x (y ⊙ₗ m) n).hom ≫ x ⊴ₗ (linIso c y m n).hom ≫
        (braidAction x y (((pureFunctor c).obj m).obj n)).hom =
      ((pureFunctor c).map (braidAction x y m).hom).app n ≫
        (linIso c y (x ⊙ₗ m) n).hom ≫ y ⊴ₗ (linIso c x m n).hom := by
  rw [braidAction_hom, braidAction_hom, Functor.map_comp, Functor.map_comp,
    ← cancel_epi (((pureFunctor c).map (αₗ x y m).hom).app n), ← reassoc_of% linIso_assoc]
  simp only [Iso.hom_inv_id_assoc, NatTrans.comp_app, Category.assoc]
  rw [← linIso_naturality_middle_assoc, linIso_assoc]
  simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- The balancing and the unitors. -/
theorem balIso_unit (m : M.carrier) (n : N.carrier) :
    (balIso c m (𝟙_ C.carrier) n).hom ≫ ((pureFunctor c).obj m).map (λₗ n).hom =
      ((pureFunctor c).map (λₗ m).hom).app n :=
  c.functor.triangle m n

/-- Two balancings are one, after the braiding. -/
@[reassoc]
theorem balIso_pentagon (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    (balIso c (x ⊙ₗ m) y n).hom ≫ (balIso c m x (y ⊙ₗ n)).hom =
      ((pureFunctor c).map (braidAction x y m).inv).app n ≫ (straightIso c m x y n).hom := by
  have h := c.functor.pentagon m x y n
  change ((pureFunctor c).map ((β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom)).app n ≫
      (balIso c (x ⊙ₗ m) y n).hom ≫ (balIso c m x (y ⊙ₗ n)).hom =
    (balIso c m (x ⊗ y) n).hom ≫ ((pureFunctor c).obj m).map (αₗ x y n).hom at h
  simp only [straightIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← h, braidAction_inv, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  simp

/-- Moving two objects across commutes with their braiding. -/
@[reassoc]
theorem straightIso_braidAction (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    ((pureFunctor c).map (braidAction x y m).hom).app n ≫ (straightIso c m y x n).hom =
      (straightIso c m x y n).hom ≫ ((pureFunctor c).obj m).map (braidAction x y n).hom := by
  simp only [straightIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    braidAction_hom, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← NatTrans.comp_app_assoc ((pureFunctor c).map (αₗ y x m).hom), ← Functor.map_comp]
  rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    balIso_naturality_middle_assoc, ← Functor.map_comp_assoc _ (αₗ x y n).hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The lineator and the balancing. -/
@[reassoc]
theorem linIso_balIso (a : C.carrier) (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    (linIso c a (x ⊙ₗ m) n).hom ≫ a ⊴ₗ (balIso c m x n).hom =
      ((pureFunctor c).map (braidAction a x m).hom).app n ≫ (balIso c (a ⊙ₗ m) x n).hom ≫
        (linIso c a m (x ⊙ₗ n)).hom := by
  have h := c.lineator_balancing a m x n
  change (balIso c (a ⊙ₗ m) x n).hom ≫ (linIso c a m (x ⊙ₗ n)).hom =
    ((pureFunctor c).map (braidAction a x m).inv).app n ≫ (linIso c a (x ⊙ₗ m) n).hom ≫
      a ⊴ₗ (balIso c m x n).hom at h
  rw [h, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
  simp

/-- Two objects moved back across, one at a time. -/
@[reassoc]
theorem balIso_pentagon_inv (m : M.carrier) (x y : C.carrier) (n : N.carrier) :
    (balIso c m x (y ⊙ₗ n)).inv ≫ (balIso c (x ⊙ₗ m) y n).inv =
      (straightIso c m x y n).inv ≫ ((pureFunctor c).map (braidAction x y m).hom).app n := by
  rw [← cancel_epi ((balIso c (x ⊙ₗ m) y n).hom ≫ (balIso c m x (y ⊙ₗ n)).hom)]
  conv_rhs => rw [Category.assoc, balIso_pentagon_assoc, Iso.hom_inv_id_assoc,
    ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id]
  simp

/-- The left lineator passes the inverse balancing. -/
theorem linIso_balIso_inv (a : C.carrier) (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    (linIso c a m (x ⊙ₗ n)).hom ≫ a ⊴ₗ (balIso c m x n).inv =
      (balIso c (a ⊙ₗ m) x n).inv ≫ ((pureFunctor c).map (braidAction a x m).inv).app n ≫
        (linIso c a (x ⊙ₗ m) n).hom := by
  rw [← cancel_mono (a ⊴ₗ (balIso c m x n).hom)]
  simp only [Category.assoc, linIso_balIso]
  rw [← NatTrans.comp_app_assoc ((pureFunctor c).map (braidAction a x m).inv),
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  simp [← MonoidalLeftAction.actionHomRight_comp]

end SemisimpleModuleCat

end TensorCat

end
