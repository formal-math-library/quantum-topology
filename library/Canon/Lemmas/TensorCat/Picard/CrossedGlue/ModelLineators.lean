/-
The exchange of the components of a model with the objects of the trivial component.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data

/-!
# The exchange isomorphism of a model on a component

On the component of degree `g` of a model of gluing data the two actions of `C` are the same
action of the module category, so composing the lineators gives `q m ⊗ ι b ≅ ι b ⊗ q m`.

* `TensorCat.ModuleGluingData.Model.exchangeIso`: the isomorphism.
* `TensorCat.ModuleGluingData.Model.exchangeIso_tensor`: it is multiplicative in `b`.
* `TensorCat.ModuleGluingData.Model.exchangeIso_action`: its value at `a ⊙ m`.
* `TensorCat.ModuleGluingData.Model.exchangeIso_comparison`: its value on a product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear GradedExtension

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

/-- In a module category seen as a bimodule category through the reversed braiding the right
associator followed by the middle associator is the associator of the action. -/
theorem SemisimpleModuleCat.revBimod_assoc_middle (M : SemisimpleModuleCat k C)
    (m : M.revBimod.carrier) (b b' : C.carrier) :
    (αᵣ m b b').hom ≫ (BimoduleCategory.middleAssocIso b m b').hom = (αₗ b b' m).hom := by
  let _ := reverseBraiding C.carrier
  change ((β_ b b').hom ⊵ₗ (show M.carrier from m) ≫ (αₗ b' b _).hom) ≫ (αₗ b' b _).inv ≫
    (β_ b b').inv ⊵ₗ _ ≫ (αₗ b b' _).hom = _
  erw [Category.assoc, Iso.hom_inv_id_assoc, MonoidalLeftAction.hom_inv_actionHomLeft_assoc]
  rfl

variable {G : Type t} [Group G] [IsSemisimple C.carrier] {D : ModuleGluingData C G}

namespace ModuleGluingData.Model

variable (P : D.Model)

/-- The functor of the component of degree `g` into the extension. -/
abbrev compFunctor (g : G) : (D.module g).revBimod.carrier ⥤ P.extension.total.carrier :=
  intoTotal (P.comp g)

instance (g : G) : (P.compFunctor g).Full := P.comp_full g

instance (g : G) : (P.compFunctor g).Faithful := P.comp_faithful g

/-- The exchange of an object of the component of degree `g` with an object of `C`. -/
def exchangeIso (g : G) (m : (D.module g).revBimod.carrier) (b : C.carrier) :
    (P.compFunctor g).obj m ⊗ P.extension.incl.obj b ≅
      P.extension.incl.obj b ⊗ (P.compFunctor g).obj m :=
  (asIso (rightLineator (P.comp g) m b)).symm ≪≫
    (asIso (leftLineator (P.comp g) b m) :
      (P.compFunctor g).obj (b ⊙ₗ m) ≅ P.extension.incl.obj b ⊗ (P.compFunctor g).obj m)

theorem rightLineator_exchangeIso (g : G) (m : (D.module g).revBimod.carrier) (b : C.carrier) :
    rightLineator (P.comp g) m b ≫ (P.exchangeIso g m b).hom = leftLineator (P.comp g) b m := by
  exact (asIso (rightLineator (P.comp g) m b)).hom_inv_id_assoc _

theorem exchangeIso_naturality_left (g : G) {m m' : (D.module g).revBimod.carrier} (f : m ⟶ m')
    (b : C.carrier) :
    (P.compFunctor g).map f ▷ P.extension.incl.obj b ≫ (P.exchangeIso g m' b).hom =
      (P.exchangeIso g m b).hom ≫ P.extension.incl.obj b ◁ (P.compFunctor g).map f := by
  rw [← cancel_epi (rightLineator (P.comp g) m b)]
  erw [← reassoc_of% rightLineator_naturality (P.comp g) f b, rightLineator_exchangeIso,
    reassoc_of% P.rightLineator_exchangeIso g m b, ← leftLineator_naturality (P.comp g) b f]
  rfl

theorem exchangeIso_naturality_right (g : G) (m : (D.module g).revBimod.carrier)
    {b b' : C.carrier} (f : b ⟶ b') :
    (P.compFunctor g).obj m ◁ P.extension.incl.map f ≫ (P.exchangeIso g m b').hom =
      (P.exchangeIso g m b).hom ≫ P.extension.incl.map f ▷ (P.compFunctor g).obj m := by
  rw [← cancel_epi (rightLineator (P.comp g) m b)]
  erw [← reassoc_of% δᵣ_naturality_right (P.comp g).toFunctor m f, rightLineator_exchangeIso,
    reassoc_of% P.rightLineator_exchangeIso g m b, ← δₗ_naturality_left (P.comp g).toFunctor f m]
  rfl

/-- The left lineator at a tensor product. -/
theorem leftLineator_tensor (g : G) (b b' : C.carrier) (m : (D.module g).revBimod.carrier) :
    leftLineator (P.comp g) (b ⊗ b') m ≫
        δ P.extension.incl b b' ▷ (P.compFunctor g).obj m ≫
          (α_ (P.extension.incl.obj b) (P.extension.incl.obj b')
            ((P.compFunctor g).obj m)).hom =
      (P.compFunctor g).map (αₗ b b' m).hom ≫ leftLineator (P.comp g) b (b' ⊙ₗ m) ≫
        P.extension.incl.obj b ◁ leftLineator (P.comp g) b' m :=
  δₗ_associativity (P.comp g).toFunctor b b' m

/-- The right lineator at a tensor product. -/
theorem rightLineator_tensor (g : G) (b b' : C.carrier) (m : (D.module g).revBimod.carrier) :
    rightLineator (P.comp g) m (b ⊗ b') ≫
        (P.compFunctor g).obj m ◁ δ P.extension.incl b b' ≫
          (α_ ((P.compFunctor g).obj m) (P.extension.incl.obj b)
            (P.extension.incl.obj b')).inv =
      (P.compFunctor g).map (αᵣ m b b').hom ≫ rightLineator (P.comp g) (m ⊙ᵣ b) b' ≫
        rightLineator (P.comp g) m b ▷ P.extension.incl.obj b' :=
  δᵣ_associativity (P.comp g).toFunctor m b b'

/-- The lineators commute with the middle associators. -/
theorem lineator_middle (g : G) (c d : C.carrier) (m : (D.module g).revBimod.carrier) :
    (P.compFunctor g).map (BimoduleCategory.middleAssocIso c m d).hom ≫
        leftLineator (P.comp g) c (m ⊙ᵣ d) ≫
          P.extension.incl.obj c ◁ rightLineator (P.comp g) m d =
      rightLineator (P.comp g) (c ⊙ₗ m) d ≫
        leftLineator (P.comp g) c m ▷ P.extension.incl.obj d ≫
          (α_ (P.extension.incl.obj c) ((P.compFunctor g).obj m)
            (P.extension.incl.obj d)).hom :=
  (P.comp g).middle c m d

/-- The exchange is multiplicative. -/
theorem exchangeIso_tensor (g : G) (m : (D.module g).revBimod.carrier) (b b' : C.carrier) :
    (P.exchangeIso g m (b ⊗ b')).hom ≫ δ P.extension.incl b b' ▷ (P.compFunctor g).obj m =
      (P.compFunctor g).obj m ◁ δ P.extension.incl b b' ≫
        (α_ _ _ _).inv ≫ (P.exchangeIso g m b).hom ▷ P.extension.incl.obj b' ≫ (α_ _ _ _).hom ≫
          P.extension.incl.obj b ◁ (P.exchangeIso g m b').hom ≫ (α_ _ _ _).inv := by
  have hM := SemisimpleModuleCat.revBimod_assoc_middle (D.module g) m b b'
  rw [← cancel_epi (rightLineator (P.comp g) m (b ⊗ b')),
    ← cancel_mono (α_ (P.extension.incl.obj b) (P.extension.incl.obj b')
      ((P.compFunctor g).obj m)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [reassoc_of% P.rightLineator_exchangeIso g m (b ⊗ b'), P.leftLineator_tensor g b b' m,
    reassoc_of% P.rightLineator_tensor g b b' m, ← comp_whiskerRight_assoc,
    P.rightLineator_exchangeIso g m b, ← reassoc_of% P.lineator_middle g b b' m,
    ← whiskerLeft_comp, P.rightLineator_exchangeIso g m b', ← Functor.map_comp_assoc, hM]
  rfl

/-- The exchange at `a ⊙ m`, through that at `m` and the braiding. -/
theorem exchangeIso_action (g : G) (a : C.carrier) (m : (D.module g).revBimod.carrier)
    (b : C.carrier) :
    leftLineator (P.comp g) a m ▷ P.extension.incl.obj b ≫ (α_ _ _ _).hom ≫
        P.extension.incl.obj a ◁ (P.exchangeIso g m b).hom ≫ (α_ _ _ _).inv ≫
          (Functor.LaxMonoidal.μ P.extension.incl a b ≫ P.extension.incl.map (β_ b a).inv ≫
            δ P.extension.incl b a) ▷ (P.compFunctor g).obj m ≫ (α_ _ _ _).hom =
      (P.exchangeIso g (a ⊙ₗ m) b).hom ≫
        P.extension.incl.obj b ◁ leftLineator (P.comp g) a m := by
  rw [← cancel_epi (rightLineator (P.comp g) (a ⊙ₗ m) b)]
  erw [reassoc_of% P.rightLineator_exchangeIso g (a ⊙ₗ m) b,
    ← reassoc_of% P.lineator_middle g a b m, ← whiskerLeft_comp_assoc,
    P.rightLineator_exchangeIso g m b]
  have hmid : (BimoduleCategory.middleAssocIso a m b).hom ≫ (αₗ a b m).inv =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m := by
    change ((αₗ b a (show (D.module g).carrier from m)).inv ≫ (β_ b a).hom ⊵ₗ _ ≫
      (αₗ a b _).hom) ≫ (αₗ a b _).inv = _
    simp
    rfl
  have hr : leftLineator (P.comp g) a (b ⊙ₗ m) ≫
      P.extension.incl.obj a ◁ leftLineator (P.comp g) b m ≫ (α_ _ _ _).inv =
      (P.compFunctor g).map (αₗ a b m).inv ≫ leftLineator (P.comp g) (a ⊗ b) m ≫
        δ P.extension.incl a b ▷ (P.compFunctor g).obj m := by
    rw [← cancel_epi ((P.compFunctor g).map (αₗ a b m).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    erw [← reassoc_of% P.leftLineator_tensor g a b m, Iso.hom_inv_id, Category.comp_id]
  erw [reassoc_of% hr, ← Functor.map_comp_assoc, hmid, Functor.map_comp_assoc,
    ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ_assoc, comp_whiskerRight_assoc]
  have hn : leftLineator (P.comp g) (a ⊗ b) m ≫
      P.extension.incl.map (β_ b a).inv ▷ (P.compFunctor g).obj m =
      (P.compFunctor g).map ((β_ b a).inv ⊵ₗ m) ≫ leftLineator (P.comp g) (b ⊗ a) m :=
    (δₗ_naturality_left (P.comp g).toFunctor (β_ b a).inv m).symm
  have hc : (P.compFunctor g).map ((β_ b a).hom ⊵ₗ m) ≫
      (P.compFunctor g).map ((β_ b a).inv ⊵ₗ m) = 𝟙 _ := by
    rw [← Functor.map_comp, MonoidalLeftAction.hom_inv_actionHomLeft,
      CategoryTheory.Functor.map_id]
  erw [reassoc_of% hn, reassoc_of% hc,
    P.leftLineator_tensor g b a m,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The exchange on a product is made from those of the factors. -/
theorem exchangeIso_comparison {g h f : G} (e : g * h = f) (m : (D.module g).revBimod.carrier)
    (n : (D.module h).revBimod.carrier) (d : C.carrier) :
    ((P.comparison e).iso m n).hom ▷ P.extension.incl.obj d ≫
        (α_ _ _ _).hom ≫ (P.compFunctor g).obj m ◁ (P.exchangeIso h n d).hom ≫
          (α_ _ _ _).inv ≫ (P.exchangeIso g m d).hom ▷ (P.compFunctor h).obj n ≫
            (α_ _ _ _).hom =
      (P.exchangeIso f (((D.product e).functor.functor.obj m).obj n) d).hom ≫
        P.extension.incl.obj d ◁ ((P.comparison e).iso m n).hom := by
  rw [← cancel_epi ((P.compFunctor f).map (δᵣ ((D.product e).functor.functor.obj m) n d) ≫
    rightLineator (P.comp f) (((D.product e).functor.functor.obj m).obj n) d)]
  simp only [Category.assoc]
  erw [reassoc_of% (P.comparison e).right m n d,
    reassoc_of% P.rightLineator_exchangeIso f (((D.product e).functor.functor.obj m).obj n) d,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, P.rightLineator_exchangeIso h n d,
    D.product_isModuleComposite e m d n, Functor.map_comp_assoc, (P.comparison e).left d m n]
  refine (cancel_epi ((P.compFunctor f).map ((D.product e).functor.balancing m d n).hom)).1 ?_
  erw [reassoc_of% (P.comparison e).balancing m d n, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, P.rightLineator_exchangeIso g m d, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end ModuleGluingData.Model

end TensorCat

end
