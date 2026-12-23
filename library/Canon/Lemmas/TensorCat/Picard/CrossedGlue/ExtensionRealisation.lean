/-
The realisation of a lift given by an extension with that lift.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.DoubleBraiding
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionModel
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedToCentral

/-!
# The realisation of a lifted extension

The components of an extension with associated lift `L`, their tensor products and the double
braiding with the trivial component realise `L`, and the associator is an exact associativity
isomorphism.

* `TensorCat.LiftedExtension.twist`: the double braiding, identified through `L`.
* `TensorCat.LiftedExtension.realisation`: the realisation.
* `TensorCat.LiftedExtension.assoc`: the associator, an exact associativity isomorphism of it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace LiftedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (Y : LiftedExtension L)

/-- The extension without its action. -/
abbrev graded : GradedExtension C G :=
  Y.extension.gradedExtension

/-- Its crossed structure. -/
abbrev crossed : BraidedGCrossed k G Y.extension.total.carrier :=
  Y.extension.total.crossed

/-- Its central structure. -/
abbrev central : Y.graded.CentralStructure :=
  Y.extension.centralStructure

theorem liftObjIso_naturality (g : G) {b b' : C.carrier} (f : b ⟶ b') :
    (Y.crossed.action.F g).map (Y.graded.incl.map f) ≫ (Y.liftObjIso g b').hom =
      (Y.liftObjIso g b).hom ≫ Y.graded.incl.map ((autFunctor L g).map f) :=
  congrArg (fun u => u.hom) ((Y.liftIso g).hom.naturality f)

theorem liftObjIso_γ {g h f : G} (e : g * h = f) (b : C.carrier) :
    (Y.crossed.action.γ g h).hom.app (Y.graded.incl.obj b) ≫
        eqToHom (congrArg
          (fun m => (Y.crossed.action.F m).obj (Y.graded.incl.obj b)) e) ≫
          (Y.liftObjIso f b).hom =
      (Y.crossed.action.F g).map (Y.liftObjIso h b).hom ≫
        (Y.liftObjIso g ((autFunctor L h).obj b)).hom ≫
          Y.graded.incl.map (autTensorator L e b) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact Y.liftIso_γ g h b

/-- Objects of `C` braid by the braiding of `C`. -/
theorem trivialBraiding_incl (b a : C.carrier) :
    (Y.crossed.trivialBraiding (Y.graded.incl.obj b)
        (Y.graded.incl_obj_mem b) (Y.graded.incl.obj a)).hom =
      μ Y.graded.incl b a ≫ Y.graded.incl.map (β_ b a).hom ≫ δ Y.graded.incl a b :=
  Y.central.move_incl b a

/-- The double braiding of `b` with an object of degree `g`, identified through `L`. -/
def twistHom (g : G) (b : C.carrier) (x : Y.extension.total.carrier)
    (hx : Y.crossed.grading.component g x) :
    Y.graded.incl.obj b ⊗ x ≅ Y.graded.incl.obj ((autFunctor L g).obj b) ⊗ x :=
  Y.crossed.doubleBraidingOne g (Y.graded.incl.obj b) (Y.graded.incl_obj_mem b)
      x hx ≪≫
    whiskerRightIso (Y.liftObjIso g b) x

/-- The twist of the realisation. -/
def twist (g : G) (b : C.carrier) (m : (Y.graded.componentModule g).carrier) :
    b ⊙ₗ m ≅ (autFunctor L g).obj b ⊙ₗ m :=
  ObjectProperty.isoMk _ (Y.twistHom g b m.obj m.property)

variable [IsSemisimple C.carrier]

/-- The realisation of `L` by the components of the extension, for `C` non-degenerate. -/
def realisation (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) :
    LiftRealisation L where
  isNondegenerate := hC
  module := Y.graded.componentModule
  isInvertible := Y.central.isInvertible_componentModule
  twist := Y.twist
  twist_naturality g {b b' m m'} f f' := ObjectProperty.hom_ext _ (by
    change (Y.graded.incl.map f ▷ m.obj ≫ Y.graded.incl.obj b' ◁ f'.hom) ≫
        (Y.twistHom g b' m'.obj m'.property).hom =
      (Y.twistHom g b m.obj m.property).hom ≫
        Y.graded.incl.map ((autFunctor L g).map f) ▷ m.obj ≫
          Y.graded.incl.obj ((autFunctor L g).obj b') ◁ f'.hom
    simp only [twistHom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [Y.crossed.doubleBraidingOne_naturality_right_assoc g (Y.graded.incl.obj b')
        (Y.graded.incl_obj_mem b') m.property m'.property f'.hom,
      Y.crossed.doubleBraidingOne_naturality_left_assoc g (Y.graded.incl_obj_mem b)
        (Y.graded.incl_obj_mem b') (Y.graded.incl.map f) m.obj m.property,
      whisker_exchange, ← comp_whiskerRight_assoc, Y.liftObjIso_naturality, comp_whiskerRight,
      Category.assoc])
  twist_action g b a m := ObjectProperty.hom_ext _ (by
    change (Y.twistHom g b (Y.graded.incl.obj a ⊗ m.obj)
        (Y.graded.incl_tensor_mem a m.property)).hom =
      ((α_ _ _ m.obj).inv ≫ μ Y.graded.incl b a ▷ m.obj) ≫ Y.graded.incl.map (β_ b a).hom ▷ m.obj ≫
        (δ Y.graded.incl a b ▷ m.obj ≫ (α_ _ _ m.obj).hom) ≫
          Y.graded.incl.obj a ◁ (Y.twistHom g b m.obj m.property).hom ≫
            ((α_ _ _ m.obj).inv ≫ μ Y.graded.incl a _ ▷ m.obj) ≫
              Y.graded.incl.map (β_ a ((autFunctor L g).obj b)).hom ▷ m.obj ≫
                δ Y.graded.incl _ a ▷ m.obj ≫ (α_ _ _ m.obj).hom
    simp only [twistHom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, ← Y.trivialBraiding_incl]
    rw [Y.crossed.doubleBraidingOne_action g (Y.graded.incl.obj b) (Y.graded.incl.obj a) m.obj
      (Y.graded.incl_obj_mem b)
      (Y.graded.incl_obj_mem a) m.property]
    simp only [Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      Y.crossed.trivialBraiding_naturality_right, comp_whiskerRight, Category.assoc,
      associator_naturality_left])
  twist_tensor g b b' m := ObjectProperty.hom_ext _ (by
    change (Y.twistHom g (b ⊗ b') m.obj m.property).hom =
      Y.graded.incl.map (β_ b' b).inv ▷ m.obj ≫
        (δ Y.graded.incl b' b ▷ m.obj ≫ (α_ _ _ m.obj).hom) ≫
        Y.graded.incl.obj b' ◁ (Y.twistHom g b m.obj m.property).hom ≫
          ((α_ _ _ m.obj).inv ≫ μ Y.graded.incl b' _ ▷ m.obj) ≫
            Y.graded.incl.map (β_ b' ((autFunctor L g).obj b)).hom ▷ m.obj ≫
              (δ Y.graded.incl _ b' ▷ m.obj ≫ (α_ _ _ m.obj).hom) ≫
                Y.graded.incl.obj ((autFunctor L g).obj b) ◁
                    (Y.twistHom g b' m.obj m.property).hom ≫
                  ((α_ _ _ m.obj).inv ≫ μ Y.graded.incl _ _ ▷ m.obj) ≫
                    Y.graded.incl.map (μ (autFunctor L g) b b') ▷ m.obj
    have hU : Y.crossed.grading.component 1 (Y.graded.incl.obj b ⊗ Y.graded.incl.obj b') :=
      Y.graded.incl_tensor_mem b (Y.graded.incl_obj_mem b')
    have hb : Y.graded.incl.map (β_ b' b).inv ≫ δ Y.graded.incl b' b =
        δ Y.graded.incl b b' ≫
          (Y.crossed.trivialBraiding (Y.graded.incl.obj b') (Y.graded.incl_obj_mem b')
          (Y.graded.incl.obj b)).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Y.trivialBraiding_incl, Functor.Monoidal.δ_μ_assoc,
        ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hx : ∀ a, (Y.crossed.trivialBraiding (Y.graded.incl.obj b') (Y.graded.incl_obj_mem b')
        (Y.graded.incl.obj a)).hom =
        μ Y.graded.incl b' a ≫ Y.graded.incl.map (β_ b' a).hom ≫ δ Y.graded.incl a b' :=
      fun a => Y.trivialBraiding_incl b' a
    simp only [twistHom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, ← hx]
    rw [hb, comp_whiskerRight, Category.assoc, ← cancel_epi (μ Y.graded.incl b b' ▷ m.obj),
      Y.crossed.doubleBraidingOne_naturality_left_assoc g hU
        (Y.graded.incl_obj_mem (b ⊗ b')) (μ Y.graded.incl b b') m.obj m.property,
      ← comp_whiskerRight_assoc (μ Y.graded.incl b b'), Functor.Monoidal.μ_δ,
      id_whiskerRight, Category.id_comp,
      Y.crossed.doubleBraidingOne_tensor g _ _ (Y.graded.incl_obj_mem b)
        (Y.graded.incl_obj_mem b') hU m.obj m.property]
    simp only [Category.assoc, ← comp_whiskerRight]
    rw [Y.crossedLiftIso_monoidal, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (Y.graded.incl.obj b' ◁ (Y.liftObjIso g b).hom),
      Y.crossed.trivialBraiding_naturality_right,
      MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, comp_whiskerRight, whisker_assoc_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc]
    simp)
  product e := Y.central.product e
  product_isModuleComposite e := Y.central.isModuleComposite_product e
  twist_product {g h f} e b u v := ObjectProperty.hom_ext _ (by
    change (Y.twistHom f b (u.obj ⊗ v.obj)
        (e ▸ Y.graded.grading.tensor_mem u.property v.property)).hom =
      (α_ _ u.obj v.obj).inv ≫ ((Y.central.move b u.obj).hom ▷ v.obj ≫ (α_ u.obj _ v.obj).hom) ≫
        u.obj ◁ (Y.twistHom h b v.obj v.property).hom ≫
          ((α_ u.obj _ v.obj).inv ≫
            (Y.central.move ((autFunctor L h).obj b) u.obj).inv ▷ v.obj) ≫
            (Y.twistHom g ((autFunctor L h).obj b) u.obj u.property).hom ▷ v.obj ≫
              (α_ _ u.obj v.obj).hom ≫
                Y.graded.incl.map (autTensorator L e b) ▷ (u.obj ⊗ v.obj)
    have hc : ∀ c, (Y.central.move c u.obj).hom =
        (Y.crossed.trivialBraiding (Y.graded.incl.obj c) (Y.graded.incl_obj_mem c) u.obj).hom :=
      fun _ => rfl
    have hc' : ∀ c, (Y.central.move c u.obj).inv =
        (Y.crossed.trivialBraiding (Y.graded.incl.obj c) (Y.graded.incl_obj_mem c) u.obj).inv :=
      fun _ => rfl
    have hn := Y.crossed.braiding_naturality_right g u.obj u.property (Y.liftObjIso h b).hom
    simp only [twistHom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, hc, hc']
    rw [Y.crossed.doubleBraidingOne_mul e (Y.graded.incl.obj b) (Y.graded.incl_obj_mem b) u.obj
      v.obj u.property
      v.property]
    simp only [BraidedGCrossed.doubleBraidingOne, Iso.trans_hom, comp_whiskerRight,
      Category.assoc, inv_hom_whiskerRight_assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc
        (u.obj ◁ (Y.liftObjIso h b).hom), hn, comp_whiskerRight, Category.assoc,
      associator_naturality_left_assoc, associator_naturality_left_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, ← comp_whiskerRight, Y.liftObjIso_γ e b]
    simp only [comp_whiskerRight])

/-- The associator, as associativity isomorphisms of the realisation. -/
def assoc (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) :
    BimodClass.AssocIso ((Y.realisation hC).product p) ((Y.realisation hC).product p')
      ((Y.realisation hC).product q) ((Y.realisation hC).product q') :=
  Y.central.gluingData.assoc p q p' q'

end LiftedExtension

end TensorCat

end
