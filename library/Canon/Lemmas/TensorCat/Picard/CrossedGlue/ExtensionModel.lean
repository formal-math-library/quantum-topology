/-
The gluing data of an extension with central structure, and its model.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralComponent
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModuleComposite

/-!
# The gluing data of an extension with central structure

The components are invertible module categories, the tensor product makes them products through
the reversed braiding, and the associator of the extension is their associativity isomorphism.

* `TensorCat.GradedExtension.CentralStructure.product`: the products.
* `TensorCat.GradedExtension.CentralStructure.gluingData`: the gluing data.
* `TensorCat.GradedExtension.CentralStructure.model`: the extension is a model of it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} [BraidedCategory C.carrier]

namespace CentralStructure

variable (κ : E.CentralStructure) {g h f : G}

/-- The tensor product of two components, balanced over the right action of the module category. -/
def balanced (p : g * h = f) :
    BalancedFunctor k C.carrier (E.componentModule g).revBimod.carrier (E.component h).carrier
      (E.component f).carrier :=
  letI := κ.toComponentRightLinear g
  (E.tensorBalanced p).restrictFirst (toComponentFunctor g) (κ.toComponent g).isRightExactLinear

/-- The tensor product of two components, with its left lineators. -/
def preComposite (p : g * h = f) :
    @SemisimpleModuleCat.PreComposite k _ C (reverseBraiding C.carrier) (E.componentModule g)
      (E.componentModule h) (E.componentModule f) :=
  @SemisimpleModuleCat.PreComposite.mk k _ C (reverseBraiding C.carrier) (E.componentModule g)
    (E.componentModule h) (E.componentModule f)
    (κ.balanced p)
    (fun n => (E.tensorLineators p).leftLinear n)
    (fun a m {_ _} v => (E.tensorLineators p).isBimoduleBalanced.1 a m v)
    (fun a m β n => ObjectProperty.hom_ext _ (by
      change ((κ.move β (E.incl.obj a ⊗ m.obj)).hom ▷ n.obj ≫
          (α_ (E.incl.obj a ⊗ m.obj) (E.incl.obj β) n.obj).hom) ≫
            (α_ (E.incl.obj a) m.obj (E.incl.obj β ⊗ n.obj)).hom =
        (((α_ (E.incl.obj β) (E.incl.obj a) m.obj).inv ≫ μ E.incl β a ▷ m.obj) ≫
            E.incl.map (β_ β a).hom ▷ m.obj ≫
              (δ E.incl a β ▷ m.obj ≫ (α_ _ _ m.obj).hom)) ▷ n.obj ≫
          (α_ (E.incl.obj a) (E.incl.obj β ⊗ m.obj) n.obj).hom ≫
            E.incl.obj a ◁ ((κ.move β m.obj).hom ▷ n.obj ≫
              (α_ m.obj (E.incl.obj β) n.obj).hom)
      rw [κ.move_tensor, κ.move_incl]
      simp))

theorem isRelativeDeligneProduct_balanced (p : g * h = f) :
    IsRelativeDeligneProduct k (κ.balanced p) :=
  letI := κ.toComponentRightLinear g
  letI := κ.fromComponentRightLinear g
  haveI : (toComponentFunctor (E := E) g).IsEquivalence :=
    inferInstanceAs (𝟭 (E.grading.component g).FullSubcategory).IsEquivalence
  (E.isRelativeDeligneProduct_tensorBalanced p).restrictFirst (toComponentFunctor g)
    (κ.toComponent g).isRightExactLinear (fromComponentFunctor g)
    (isRightExactLinear_id : IsRightExactLinear k (𝟭 (E.component g).carrier))
    (Functor.leftUnitor (toComponentFunctor g) ≪≫ Iso.refl _)
    fun m c => ObjectProperty.hom_ext _ (by
      change (κ.move c m.obj).hom ≫ (κ.move c m.obj).inv ≫ E.incl.obj c ◁ (𝟙 _ ≫ 𝟙 _) =
        𝟙 _ ≫ 𝟙 _
      simp)

/-- The tensor product, as the product of module categories through the reversed braiding. -/
def product (p : g * h = f) :
    FinBimodCat.Composite (E.componentModule g).revBimod (E.componentModule h).revBimod
      (E.componentModule f).revBimod :=
  @SemisimpleModuleCat.PreComposite.toComposite k _ C (reverseBraiding C.carrier) _ _ _
    (κ.preComposite p) (κ.isRelativeDeligneProduct_balanced p)

theorem isModuleComposite_product (p : g * h = f) :
    @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _
      (κ.product p) :=
  @SemisimpleModuleCat.PreComposite.isModuleComposite_toComposite k _ C
    (reverseBraiding C.carrier) _ _ _ (κ.preComposite p)
    (κ.isRelativeDeligneProduct_balanced p)

/-- The inclusion of the module category of degree `g`. -/
abbrev comp (g : G) : (E.componentModule g).revBimod ⟶ E.toBimod :=
  κ.toComponent g ≫ E.componentIncl g

instance (g : G) : (intoTotal (κ.comp g)).Full :=
  inferInstanceAs (E.grading.component g).ι.Full

instance (g : G) : (intoTotal (κ.comp g)).Faithful :=
  inferInstanceAs (E.grading.component g).ι.Faithful

theorem comp_essImage (g : G) (x : E.total.carrier) :
    E.grading.component g x ↔ (intoTotal (κ.comp g)).essImage x :=
  E.componentIncl_essImage g x

/-- The left lineator of the inclusion is the identity. -/
theorem leftLineator_comp (c : C.carrier) (x : (E.componentModule g).revBimod.carrier) :
    leftLineator (κ.comp g) c x = 𝟙 ((intoTotal (κ.comp g)).obj (c ⊙ₗ x)) :=
  Category.comp_id _

/-- The right lineator of the inclusion passes the acting object. -/
theorem rightLineator_comp (x : (E.componentModule g).revBimod.carrier) (c : C.carrier) :
    rightLineator (κ.comp g) x c = (κ.move c ((intoTotal (κ.comp g)).obj x)).hom :=
  Category.comp_id _

/-- The products compare with the tensor product by identities. -/
def comparison (p : g * h = f) : Comparison (κ.product p) (κ.comp g) (κ.comp h) (κ.comp f) where
  iso u v := Iso.refl _
  naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  balancing u β v := by
    rw [κ.leftLineator_comp, κ.rightLineator_comp]
    change ((κ.move β u.obj).hom ▷ v.obj ≫ (α_ u.obj (E.incl.obj β) v.obj).hom) ≫
        𝟙 _ ≫ u.obj ◁ 𝟙 _ =
      𝟙 _ ≫ (κ.move β u.obj).hom ▷ v.obj ≫ (α_ u.obj (E.incl.obj β) v.obj).hom
    simp
  left d u v := by
    rw [κ.leftLineator_comp, κ.leftLineator_comp]
    change (α_ (E.incl.obj d) u.obj v.obj).hom ≫ 𝟙 _ ≫ E.incl.obj d ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ v.obj ≫ (α_ (E.incl.obj d) u.obj v.obj).hom
    simp
  right u v d := by
    rw [κ.rightLineator_comp, κ.rightLineator_comp]
    change (((α_ u.obj (E.incl.obj d) v.obj).inv ≫ (κ.move d u.obj).inv ▷ v.obj) ≫
          (α_ (E.incl.obj d) u.obj v.obj).hom) ≫
        (κ.move d (u.obj ⊗ v.obj)).hom ≫ 𝟙 _ ▷ E.incl.obj d =
      𝟙 _ ≫ u.obj ◁ (κ.move d v.obj).hom ≫ (α_ u.obj v.obj (E.incl.obj d)).inv
    rw [κ.move_tensor]
    simp

variable [IsSemisimple C.carrier]

include κ in
theorem isInvertible_componentModule (g : G) :
    @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _
      (E.componentModule g) := by
  obtain ⟨hadd, hlin, -, -, hcol⟩ := E.ι_isTensorFunctor
  exact @SemisimpleModuleCat.isInvertible_of_isModuleComposite k _ C (reverseBraiding C.carrier)
    (E.componentModule g) (E.componentModule g⁻¹) (E.componentModule 1) _
    (κ.product (mul_inv_cancel g)) (κ.isModuleComposite_product _) E.ι E.ιLeftLinear
    E.ι_isEquivalence ⟨hadd, hlin, hcol⟩

/-- The gluing data of an extension with central structure. -/
def gluingData : ModuleGluingData C G where
  module := E.componentModule
  isInvertible := κ.isInvertible_componentModule
  product e := κ.product e
  product_isModuleComposite e := κ.isModuleComposite_product e
  assoc p q p' q' :=
    Comparison.assocIso (κ.comparison p) (κ.comparison p') (κ.comparison q) (κ.comparison q')
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ a b c d :=
    Comparison.assocIso_pentagon (κ.comparison p₁) (κ.comparison p₂) (κ.comparison p₃)
      (κ.comparison p₄) (κ.comparison p₅) (κ.comparison p₆) (κ.comparison p₇) (κ.comparison p₈)
      (κ.comparison p₉) (κ.comparison p₁₀) a b c d

/-- An extension with central structure is a model of its gluing data. -/
def model : κ.gluingData.Model where
  extension := E
  comp := κ.comp
  comp_full g := inferInstanceAs (intoTotal (κ.comp g)).Full
  comp_faithful g := inferInstanceAs (intoTotal (κ.comp g)).Faithful
  comp_essImage := κ.comp_essImage
  comparison e := κ.comparison e
  assocMap_eq _ _ _ _ _ _ _ := rfl

end CentralStructure

end GradedExtension

end TensorCat

end
