/-
The unit isomorphisms of the products of the components of a central extension.
-/
import Canon.Lemmas.Published5.CentralProduct
import Canon.Lemmas.Published5.CentralUnit
import Canon.Lemmas.Published5.UnitIso

/-!
# The unit isomorphisms of a central extension

The part of degree one of a central extension multiplies the components as `C` acts on them: on the
left by definition, on the right by the half-braiding.

* `Published5.CentralStructure.isInducedIso_leftUnit`, `isInducedIso_rightUnit`: these are
  isomorphisms of bimodule functors.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [BraidedCategory C.carrier] {E : GradedExtension C G} (s : CentralStructure E.incl) (g : G)

/-- The left action of `C` on a component is the product with the part of degree one. -/
theorem isInducedIso_leftUnit :
    (FinBimodCat.Composite.leftUnit (moduleComponent E g).revBimod).IsInducedIso
      (s.componentProduct (one_mul g)) s.unitFunctor (𝟙 _) (𝟙 _) fun _ _ => Iso.refl _ := by
  refine (isInducedIso_leftUnit_iff _).2 ⟨fun {c c'} {x x'} f u => ?_, fun c b x => ?_,
    fun a c x => ?_, fun c x b => ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let x' : (E.grading.component g).FullSubcategory := x
    refine ObjectProperty.hom_ext _ ?_
    change (δ E.incl c b ▷ x'.obj ≫ (α_ (E.incl.obj c) (E.incl.obj b) x'.obj).hom) ≫ 𝟙 _ =
      𝟙 _ ≫ (δ E.incl c b ≫ (s.halfBraiding b (E.incl.obj c)).inv) ▷ x'.obj ≫
        (s.halfBraiding b (E.incl.obj c)).hom ▷ x'.obj ≫
          (α_ (E.incl.obj c) (E.incl.obj b) x'.obj).hom
    rw [← comp_whiskerRight_assoc, Category.assoc _ (Iso.inv _), Iso.inv_hom_id, Category.comp_id,
      Category.comp_id, Category.id_comp]
  · exact (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · let x' : (E.grading.component g).FullSubcategory := x
    refine (Iso.inv_comp_eq _).2 (ObjectProperty.hom_ext _ ?_)
    change E.incl.obj b ◁ 𝟙 (E.incl.obj c ⊗ x'.obj) =
      (((α_ (E.incl.obj b) (E.incl.obj c) x'.obj).inv ≫ μ E.incl b c ▷ x'.obj) ≫
        E.incl.map (β_ b c).hom ▷ x'.obj ≫ δ E.incl c b ▷ x'.obj ≫
          (α_ (E.incl.obj c) (E.incl.obj b) x'.obj).hom) ≫ 𝟙 _ ≫
      ((α_ (E.incl.obj c) (E.incl.obj b) x'.obj).inv ≫
        (s.halfBraiding b (E.incl.obj c)).inv ▷ x'.obj) ≫
          (α_ (E.incl.obj b) (E.incl.obj c) x'.obj).hom
    exact s.exchange_halfBraiding_inv b c x'.obj

/-- The right action of `C` on a component is the product with the part of degree one, by the
half-braiding. -/
theorem isInducedIso_rightUnit :
    (FinBimodCat.Composite.rightUnit (moduleComponent E g).revBimod).IsInducedIso
      (s.componentProduct (mul_one g)) (𝟙 _) s.unitFunctor (𝟙 _)
        fun (x : (E.grading.component g).FullSubcategory) c =>
          ObjectProperty.isoMk _ (s.halfBraiding c x.obj) := by
  refine (isInducedIso_rightUnit_iff _).2 ⟨fun {x x'} {c c'} u f => ?_, fun x b c => ?_,
    fun a x c => ?_, fun x c b => ?_⟩
  · let f' : c ⟶ c' := f
    let u' : (x : (E.grading.component g).FullSubcategory) ⟶ x' := u
    exact ObjectProperty.hom_ext _ (s.whisker_halfBraiding f' u'.hom)
  · let x' : (E.grading.component g).FullSubcategory := x
    exact (Iso.inv_comp_eq _).2 (ObjectProperty.hom_ext _ (s.halfBraiding_δ x'.obj b c))
  · let x' : (E.grading.component g).FullSubcategory := x
    refine ObjectProperty.hom_ext _ ?_
    change (((α_ (E.incl.obj c) (E.incl.obj a) x'.obj).inv ≫ μ E.incl c a ▷ x'.obj) ≫
        E.incl.map (β_ c a).hom ▷ x'.obj ≫ δ E.incl a c ▷ x'.obj ≫
          (α_ (E.incl.obj a) (E.incl.obj c) x'.obj).hom) ≫
            E.incl.obj a ◁ (s.halfBraiding c x'.obj).hom =
      (s.halfBraiding c (E.incl.obj a ⊗ x'.obj)).hom ≫
        (α_ (E.incl.obj a) x'.obj (E.incl.obj c)).hom
    rw [← halfBraiding_middle, Category.assoc (Iso.inv _)]
  · let x' : (E.grading.component g).FullSubcategory := x
    exact ObjectProperty.hom_ext _ (s.halfBraiding_right x'.obj c b)

end Published5.CentralStructure

end
