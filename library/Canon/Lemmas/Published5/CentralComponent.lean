/-
The components of an extension of a braided category with a central structure.
-/
import Canon.Lemmas.Published5.HalfBraiding
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.TensorCat.Picard.LiftRealisation

/-!
# The components of a central extension

Let `E` be an extension of a braided category `C`. Its components are module categories over `C`,
by the action `c ⊙ x = ι c ⊗ x`. Made into bimodule categories by the reversed braiding, these are
the components of `E` as bimodule categories when `ι` has a central structure.

* `Published5.moduleComponent`: a component as a module category.
* `Published5.CentralStructure.toComponent`: the equivalence of bimodule categories.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- The component of degree `g` of an extension of `C`, as a module category over `C`, with the
action `c ⊙ x = ι c ⊗ x`. -/
def moduleComponent (E : GradedExtension C G) (g : G) : SemisimpleModuleCat k C where
  carrier := (E.grading.component g).FullSubcategory
  leftAction := E.componentLeftAction g
  isFiniteAbelian := E.isFiniteAbelian_component g
  isSemisimple :=
    have := E.isFusion
    have := E.isStableUnderRetracts g
    SemisimpleAbelian.isSemisimple_fullSubcategory k _
  leftAction_bilinear := (E.component g).leftAction_bilinear

namespace CentralStructure

variable [BraidedCategory C.carrier] {E : GradedExtension C G} (s : CentralStructure E.incl) (g : G)

/-- The identity functor from a component, as a bimodule category through the reversed braiding, to
the component with its own right action. -/
def toComponentFunctor (E : GradedExtension C G) (g : G) :
    (moduleComponent E g).revBimod.carrier ⥤ (E.component g).carrier :=
  𝟭 _

/-- Its right lineator `ι c ⊗ x ≅ x ⊗ ι c` is the half-braiding. -/
@[instance_reducible]
def toComponentRightLinear : (toComponentFunctor E g).RightLinear C.carrier :=
  rightLinearOfLineator (toComponentFunctor E g)
    (fun (x : (E.grading.component g).FullSubcategory) c =>
      ObjectProperty.isoMk _ (s.halfBraiding c x.obj))
    (fun (x : (E.grading.component g).FullSubcategory) _ _ f => ObjectProperty.hom_ext _
      (s.halfBraiding_naturality_left f x.obj))
    (fun {_ _ : (E.grading.component g).FullSubcategory} f c => ObjectProperty.hom_ext _
      (s.halfBraiding_naturality_right c f.hom))
    (fun (x : (E.grading.component g).FullSubcategory) c c' => ObjectProperty.hom_ext _
      (s.halfBraiding_assoc x.obj c c'))
    (fun (x : (E.grading.component g).FullSubcategory) => ObjectProperty.hom_ext _
      (s.halfBraiding_unit x.obj))

attribute [local instance] leftLinearId

/-- The identity functor from a component, as a bimodule category through the reversed braiding, to
the component with its own right action, as a functor of bimodule categories. -/
def toComponent : (moduleComponent E g).revBimod ⟶ E.component g where
  toFunctor := toComponentFunctor E g
  leftLinear := leftLinearId (C := C.carrier) (M := (E.component g).carrier)
  rightLinear := s.toComponentRightLinear g
  isRightExactLinear := isRightExactLinear_id
  middle c (x : (E.grading.component g).FullSubcategory) d := ObjectProperty.hom_ext _ (by
    change (((α_ (E.incl.obj d) (E.incl.obj c) x.obj).inv ≫ μ E.incl d c ▷ x.obj) ≫
        E.incl.map (β_ d c).hom ▷ x.obj ≫ δ E.incl c d ▷ x.obj ≫
          (α_ (E.incl.obj c) (E.incl.obj d) x.obj).hom) ≫ 𝟙 _ ≫
            E.incl.obj c ◁ (s.halfBraiding d x.obj).hom =
      (s.halfBraiding d (E.incl.obj c ⊗ x.obj)).hom ≫ 𝟙 (E.incl.obj c ⊗ x.obj) ▷ E.incl.obj d ≫
        (α_ (E.incl.obj c) x.obj (E.incl.obj d)).hom
    simpa using s.halfBraiding_middle c x.obj d)

/-- The identity functor from a component with its own right action to the component as a bimodule
category through the reversed braiding. -/
def ofComponentFunctor (E : GradedExtension C G) (g : G) :
    (E.component g).carrier ⥤ (moduleComponent E g).revBimod.carrier :=
  𝟭 _

/-- Its right lineator `x ⊗ ι c ≅ ι c ⊗ x` is the inverse half-braiding. -/
@[instance_reducible]
def ofComponentRightLinear : (ofComponentFunctor E g).RightLinear C.carrier :=
  FiniteModules.rightLinearOfLineator (ofComponentFunctor E g)
    (fun (x : (E.grading.component g).FullSubcategory) c =>
      ObjectProperty.isoMk _ (s.halfBraiding c x.obj))
    (fun (x : (E.grading.component g).FullSubcategory) _ _ f => ObjectProperty.hom_ext _
      (s.halfBraiding_naturality_left f x.obj))
    (fun {_ _ : (E.grading.component g).FullSubcategory} f c => ObjectProperty.hom_ext _
      (s.halfBraiding_naturality_right c f.hom))
    (fun (x : (E.grading.component g).FullSubcategory) c c' => ObjectProperty.hom_ext _
      ((s.halfBraiding_assoc x.obj c c').trans
        (congrArg _ (s.halfBraiding_naturality_right c' _).symm)))
    (fun (x : (E.grading.component g).FullSubcategory) => ObjectProperty.hom_ext _
      (s.halfBraiding_unit x.obj).symm)

/-- The identity functor from a component with its own right action to the component as a bimodule
category through the reversed braiding, as a functor of bimodule categories. -/
def ofComponent : E.component g ⟶ (moduleComponent E g).revBimod where
  toFunctor := ofComponentFunctor E g
  leftLinear := leftLinearId (C := C.carrier) (M := (E.component g).carrier)
  rightLinear := s.ofComponentRightLinear g
  isRightExactLinear := isRightExactLinear_id
  middle c (x : (E.grading.component g).FullSubcategory) d := ObjectProperty.hom_ext _ (by
    change (α_ (E.incl.obj c) x.obj (E.incl.obj d)).hom ≫ 𝟙 _ ≫
        E.incl.obj c ◁ (s.halfBraiding d x.obj).inv =
      (s.halfBraiding d (E.incl.obj c ⊗ x.obj)).inv ≫ E.incl.obj d ◁ 𝟙 (E.incl.obj c ⊗ x.obj) ≫
        ((α_ (E.incl.obj d) (E.incl.obj c) x.obj).inv ≫ μ E.incl d c ▷ x.obj) ≫
          E.incl.map (β_ d c).hom ▷ x.obj ≫ δ E.incl c d ▷ x.obj ≫
            (α_ (E.incl.obj c) (E.incl.obj d) x.obj).hom
    simpa using s.halfBraiding_middle_inv c x.obj d)

end CentralStructure

end Published5

end
