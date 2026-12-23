/-
The tensor product of an extension as a balanced functor of components.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Component
import Canon.Lemmas.TensorCat.Lineators

/-!
# The tensor product of two components

For `g * h = m` the tensor product of an extension is a balanced functor of bimodule categories
from the components of degree `g`, `h` to the component of degree `m`.

* `TensorCat.GradedExtension.tensorBalanced`: the balanced functor.
* `TensorCat.GradedExtension.tensorLineators`: its lineators, the associators.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G) {g h m : G} (p : g * h = m)

/-- Tensoring an object of degree `g` with objects of degree `h`. -/
def tensorFunctor :
    (E.component g).carrier ⥤ (E.component h).carrier ⥤ (E.component m).carrier where
  obj x := ObjectProperty.lift _ ((E.grading.component h).ι ⋙ tensorLeft x.obj)
    fun y => p ▸ E.grading.tensor_mem x.property y.property
  map {x x'} f :=
    { app := fun y => ObjectProperty.homMk (f.hom ▷ y.obj)
      naturality := fun y y' u => ObjectProperty.hom_ext _ (whisker_exchange f.hom u.hom) }
  map_id x := by
    ext y
    exact ObjectProperty.hom_ext _ (id_whiskerRight x.obj y.obj)
  map_comp f f' := by
    ext y
    exact ObjectProperty.hom_ext _ (comp_whiskerRight f.hom f'.hom y.obj)

/-- The tensor product of two components as a balanced functor. -/
def tensorBalanced : BalancedFunctor k C.carrier (E.component g).carrier (E.component h).carrier
    (E.component m).carrier where
  functor := E.tensorFunctor p
  isRightExactBilinear :=
    ⟨fun x => E.isRightExactLinear_of_comp_component_ι
        ((E.component_ι_isRightExactLinear h).comp (E.total.tensor_bilinear.1 x.obj)),
      fun y => E.isRightExactLinear_of_comp_component_ι
        ((E.component_ι_isRightExactLinear g).comp (E.total.tensor_bilinear.2 y.obj))⟩
  balancing x c y := ObjectProperty.isoMk _ (α_ x.obj (E.incl.obj c) y.obj)
  balancing_naturality {x x' c c' y y'} f u v := by
    apply ObjectProperty.hom_ext
    change (f.hom ▷ E.incl.obj c ≫ x'.obj ◁ E.incl.map u) ▷ y.obj ≫
        (x'.obj ⊗ E.incl.obj c') ◁ v.hom ≫ (α_ x'.obj (E.incl.obj c') y'.obj).hom =
      (α_ x.obj (E.incl.obj c) y.obj).hom ≫ f.hom ▷ (E.incl.obj c ⊗ y.obj) ≫
        x'.obj ◁ (E.incl.map u ▷ y.obj ≫ E.incl.obj c' ◁ v.hom)
    simp
  pentagon x c c' y := by
    apply ObjectProperty.hom_ext
    change (x.obj ◁ δ E.incl c c' ≫ (α_ x.obj (E.incl.obj c) (E.incl.obj c')).inv) ▷ y.obj ≫
        (α_ (x.obj ⊗ E.incl.obj c) (E.incl.obj c') y.obj).hom ≫
          (α_ x.obj (E.incl.obj c) (E.incl.obj c' ⊗ y.obj)).hom =
      (α_ x.obj (E.incl.obj (c ⊗ c')) y.obj).hom ≫
        x.obj ◁ (δ E.incl c c' ▷ y.obj ≫ (α_ (E.incl.obj c) (E.incl.obj c') y.obj).hom)
    monoidal
  triangle x y := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj (E.incl.obj (𝟙_ _)) y.obj).hom ≫
        x.obj ◁ (η E.incl ▷ y.obj ≫ (λ_ y.obj).hom) =
      (x.obj ◁ η E.incl ≫ (ρ_ x.obj).hom) ▷ y.obj
    monoidal

/-- The associators are lineators of the tensor product of two components. -/
def tensorLineators : (E.tensorBalanced p).Lineators C.carrier C.carrier where
  leftLineator a x y := ObjectProperty.isoMk _ (α_ (E.incl.obj a) x.obj y.obj)
  leftLineator_naturality {a a' x x' y y'} f u v := by
    apply ObjectProperty.hom_ext
    change (E.incl.map f ▷ x.obj ≫ E.incl.obj a' ◁ u.hom) ▷ y.obj ≫
        (E.incl.obj a' ⊗ x'.obj) ◁ v.hom ≫ (α_ (E.incl.obj a') x'.obj y'.obj).hom =
      (α_ (E.incl.obj a) x.obj y.obj).hom ≫ E.incl.map f ▷ (x.obj ⊗ y.obj) ≫
        E.incl.obj a' ◁ (u.hom ▷ y.obj ≫ x'.obj ◁ v.hom)
    simp
  leftLineator_assoc a a' x y := by
    apply ObjectProperty.hom_ext
    change (α_ (E.incl.obj (a ⊗ a')) x.obj y.obj).hom ≫
        δ E.incl a a' ▷ (x.obj ⊗ y.obj) ≫ (α_ _ _ (x.obj ⊗ y.obj)).hom =
      (δ E.incl a a' ▷ x.obj ≫ (α_ _ _ x.obj).hom) ▷ y.obj ≫
        (α_ (E.incl.obj a) (E.incl.obj a' ⊗ x.obj) y.obj).hom ≫
          E.incl.obj a ◁ (α_ (E.incl.obj a') x.obj y.obj).hom
    monoidal
  leftLineator_unit x y := by
    apply ObjectProperty.hom_ext
    change (α_ (E.incl.obj (𝟙_ _)) x.obj y.obj).hom ≫
        η E.incl ▷ (x.obj ⊗ y.obj) ≫ (λ_ _).hom =
      (η E.incl ▷ x.obj ≫ (λ_ x.obj).hom) ▷ y.obj
    monoidal
  rightLineator x y c := ObjectProperty.isoMk _ (α_ x.obj y.obj (E.incl.obj c)).symm
  rightLineator_naturality {x x' y y' c c'} u v f := by
    apply ObjectProperty.hom_ext
    change u.hom ▷ (y.obj ⊗ E.incl.obj c) ≫
        x'.obj ◁ (v.hom ▷ E.incl.obj c ≫ y'.obj ◁ E.incl.map f) ≫
          (α_ x'.obj y'.obj (E.incl.obj c')).inv =
      (α_ x.obj y.obj (E.incl.obj c)).inv ≫
        (u.hom ▷ y.obj ≫ x'.obj ◁ v.hom) ▷ E.incl.obj c ≫
          (x'.obj ⊗ y'.obj) ◁ E.incl.map f
    simp
  rightLineator_assoc x y c c' := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj y.obj (E.incl.obj (c ⊗ c'))).inv ≫
        (x.obj ⊗ y.obj) ◁ δ E.incl c c' ≫ (α_ (x.obj ⊗ y.obj) _ _).inv =
      x.obj ◁ (y.obj ◁ δ E.incl c c' ≫ (α_ y.obj _ _).inv) ≫
        (α_ x.obj (y.obj ⊗ E.incl.obj c) (E.incl.obj c')).inv ≫
          (α_ x.obj y.obj (E.incl.obj c)).inv ▷ E.incl.obj c'
    monoidal
  rightLineator_unit x y := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj y.obj (E.incl.obj (𝟙_ _))).inv ≫
        (x.obj ⊗ y.obj) ◁ η E.incl ≫ (ρ_ _).hom =
      x.obj ◁ (y.obj ◁ η E.incl ≫ (ρ_ y.obj).hom)
    monoidal
  middle a x y c := by
    apply ObjectProperty.hom_ext
    change (α_ (E.incl.obj a) x.obj (y.obj ⊗ E.incl.obj c)).hom ≫
        E.incl.obj a ◁ (α_ x.obj y.obj (E.incl.obj c)).inv =
      (α_ (E.incl.obj a ⊗ x.obj) y.obj (E.incl.obj c)).inv ≫
        (α_ (E.incl.obj a) x.obj y.obj).hom ▷ E.incl.obj c ≫
          (α_ (E.incl.obj a) (x.obj ⊗ y.obj) (E.incl.obj c)).hom
    monoidal
  leftLineator_balancing a x β y := by
    apply ObjectProperty.hom_ext
    change (α_ (E.incl.obj a ⊗ x.obj) (E.incl.obj β) y.obj).hom ≫
        (α_ (E.incl.obj a) x.obj (E.incl.obj β ⊗ y.obj)).hom =
      (α_ (E.incl.obj a) x.obj (E.incl.obj β)).hom ▷ y.obj ≫
        (α_ (E.incl.obj a) (x.obj ⊗ E.incl.obj β) y.obj).hom ≫
          E.incl.obj a ◁ (α_ x.obj (E.incl.obj β) y.obj).hom
    monoidal
  rightLineator_balancing x β y c := by
    apply ObjectProperty.hom_ext
    change (α_ x.obj (E.incl.obj β) (y.obj ⊗ E.incl.obj c)).hom ≫
        x.obj ◁ (α_ (E.incl.obj β) y.obj (E.incl.obj c)).inv ≫
          (α_ x.obj (E.incl.obj β ⊗ y.obj) (E.incl.obj c)).inv =
      (α_ (x.obj ⊗ E.incl.obj β) y.obj (E.incl.obj c)).inv ≫
        (α_ x.obj (E.incl.obj β) y.obj).hom ▷ E.incl.obj c
    monoidal

end GradedExtension

end TensorCat

end
