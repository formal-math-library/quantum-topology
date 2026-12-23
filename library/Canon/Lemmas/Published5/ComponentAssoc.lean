/-
The associator of a graded extension, as associativity isomorphism of the products of its
components.
-/
import Canon.Lemmas.Published5.TensorNaturality
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.TensorCat.Picard.BimodClass

/-!
# The associator on the components of a graded extension

* `Published5.tensorAssoc`: the associator of an extension, as associativity isomorphism of the
  products of its components.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G) {f g h a b m : G} (p : f * g = a) (q : a * h = m) (p' : g * h = b)
  (q' : f * b = m)

/-- The associator of a graded extension, as associativity isomorphism of the products of its
components. -/
def tensorAssoc : BimodClass.AssocIso (E.tensorComposite p) (E.tensorComposite q)
    (E.tensorComposite p') (E.tensorComposite q') where
  iso x y z := ObjectProperty.isoMk _ (α_ x.obj y.obj z.obj)
  iso_naturality u v w := ObjectProperty.hom_ext _
    (associator_naturality_whisker u.hom v.hom w.hom)
  iso_balancing_left x c y z := ObjectProperty.hom_ext _ (by
    change (α_ x.obj (E.incl.obj c) y.obj).hom ▷ z.obj ≫
        (α_ x.obj (E.incl.obj c ⊗ y.obj) z.obj).hom ≫
          x.obj ◁ (α_ (E.incl.obj c) y.obj z.obj).hom =
      (α_ (x.obj ⊗ E.incl.obj c) y.obj z.obj).hom ≫
        (α_ x.obj (E.incl.obj c) (y.obj ⊗ z.obj)).hom
    monoidal)
  iso_balancing_right x y c z := ObjectProperty.hom_ext _ (by
    change (α_ x.obj y.obj (E.incl.obj c)).inv ▷ z.obj ≫
        (α_ (x.obj ⊗ y.obj) (E.incl.obj c) z.obj).hom ≫
          (α_ x.obj y.obj (E.incl.obj c ⊗ z.obj)).hom =
      (α_ x.obj (y.obj ⊗ E.incl.obj c) z.obj).hom ≫
        x.obj ◁ (α_ y.obj (E.incl.obj c) z.obj).hom
    monoidal)
  iso_left c x y z := ObjectProperty.hom_ext _ (by
    change (α_ (E.incl.obj c) x.obj y.obj).hom ▷ z.obj ≫
        (α_ (E.incl.obj c) (x.obj ⊗ y.obj) z.obj).hom ≫
          E.incl.obj c ◁ (α_ x.obj y.obj z.obj).hom =
      (α_ (E.incl.obj c ⊗ x.obj) y.obj z.obj).hom ≫
        (α_ (E.incl.obj c) x.obj (y.obj ⊗ z.obj)).hom
    monoidal)
  iso_right x y z c := ObjectProperty.hom_ext _ (by
    change (α_ (x.obj ⊗ y.obj) z.obj (E.incl.obj c)).inv ≫
          (α_ x.obj y.obj z.obj).hom ▷ E.incl.obj c =
      (α_ x.obj y.obj (z.obj ⊗ E.incl.obj c)).hom ≫
        x.obj ◁ (α_ y.obj z.obj (E.incl.obj c)).inv ≫
          (α_ x.obj (y.obj ⊗ z.obj) (E.incl.obj c)).inv
    monoidal)

end Published5

end
