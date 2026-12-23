/-
The pointed category of a product of two groups, graded by the first factor: its trivial
component is the pointed category of the second factor.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.PointedSkelCrossed
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.TensorCat.Graded

/-!
# The pointed category of a product of groups as an extension

For groups `G` and `N` the skeletal pointed category of `G × N` is graded by `G`: the object
with label `(g, n)` has degree `g`.  Every degree holds a non-zero object, and the component
of degree `1`, the full monoidal subcategory of the objects with labels `(1, n)`, is tensor
equivalent to the pointed category of `N`, by the functor that keeps the second label.

This file supplies a model for tests of extensions of
tensor categories by groups.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

universe w u

variable (k : Type w) [Field k] (G N : Type u) [Group G] [Group N]

/-- The grading of the pointed category of `G × N` by the first factor of the label. -/
abbrev productGrading : Grading G (PointedSkel k (G × N)) :=
  grading k (MonoidHom.fst G N)

/-- Every degree of the grading by the first factor holds a non-zero object. -/
theorem productGrading_isFaithful : (productGrading k G N).IsFaithful := fun g =>
  ⟨⟨(g, 1)⟩, rfl, not_isZero _⟩

/-- The functor from the component of degree `1` of the grading by the first factor to the
pointed category of `N` that keeps the second factor of the label. -/
abbrev trivialComponentSnd :
    ((productGrading k G N).component 1).FullSubcategory ⥤ PointedSkel k N :=
  ((productGrading k G N).component 1).ι ⋙ mapFunctor k (MonoidHom.snd G N)

instance trivialComponentSnd_faithful : (trivialComponentSnd k G N).Faithful where
  map_injective := fun {X Y} {f g} h => by
    apply ObjectProperty.hom_ext
    exact hom_ext (show ((trivialComponentSnd k G N).map f).1 =
      ((trivialComponentSnd k G N).map g).1 from congrArg Subtype.val h)

instance trivialComponentSnd_full : (trivialComponentSnd k G N).Full where
  map_surjective := fun {X Y} f => by
    refine ⟨ObjectProperty.homMk ⟨f.1, fun h => f.2 fun e => h ?_⟩, rfl⟩
    have hX : X.obj.as.1 = 1 := X.property
    have hY : Y.obj.as.1 = 1 := Y.property
    exact Prod.ext (hX.trans hY.symm) e

instance trivialComponentSnd_essSurj : (trivialComponentSnd k G N).EssSurj where
  mem_essImage := fun Y => ⟨⟨⟨(1, Y.as)⟩, rfl⟩, ⟨Iso.refl _⟩⟩

instance trivialComponentSnd_isEquivalence : (trivialComponentSnd k G N).IsEquivalence where

/-- The pointed category of `N` is tensor equivalent to the component of degree `1` of the
pointed category of `G × N` graded by the first factor. -/
theorem isTensorEquivalent_productGrading_component_one :
    IsTensorEquivalent k (PointedSkel k N)
      ((productGrading k G N).component 1).FullSubcategory :=
  IsTensorEquivalent.symm
    ⟨trivialComponentSnd k G N, inferInstance,
      IsTensorFunctor.of_isEquivalence (trivialComponentSnd k G N), inferInstance⟩

end PointedSkel

end TensorCat
