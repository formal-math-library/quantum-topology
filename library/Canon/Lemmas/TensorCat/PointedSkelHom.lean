/-
Morphism spaces and simple objects of the skeletal pointed category of a monoid.
-/
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Morphism spaces of the skeletal pointed category

Over a field `k` the space of morphisms between two objects of `TensorCat.PointedSkel k A` is a
line when the labels agree and is zero otherwise, two objects are isomorphic exactly when their
labels agree, and every object is simple. For a monoid of labels the dimension of the space of
morphisms into a tensor product is therefore `1` when the label of the source is the product of
the labels, in that order, and `0` otherwise.
-/

namespace TensorCat.PointedSkel

open CategoryTheory MonoidalCategory

universe w u

variable {k : Type w} [Field k] {A : Type u}

/-- The morphisms between two objects with the same label are the scalars. -/
def homEquiv {X Y : PointedSkel k A} (h : X.as = Y.as) : (X ⟶ Y) ≃ₗ[k] k where
  toFun f := f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ofScalar h a
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

/-- The morphisms between two objects with the same label form a line. -/
theorem finrank_hom_of_eq {X Y : PointedSkel k A} (h : X.as = Y.as) :
    Module.finrank k (X ⟶ Y) = 1 := by
  rw [(homEquiv h).finrank_eq, Module.finrank_self]

/-- There is no non-zero morphism between two objects with different labels. -/
theorem finrank_hom_of_ne {X Y : PointedSkel k A} (h : X.as ≠ Y.as) :
    Module.finrank k (X ⟶ Y) = 0 := by
  have : Subsingleton (X ⟶ Y) :=
    ⟨fun f g => hom_ext (by rw [val_eq_zero f h, val_eq_zero g h])⟩
  exact Module.finrank_zero_of_subsingleton

/-- The dimension of the space of morphisms between two objects: `1` when the labels agree and
`0` otherwise. -/
theorem finrank_hom [DecidableEq A] (X Y : PointedSkel k A) :
    Module.finrank k (X ⟶ Y) = if X.as = Y.as then 1 else 0 := by
  split_ifs with h
  · exact finrank_hom_of_eq h
  · exact finrank_hom_of_ne h

/-- Two objects are isomorphic exactly when their labels agree. -/
theorem nonempty_iso_iff {X Y : PointedSkel k A} : Nonempty (X ≅ Y) ↔ X.as = Y.as :=
  ⟨fun ⟨e⟩ => as_eq_of_iso e, fun h => ⟨scalarIso h 1⟩⟩

/-- A non-zero morphism is an isomorphism. -/
theorem isIso_of_ne_zero {X Y : PointedSkel k A} (f : X ⟶ Y) (hf : f ≠ 0) : IsIso f := by
  have hval : f.1 ≠ 0 := fun h0 => hf (hom_ext h0)
  have has : X.as = Y.as := by
    by_contra h
    exact hval (val_eq_zero f h)
  exact ⟨ofScalar has.symm f.1⁻¹, hom_ext (by simp [hval]), hom_ext (by simp [hval])⟩

/-- Every object of the skeletal pointed category over a field is simple. -/
instance simple (X : PointedSkel k A) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun hiso h0 => id_ne_zero Y ?_, isIso_of_ne_zero f⟩
    have h := IsIso.hom_inv_id f
    rw [← h]
    exact (congrArg (· ≫ inv f) h0).trans Limits.zero_comp

/-- The dimension of the space of morphisms into a tensor product: `1` when the label of the
source is the product of the two labels, in that order, and `0` otherwise. -/
theorem finrank_hom_tensor [Monoid A] [DecidableEq A] (X Y Z : PointedSkel k A) :
    Module.finrank k (Z ⟶ X ⊗ Y) = if Z.as = X.as * Y.as then 1 else 0 :=
  finrank_hom Z (X ⊗ Y)

end TensorCat.PointedSkel
