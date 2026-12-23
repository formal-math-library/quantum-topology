import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.TensorCat.LinearMonoidalCat

/-!
# Invertible objects, finite categories and fusion categories of the proofs

Some proofs use definitions of their own of an invertible object, of a finite linear abelian
category and of a bundled fusion category. Each of them agrees with the official notion.

## Main results

* `Published3.Links.FusionCategory.isInvertibleObject_iff`: the invertible objects are the same.
* `Published3.Links.FusionCategory.isFiniteCategory_iff`: the finite abelian categories are the
  same.
* `Published3.Links.FusionCategory.exists_toLinearMonoidalCat_eq_iff`: the bundled fusion categories
  are the linear monoidal categories that are fusion categories.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.FusionCategory

/-- An object of a monoidal category has a two-sided inverse for the tensor product, up to
isomorphism, exactly when it has a dual whose evaluation and coevaluation are isomorphisms. -/
theorem isInvertibleObject_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X : C) : Canon.IsInvertibleObject X ↔ TensorCat.IsInvertible X :=
  ⟨fun ⟨_, ⟨e⟩, ⟨e'⟩⟩ => .of_tensorIso e e', fun ⟨Y, _, _, _⟩ =>
    ⟨Y, ⟨(asIso (η_ X Y)).symm⟩, ⟨asIso (ε_ X Y)⟩⟩⟩

/-- A linear abelian category is finite in the sense of the proofs exactly when it is a finite
abelian category. -/
theorem isFiniteCategory_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] : Canon.IsFiniteCategory k C ↔ TensorCat.IsFiniteAbelian k C :=
  ⟨fun _ => .ofOther k C, fun _ => TensorCat.IsFiniteAbelian.toOther k C⟩

variable {k : Type w} [Field k]

/-- The linear monoidal category underlying a bundled fusion category of the proofs. -/
def toLinearMonoidalCat (A : Canon.FusionCat.{w, v, u} k) : LinearMonoidalCat.{w, v, u} k where
  carrier := A.carrier

/-- A linear monoidal category underlies a bundled fusion category of the proofs exactly when it is
a fusion category. -/
theorem exists_toLinearMonoidalCat_eq_iff (C : LinearMonoidalCat.{w, v, u} k) :
    (∃ A : Canon.FusionCat.{w, v, u} k, toLinearMonoidalCat A = C) ↔ TensorCat.IsFusion k C := by
  constructor
  · rintro ⟨A, rfl⟩
    exact TensorCat.IsFusion.of_otherFusionCategory k A.carrier
  · obtain ⟨C⟩ := C
    intro (h : TensorCat.IsFusion k C)
    obtain ⟨_, rfl⟩ : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C› := h.abelian
    let _ := h.rigid.some
    have := TensorCat.IsFusion.toOtherFusionCategory k C
    exact ⟨{ carrier := C }, rfl⟩

end Published3.Links.FusionCategory
