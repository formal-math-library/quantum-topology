import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Simplices of a pushout along a monomorphism

In a pushout square of simplicial sets whose first map `t` is a monomorphism, each simplex comes
from one of the two parts, and two simplices of the part `X₂` are identified exactly when they are
equal or come from two simplices of `X₁` with the same image in `X₃`.

## Main results

* `Published3.exists_app_eq_of_isPushout`: every simplex of a pushout comes from one of its parts.
* `Published3.app_eq_app_iff_of_isPushout`: which simplices of a part are identified.
-/

universe u

open CategoryTheory Limits Simplicial

namespace Published3

/-- In a pushout square of types whose first map `t` is injective, two points of `X₂` have the
same image exactly when they are equal or come from two points of `X₁` with the same image in
`X₃`. -/
theorem eq_iff_of_isPushout_types {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPushout t l r b) (ht : Function.Injective t) (x y : X₂) :
    r x = r y ↔ x = y ∨ ∃ z w : X₁, l z = l w ∧ x = t z ∧ y = t w := by
  have : Mono t := (mono_iff_injective t).2 ht
  let e := IsColimit.coconePointUniqueUpToIso h.isColimit (Types.Pushout.isColimitCocone t l)
  have he : ∀ z, e.hom (r z) = Types.Pushout.inl t l z := fun z ↦
    ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom h.isColimit
      (Types.Pushout.isColimitCocone t l) WalkingSpan.left) z
  have hi : Function.Injective e.hom := e.toEquiv.injective
  refine (hi.eq_iff (a := r x) (b := r y)).symm.trans ?_
  rw [he, he]
  refine (Types.Pushout.quot_mk_eq_iff t l (Sum.inl x) (Sum.inl y)).trans ?_
  rw [Types.Pushout.inl_rel'_inl_iff]
  simp only [exists_prop]

variable {X₁ X₂ X₃ X₄ : SSet.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- Every simplex of a pushout of simplicial sets comes from one of its two parts. -/
theorem exists_app_eq_of_isPushout (h : IsPushout t l r b) {m : SimplexCategoryᵒᵖ}
    (z : X₄.obj m) : (∃ x, r.app m x = z) ∨ ∃ y, b.app m y = z :=
  Types.eq_or_eq_of_isPushout (h.map ((evaluation _ _).obj m)) z

/-- In a pushout square of simplicial sets whose first map `t` is a monomorphism, two simplices of
`X₂` have the same image exactly when they are equal or come from two simplices of `X₁` with the
same image in `X₃`. -/
theorem app_eq_app_iff_of_isPushout (h : IsPushout t l r b) [Mono t] {m : SimplexCategoryᵒᵖ}
    (x y : X₂.obj m) :
    r.app m x = r.app m y ↔
      x = y ∨ ∃ z w : X₁.obj m, l.app m z = l.app m w ∧ x = t.app m z ∧ y = t.app m w :=
  eq_iff_of_isPushout_types (h.map ((evaluation _ _).obj m))
    ((mono_iff_injective _).1 inferInstance) x y

/-- In a pushout square of simplicial sets whose first map `t` is a monomorphism, a simplex of
`X₂` and a simplex of `X₃` have the same image exactly when they come from one simplex of `X₁`. -/
theorem app_eq_app_iff_of_isPushout' (h : IsPushout t l r b) [Mono t] {m : SimplexCategoryᵒᵖ}
    (x : X₂.obj m) (y : X₃.obj m) :
    r.app m x = b.app m y ↔ ∃ z : X₁.obj m, t.app m z = x ∧ l.app m z = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (h.map ((evaluation _ _).obj m)).isColimit
    ((mono_iff_injective _).1 inferInstance) x y

end Published3
