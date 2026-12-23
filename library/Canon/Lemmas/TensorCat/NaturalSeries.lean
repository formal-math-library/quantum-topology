/-
The power series of natural associators of graded points.
-/
import Canon.Lemmas.TensorCat.GradedPointSeries
import Mathlib.Tactic.LinearCombination

/-!
# Natural associators of graded points

Objects of the same degree are isomorphic, so the power series of a natural associator of the
formal extension of graded points depend on the degrees of the objects alone. If there is only one
degree and the pentagon commutes, the associator is not deformed.

## Main results

* `TensorCat.GradedPt.series_eq_of_natural`: the series depend on the degrees alone.
* `TensorCat.GradedPt.series_eq_one_of_natural`: with one degree they are one.
-/

namespace TensorCat

namespace GradedPt

open CategoryTheory MonoidalCategory FormalExt

universe w u v

variable {k : Type w} [CommRing k] {O : Type u} {M : Type v} [Monoid O] [Monoid M] {deg : O →* M}
  {a : ∀ x y z : GradedPt k deg, of ((x ⊗ y) ⊗ z) ≅ of (x ⊗ (y ⊗ z))}

/-- The power series of a natural associator depend on the degrees of the objects alone. -/
theorem series_eq_of_natural (ha : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg} (f₁ : x₁ ⟶ y₁)
      (f₂ : x₂ ⟶ y₂) (f₃ : x₃ ⟶ y₃), const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (a y₁ y₂ y₃).hom =
        (a x₁ x₂ x₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))) {x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg}
    (h₁ : degree x₁ = degree y₁) (h₂ : degree x₂ = degree y₂) (h₃ : degree x₃ = degree y₃) :
    series (a x₁ x₂ x₃).hom = series (a y₁ y₂ y₃).hom := by
  have h := congrArg series (ha (scalarHom h₁ 1) (scalarHom h₂ 1) (scalarHom h₃ 1))
  simp only [series_comp, series_const, val_tensorHom] at h
  have h1 {x y : GradedPt k deg} (e : degree x = degree y) : val (scalarHom e (1 : k)) = 1 := rfl
  simpa only [h1, mul_one, map_one, one_mul] using h.symm

/-- With one degree the power series of a natural associator are one if the pentagon commutes. -/
theorem series_eq_one_of_natural [Subsingleton M]
    (ha : ∀ {x₁ x₂ x₃ y₁ y₂ y₃ : GradedPt k deg} (f₁ : x₁ ⟶ y₁)
      (f₂ : x₂ ⟶ y₂) (f₃ : x₃ ⟶ y₃), const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (a y₁ y₂ y₃).hom =
        (a x₁ x₂ x₃).hom ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))) (x y z : GradedPt k deg)
    (h : FormalExt.whiskerRight (a x x x).hom x ≫ (a x (x ⊗ x) x).hom ≫
      FormalExt.whiskerLeft x (a x x x).hom = (a (x ⊗ x) x x).hom ≫ (a x x (x ⊗ x)).hom) :
    series (a x y z).hom = 1 := by
  have h1 (p q r : GradedPt k deg) : series (a p q r).hom = series (a x y z).hom :=
    series_eq_of_natural ha (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h2 := congrArg series h
  simp only [series_comp, series_whiskerRight, series_whiskerLeft, h1] at h2
  have h3 := series_hom_mul_inv (a x y z)
  set s := series (a x y z).hom
  set t := series (a x y z).inv
  linear_combination t ^ 2 * h2 - (s - 1) * (1 + s * t) * h3

end GradedPt

end TensorCat
