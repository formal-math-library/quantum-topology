import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.LinearAlgebra.Pi

/-!
# Maps from objects whose values are sums of shifts

Let a linear functor `c` that commutes with shifts have the left adjoint `e`, and let the value of
`c` at `F` be the sum of shifts of `N`.  The maps from `F` to the objects on which `c` is bijective
are families of maps from shifts of `e N`.

## Main results

* `MainEquivalence.nonempty_linearEquiv_pi_of_isColimit`
-/

open CategoryTheory Limits

namespace MainEquivalence

variable {K C D : Type*} [CommRing K] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear K C] [Linear K D] [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear K]

/-- Maps between shifts of two objects are maps to a shift. -/
theorem nonempty_linearEquiv_shift (X Z : C) (m n : ℤ) :
    Nonempty ((X⟦n⟧ ⟶ Z⟦m⟧) ≃ₗ[K] (X ⟶ Z⟦m - n⟧)) := by
  let S := shiftFunctor C (-n)
  exact ⟨.ofBijective (S.mapLinearMap K) ⟨S.map_injective, S.map_surjective⟩ ≪≫ₗ Linear.homCongr K
    (shiftShiftNeg X n) ((shiftFunctorAdd' C m (-n) (m - n) (sub_eq_add_neg m n).symm).symm.app Z)⟩

/-- **Maps from an object whose value is a sum of shifts** of `N` to the objects on which a right
adjoint is bijective are families of maps from shifts of the image of `N`. -/
theorem nonempty_linearEquiv_pi_of_isColimit {e : C ⥤ D} {c : D ⥤ C} (adj : e ⊣ c) [c.Additive]
    [c.Linear K] [c.CommShift ℤ] {F y : D} {N : C} {J : Type*} {ν : J → ℤ}
    {i : ∀ j, N⟦ν j⟧ ⟶ c.obj F} (hi : IsColimit (Cofan.mk _ i)) {m : ℤ}
    (h : Function.Bijective (c.map : (F ⟶ y⟦m⟧) → _)) :
    Nonempty ((F ⟶ y⟦m⟧) ≃ₗ[K] ∀ j, e.obj N ⟶ y⟦m - ν j⟧) := by
  let a : (F ⟶ y⟦m⟧) ≃ₗ[K] (c.obj F ⟶ (c.obj y)⟦m⟧) := .ofBijective (c.mapLinearMap K) h ≪≫ₗ
    Linear.homCongr K (Iso.refl _) ((c.commShiftIso m).app y)
  let b : (c.obj F ⟶ (c.obj y)⟦m⟧) ≃ₗ[K] ∀ j, N⟦ν j⟧ ⟶ (c.obj y)⟦m⟧ :=
    .ofBijective (LinearMap.pi fun j => Linear.leftComp K _ (i j))
      ⟨fun f g hfg => Cofan.IsColimit.hom_ext hi _ _ (congrFun hfg), fun f =>
        ⟨Cofan.IsColimit.desc hi f, funext fun j => Cofan.IsColimit.fac hi f j⟩⟩
  let t (m : ℤ) : (e.obj N ⟶ y⟦m⟧) ≃ₗ[K] (N ⟶ (c.obj y)⟦m⟧) :=
    .ofBijective (Linear.leftComp K _ (adj.unit.app N) ∘ₗ c.mapLinearMap K)
      ((funext (adj.homEquiv_unit N (y⟦m⟧)) : ⇑(adj.homEquiv N (y⟦m⟧)) = _) ▸
        (adj.homEquiv N (y⟦m⟧)).bijective) ≪≫ₗ
      Linear.homCongr K (Iso.refl _) ((c.commShiftIso m).app y)
  exact ⟨a ≪≫ₗ b ≪≫ₗ .piCongrRight fun j =>
    (nonempty_linearEquiv_shift N (c.obj y) m (ν j)).some ≪≫ₗ (t _).symm⟩

end MainEquivalence
