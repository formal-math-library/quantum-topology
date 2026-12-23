import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Tower
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Maps of degree zero in the derived category

The maps of degree zero between two objects of an abelian category in its derived category, with
coefficients in a ring, are those in the abelian category.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.Maps.zeroEquiv`
-/

universe w v u

open CategoryTheory DerivedCategory TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge.Maps

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] (R : Type)
  [CommRing R] [Linear R A] (K : Type) [CommRing K] [Algebra R K] (X Y : A)

/-- The maps of degree zero. -/
def zeroEquiv : K ⊗[R] (X ⟶ Y) ≃ₗ[K] Maps R K X ((singleFunctor A 0).obj Y) 0 :=
  LinearEquiv.baseChange R K _ _
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful (singleFunctor A 0)).homEquiv.trans
        (ShiftedHom.homEquiv (0 : ℤ) rfl)
      map_add' f g := by simp
      map_smul' c f := by simp }

variable {R K X Y}

theorem map_zeroEquiv_tmul {X' Y' : A} (f : X' ⟶ X) (g : Y ⟶ Y') (c : K) (h : X ⟶ Y) :
    map f ((singleFunctor A 0).map g) 0 (zeroEquiv R K X Y (c ⊗ₜ h)) =
      zeroEquiv R K X' Y' (c ⊗ₜ (f ≫ h ≫ g)) := by
  have := ((shiftFunctorZero' (DerivedCategory A) (0 : ℤ) rfl).inv.naturality
    ((singleFunctor A 0).map g)).symm
  simp_all [map, zeroEquiv, ShiftedHom.mk₀]

end StatementNotions.WebsterWilliamson.Edge.Maps
