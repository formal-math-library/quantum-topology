import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The constraints given by an associator and an `R`-matrix

A series `Φ` in `U(g)^{⊗3}[[ℏ]]` acts on triple tensor products of topologically free modules and
`exp (ℏt/2)`, followed by the flip, maps `V ⊗ W` to `W ⊗ V`. We record when these maps make the
category of topologically free modules a braided monoidal category.
-/

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The series `exp (ℏ t₁₂ / 2)` in `U(g)^{⊗2}[[ℏ]]`.

-/
def halfExp [Algebra ℚ k] (t : g ⊗[k] g) : PowerSeries (EnvelopingPower k g 2) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ k (((1 : ℚ) / 2) ^ m / m.factorial) • EnvelopingPower.placeTwo 0 1 t ^ m

namespace TopologicallyFreeModule

/-- The action of `g` on the first factor of `(V ⊗ W)[[ℏ]]`. -/
def actionFirst (X Y : TopologicallyFreeModule k g) :
    g →ₗ⁅k⁆ PowerSeries (Module.End k (X.space ⊗[k] Y.space)) :=
  (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space)).toLieHom.comp X.action

/-- The action of `g` on the second factor of `(V ⊗ W)[[ℏ]]`. -/
def actionSecond (X Y : TopologicallyFreeModule k g) :
    g →ₗ⁅k⁆ PowerSeries (Module.End k (X.space ⊗[k] Y.space)) :=
  (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space)).toLieHom.comp Y.action

theorem coeff_actionFirst (X Y : TopologicallyFreeModule k g) (x : g) (N : ℕ) :
    PowerSeries.coeff N (actionFirst X Y x) = (X.actionSeries x N).rTensor Y.space := by
  simp [actionFirst, PowerSeries.mapAlgHom_apply, actionSeries]
  rfl

theorem coeff_actionSecond (X Y : TopologicallyFreeModule k g) (x : g) (N : ℕ) :
    PowerSeries.coeff N (actionSecond X Y x) = (Y.actionSeries x N).lTensor X.space := by
  simp [actionSecond, PowerSeries.mapAlgHom_apply, actionSeries]
  rfl

theorem commute_actionFirst_actionSecond (X Y : TopologicallyFreeModule k g) (x y : g) :
    Commute (actionFirst X Y x) (actionSecond X Y y) :=
  commute_rTensor_lTensor _ _

variable (X Y Z : TopologicallyFreeModule k g)

/-- The action of `U(g)^{⊗2}` on `(V ⊗ W)[[ℏ]]`, a leg on each factor. -/
def pairAction :
    EnvelopingPower k g 2 →ₐ[k] PowerSeries (Module.End k (X.space ⊗[k] Y.space)) :=
  EnvelopingPower.lift ![actionFirst X Y, actionSecond X Y] fun i j h x y ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact commute_actionFirst_actionSecond X Y x y
    · exact (commute_actionFirst_actionSecond X Y y x).symm
    · exact absurd rfl h

/-- The three legs of the action on `((U ⊗ V) ⊗ W)[[ℏ]]`. -/
def tripleLegs : Fin 3 → g →ₗ⁅k⁆
    PowerSeries (Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)) :=
  ![(PowerSeries.mapAlgHom
      (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space)).toLieHom.comp (actionFirst X Y),
    (PowerSeries.mapAlgHom
      (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space)).toLieHom.comp (actionSecond X Y),
    (PowerSeries.mapAlgHom
      (Module.End.lTensorAlgHom k Z.space (X.space ⊗[k] Y.space))).toLieHom.comp Z.action]

/-- The action of `U(g)^{⊗3}` on `((U ⊗ V) ⊗ W)[[ℏ]]`, a leg on each factor. -/
def tripleAction : EnvelopingPower k g 3 →ₐ[k]
    PowerSeries (Module.End k ((X.space ⊗[k] Y.space) ⊗[k] Z.space)) :=
  EnvelopingPower.lift (tripleLegs X Y Z) fun i j h x y ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact (commute_actionFirst_actionSecond X Y x y).map
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space))
    · exact commute_rTensor_lTensor _ _
    · exact (commute_actionFirst_actionSecond X Y y x).symm.map
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (X.space ⊗[k] Y.space) Z.space))
    · exact absurd rfl h
    · exact commute_rTensor_lTensor _ _
    · exact (commute_rTensor_lTensor _ _).symm
    · exact (commute_rTensor_lTensor _ _).symm
    · exact absurd rfl h

/-- The value of an `ℏ`-adic extension: the series `Σ ℏⁱ a(uᵢ)` for `u = Σ ℏⁱ uᵢ`. -/
def actSeries {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (a : A →ₐ[k] PowerSeries B) (u : PowerSeries A) (N : ℕ) : B :=
  ∑ p ∈ Finset.antidiagonal N, PowerSeries.coeff p.2 (a (PowerSeries.coeff p.1 u))

/-- The map `((U ⊗ V) ⊗ W)[[ℏ]] → (U ⊗ (V ⊗ W))[[ℏ]]` given by the action of `Φ`. -/
def associatorSeries (Φ : PowerSeries (EnvelopingPower k g 3)) (N : ℕ) :
    (X.space ⊗[k] Y.space) ⊗[k] Z.space →ₗ[k] X.space ⊗[k] (Y.space ⊗[k] Z.space) :=
  (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap.comp
    (actSeries (tripleAction X Y Z) Φ N)

/-- The map `(V ⊗ W)[[ℏ]] → (W ⊗ V)[[ℏ]]` given by the action of `R` followed by the flip. -/
def braidingSeries (R : PowerSeries (EnvelopingPower k g 2)) (N : ℕ) :
    X.space ⊗[k] Y.space →ₗ[k] Y.space ⊗[k] X.space :=
  (TensorProduct.comm k X.space Y.space).toLinearMap.comp (actSeries (pairAction X Y) R N)

end TopologicallyFreeModule

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]

open TopologicallyFreeModule in
/-- Over a field `k` of characteristic zero: the action of `Φ`, as associativity constraint, and the
action of `R` followed by the flip, as braiding, make the category of topologically free modules
with its tensor product and unit a braided monoidal category.


-/
def IsBraidedMonoidalPair [CharZero k] (Φ : PowerSeries (EnvelopingPower k g 3))
    (R : PowerSeries (EnvelopingPower k g 2)) : Prop :=
  ∃ (α : ∀ X Y Z : TopologicallyFreeModule k g, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z))
    (c : ∀ X Y : TopologicallyFreeModule k g, tensor X Y ≅ tensor Y X)
    (M : MonoidalCategory (TopologicallyFreeModule k g))
    (B : @BraidedCategory (TopologicallyFreeModule k g) _ M),
    (∀ X Y Z, (α X Y Z).hom.series = associatorSeries X Y Z Φ) ∧
      (∀ X Y, (c X Y).hom.series = braidingSeries X Y R) ∧
      M.toMonoidalCategoryStruct = tensorStruct α ∧
      ∀ X Y, HEq (B.braiding X Y) (c X Y)

end Canon.FiniteType
