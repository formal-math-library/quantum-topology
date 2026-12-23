/-
Over the unit from both sides, Frobenius algebras over a pair are Frobenius algebras.
-/
import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra
import Canon.Lemmas.TensorCat.UnitBimoduleWalls

/-!
# Frobenius algebras over two units

A Frobenius algebra of a braided category over the pair of two copies of the unit is nothing but a
Frobenius algebra.

## Main definitions

* `SharedLemmasB.overUnitsEquiv`: this bijection.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

namespace SharedLemmasB

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- The structure of a Frobenius object of a Frobenius algebra. -/
abbrev frobeniusObj (A : FrobeniusAlgebraIn E) : FrobeniusObj A.Q where
  one := A.v
  mul := A.w'
  one_mul := A.unit.1
  mul_one := A.unit.2
  mul_assoc := A.assoc
  counit := A.v'
  comul := A.w
  counit_comul := A.counit.1
  comul_counit := A.counit.2
  comul_assoc := A.coassoc.symm
  mul_comul := A.frobenius.2
  mul_comul' := A.frobenius.1.symm

variable [BraidedCategory E]

/-- **The Frobenius algebras over two copies of the unit are the Frobenius algebras.** -/
def overUnitsEquiv : FrobeniusAlgebraOver (𝟙_ E) (𝟙_ E) ≃ FrobeniusAlgebraIn E where
  toFun F :=
    { Q := F.obj
      v := η[F.obj]
      v' := ε[F.obj]
      w := Δ[F.obj]
      w' := μ[F.obj]
      frobenius := ⟨(FrobeniusObj.mul_comul' F.obj).symm, FrobeniusObj.mul_comul F.obj⟩
      counit := ⟨ComonObj.counit_comul F.obj, ComonObj.comul_counit F.obj⟩
      unit := ⟨MonObj.one_mul F.obj, MonObj.mul_one F.obj⟩
      coassoc := (ComonObj.comul_assoc F.obj).symm
      assoc := MonObj.mul_assoc F.obj }
  invFun A :=
    letI := frobeniusObj A
    UnitBimoduleWalls.over A.Q
  left_inv F := by
    obtain ⟨X, P, h1, h2, h3, h4⟩ := F
    have hl := UnitBimoduleWalls.bimodule_actLeft P
    have hr := UnitBimoduleWalls.bimodule_actRight P
    obtain ⟨l, r, _, _, _, _, _⟩ := P
    obtain rfl : l = (λ_ X).hom := hl
    obtain rfl : r = (ρ_ X).hom := hr
    rfl
  right_inv _ := rfl

end SharedLemmasB
