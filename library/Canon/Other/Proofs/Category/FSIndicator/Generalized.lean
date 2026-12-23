import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

/-!
# Generalized Frobenius–Schur indicators

For an object `X` of the Drinfeld centre of a linear pivotal category `C` and an object `V` of
`C`, the morphisms `X ⟶ V^⊗n` of `C` carry two rotations: a factor is bent around, passing `X`
by the half-braiding. The traces of their powers are the generalized indicators.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of the morphisms `X ⟶ V^⊗n` that takes the first tensor factor to the last
place: add a strand `V` behind `X`, let it cross to the front by the inverse half-braiding, and
close up the leading factor `V` on the left. For `n = 0` it puts a loop `V` around `X`. -/
def rotateForward (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    Module.End k (X.1 ⟶ tensorPow V n) where
  toFun f := leftPartialTrace V ((X.2.β V).inv ≫ f ▷ V ≫ (tensorPowSuccIso V n).hom)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

/-- The rotation of the morphisms `X ⟶ V^⊗n` in the other direction, which takes the last tensor
factor to the first place by the half-braiding and the right closure. -/
def rotateBackward (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    Module.End k (X.1 ⟶ tensorPow V n) where
  toFun f := rightPartialTrace V ((X.2.β V).hom ≫ V ◁ f ≫ (tensorPowSuccIso V n).inv)
  map_add' f g := by simp [rightPartialTrace]
  map_smul' r f := by simp [rightPartialTrace]

/-- Rotation by `l` steps: forwards for `l ≥ 0`, backwards for `l < 0`. -/
def rotationPow (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    ℤ → Module.End k (X.1 ⟶ tensorPow V n)
  | (j : ℕ) => rotateForward k X V n ^ j
  | Int.negSucc j => rotateBackward k X V n ^ (j + 1)

/-- The generalized Frobenius–Schur indicator `ν^X_{m,l}(V)` of an object `V` of a pivotal
category, for an object `X` of the Drinfeld centre and integers `m` and `l`: the trace of the
`l`-fold rotation of the morphisms from `X` to the `m`-th tensor power of `V`, a negative power
being a power of the dual.


-/
noncomputable def generalizedIndicator (X : DrinfeldCenter C) (V : C) : ℤ → ℤ → k
  | (n : ℕ), l => LinearMap.trace k _ (rotationPow k X V n l)
  | Int.negSucc n, l => LinearMap.trace k _ (rotationPow k X (Vᘁ : C) (n + 1) (-l))

end Canon
