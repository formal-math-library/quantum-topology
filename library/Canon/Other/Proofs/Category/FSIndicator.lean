import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Simple
import Mathlib.Order.Lattice.Nat
import Mathlib.LinearAlgebra.Trace

/-!
# Higher Frobenius–Schur indicators and the Frobenius–Schur exponent

In a linear pivotal category the morphisms `𝟙_ C ⟶ V^⊗n` are permuted by rotation: the first
tensor factor is bent around and becomes the last one, the pivotal structure identifying `Vᘁᘁ`
with `V`. The `n`-th Frobenius–Schur indicator of `V` is the trace of this rotation.

Here `Xᘁ` is Mathlib's right dual, with `η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and
`ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- Bend the first factor of a morphism `𝟙_ C ⟶ V ⊗ W` around to become the last one: create a
pair `Vᘁ`, `Vᘁᘁ`, insert the morphism between them, evaluate `Vᘁ` against `V`, and return from
`Vᘁᘁ` to `V` by the inverse pivotal isomorphism. -/
def rotateHom {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : 𝟙_ C ⟶ W ⊗ V :=
  η_ Vᘁ (Vᘁ)ᘁ ≫ Vᘁ ◁ ((λ_ (Vᘁ)ᘁ).inv ≫ f ▷ (Vᘁ)ᘁ ≫ (α_ V W (Vᘁ)ᘁ).hom) ≫
    (α_ Vᘁ V (W ⊗ (Vᘁ)ᘁ)).inv ≫ ε_ V Vᘁ ▷ (W ⊗ (Vᘁ)ᘁ) ≫ (λ_ _).hom ≫
      W ◁ (PivotalCategory.pivotalIso V).inv

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Rotation as a linear map. -/
@[simps]
def rotateHomLinear (V W : C) : (𝟙_ C ⟶ V ⊗ W) →ₗ[k] (𝟙_ C ⟶ W ⊗ V) where
  toFun := rotateHom
  map_add' f g := by
    simp [rotateHom, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r f := by simp [rotateHom]

/-- The endomorphism `E^(n)_V` of the morphisms from the unit to `V^⊗n`: rotation by one tensor
factor, which takes the first factor to the last place, followed by the canonical rebracketing.


-/
def fsEndo (V : C) : ∀ n : ℕ, Module.End k (𝟙_ C ⟶ tensorPow V n)
  | 0 => LinearMap.id
  | n + 1 => (Linear.rightComp k _ (tensorPowSuccIso V n).hom).comp
      (rotateHomLinear k V (tensorPow V n))

/-- The `n`-th Frobenius–Schur indicator `ν_n(V)`: the trace of the rotation endomorphism
`E^(n)_V`.


-/
noncomputable def fsIndicator (V : C) (n : ℕ) : k :=
  LinearMap.trace k _ (fsEndo k V n)

/-- The Frobenius–Schur exponent: the least `n ≥ 1` at which the indicator of every simple
object equals its dimension.


-/
noncomputable def fsExponent (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ∀ X : C, Simple X → fsIndicator k X n • 𝟙 (𝟙_ C) = catDim X}

end Canon
