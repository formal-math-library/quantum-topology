/-
The algebra `k × k`, the diagonal section of its multiplication and a module of odd dimension.
-/
import Canon.Lemmas.Monoidal.ModuleMonObj
import Canon.TensorCat.LocalModule
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Prod

/-!
# The algebra of pairs

The pairs of elements of a field `k` form a commutative separable algebra in the category of vector
spaces over `k`.  Its first factor is a module over it.

## Main definitions

* `Published3.SquareAlgebra.square k`: the algebra `k × k`.
* `Published3.SquareAlgebra.diagonal k`: the section of its multiplication that commutes with the
  left and the right action.
* `Published3.SquareAlgebra.firstFactor k`: the first factor as a local module.
-/

namespace Published3.SquareAlgebra

open CategoryTheory MonoidalCategory MonObj TensorCat TensorProduct

variable (k : Type) [Field k]

attribute [local instance] moduleMonObj

/-- The algebra `k × k`. -/
abbrev square : ModuleCat.{0} k :=
  ModuleCat.of k (k × k)

/-- The algebra `k × k` is commutative. -/
theorem isCommMonObj_square : IsCommMonObj (square k) :=
  ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)⟩

/-- The section of the multiplication of `k × k` that takes `a` to
`a (1, 0) ⊗ (1, 0) + a (0, 1) ⊗ (0, 1)`. -/
noncomputable def diagonal : square k ⟶ square k ⊗ square k :=
  ModuleCat.ofHom ((TensorProduct.mk k (k × k) (k × k)).flip (1, 0) ∘ₗ
      LinearMap.mulRight k (1, 0) +
    (TensorProduct.mk k (k × k) (k × k)).flip (0, 1) ∘ₗ LinearMap.mulRight k (0, 1))

/-- The value of the diagonal section. -/
theorem diagonal_apply (a : k × k) :
    (diagonal k).hom a = (a * (1, 0)) ⊗ₜ[k] ((1, 0) : k × k) + (a * (0, 1)) ⊗ₜ[k] (0, 1) :=
  rfl

/-- The diagonal section is a section of the multiplication. -/
theorem diagonal_mul : diagonal k ≫ μ[square k] = 𝟙 (square k) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change a * (1, 0) * (1, 0) + a * (0, 1) * (0, 1) = a
  ext <;> simp

/-- The diagonal section commutes with the left action. -/
theorem diagonal_mul_left : square k ◁ diagonal k ≫ (α_ _ _ _).inv ≫ μ[square k] ▷ square k =
    μ[square k] ≫ diagonal k := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
  change (μ[square k] ▷ square k).hom ((α_ (square k) (square k) (square k)).inv.hom
    (a ⊗ₜ[k] (diagonal k).hom b)) = (diagonal k).hom (a * b)
  rw [diagonal_apply, TensorProduct.tmul_add, map_add, map_add, diagonal_apply,
    _root_.mul_assoc, _root_.mul_assoc]
  rfl

/-- The diagonal section commutes with the right action. -/
theorem diagonal_mul_right : diagonal k ▷ square k ≫ (α_ _ _ _).hom ≫ square k ◁ μ[square k] =
    μ[square k] ≫ diagonal k := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
  change (square k ◁ μ[square k]).hom ((α_ (square k) (square k) (square k)).hom.hom
    ((diagonal k).hom a ⊗ₜ[k] b)) = (diagonal k).hom (a * b)
  have h₁ : ((1, 0) : k × k) * b = b.1 • (1, 0) := by ext <;> simp
  have h₂ : ((0, 1) : k × k) * b = b.2 • (0, 1) := by ext <;> simp
  have h₃ : a * b * (1, 0) = b.1 • (a * (1, 0)) := by ext <;> simp [mul_comm]
  have h₄ : a * b * (0, 1) = b.2 • (a * (0, 1)) := by ext <;> simp [mul_comm]
  rw [diagonal_apply, TensorProduct.add_tmul, map_add, map_add, diagonal_apply, h₃, h₄,
    TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← h₁, ← h₂]
  rfl

/-- The first factor of `k × k` as a module: the pair `a` acts on `k` by multiplication with its
first entry. -/
noncomputable def firstFactor : LocalMod (square k) where
  X := ModuleCat.of k k
  act := ModuleCat.ofHom (LinearMap.mul' k k ∘ₗ
    TensorProduct.map LinearMap.id (LinearMap.fst k k k))
  act_one := ModuleCat.hom_ext (TensorProduct.ext' fun c r => by
    change c * (algebraMap k (k × k) r).1 = r • c
    simp [mul_comm])
  act_mul := ModuleCat.hom_ext (TensorProduct.ext_threefold' fun c a b => by
    change c * (a.1 * b.1) = c * a.1 * b.1
    rw [_root_.mul_assoc])
  act_local := by
    rw [SymmetricCategory.symmetry_assoc]

end Published3.SquareAlgebra
