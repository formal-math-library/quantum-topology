import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products over a noncommutative algebra

For a map of algebras `f : B → A` and an action `g` of `B` on a module `N`, the balanced tensor
product is `A ⊗ N` modulo `a * f b ⊗ n = a ⊗ g b n`. It is the tensor product over `B` of `A`, as a
right module through `f`, with `N`, and it is a left module over `A`.
-/

noncomputable section

namespace Canon

open TensorProduct

universe u v w x

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B]
  [Algebra k B] {N : Type x} [AddCommGroup N] [Module k N]

namespace BalancedTensor

/-- The differences that the balanced tensor product kills. -/
def relations (f : B →ₐ[k] A) (g : B →ₐ[k] Module.End k N) : Submodule k (A ⊗[k] N) :=
  Submodule.span k (Set.range fun p : A × B × N => (p.1 * f p.2.1) ⊗ₜ p.2.2 - p.1 ⊗ₜ g p.2.1 p.2.2)

end BalancedTensor

/-- The tensor product over `B` of `A`, a right module through `f`, with a module `N` on which `B`
acts through `g`. -/
abbrev BalancedTensor (f : B →ₐ[k] A) (g : B →ₐ[k] Module.End k N) : Type (max v x) :=
  (A ⊗[k] N) ⧸ BalancedTensor.relations f g

namespace BalancedTensor

variable (f : B →ₐ[k] A) (g : B →ₐ[k] Module.End k N)

/-- The pure tensors, as a bilinear map. -/
def tmul : A →ₗ[k] N →ₗ[k] BalancedTensor f g :=
  (TensorProduct.mk k A N).compr₂ (relations f g).mkQ

/-- An element of `B` moves across a pure tensor. -/
lemma tmul_mul (a : A) (b : B) (n : N) : tmul f g (a * f b) n = tmul f g a (g b n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, b, n), rfl⟩)

variable {f g}

/-- The pure tensors span. -/
lemma induction {motive : BalancedTensor f g → Prop} (zero : motive 0)
    (pure : ∀ a n, motive (tmul f g a n)) (add : ∀ p q, motive p → motive q → motive (p + q))
    (p : BalancedTensor f g) : motive p := by
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ p
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a n => exact pure a n
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map of a balanced bilinear map. -/
def lift (h : A →ₗ[k] N →ₗ[k] V) (hb : ∀ a b n, h (a * f b) n = h a (g b n)) :
    BalancedTensor f g →ₗ[k] V :=
  (relations f g).liftQ (TensorProduct.lift h) (Submodule.span_le.2 <| by
    rintro _ ⟨⟨a, b, n⟩, rfl⟩
    simp [hb])

/-- The value of a lifted map on a pure tensor. -/
@[simp] lemma lift_tmul (h : A →ₗ[k] N →ₗ[k] V) (hb : ∀ a b n, h (a * f b) n = h a (g b n))
    (a : A) (n : N) : lift h hb (tmul f g a n) = h a n :=
  TensorProduct.lift.tmul a n

/-- A linear map out of the balanced tensor product is determined by the pure tensors. -/
lemma hom_ext {p q : BalancedTensor f g →ₗ[k] V}
    (h : ∀ a n, p (tmul f g a n) = q (tmul f g a n)) : p = q :=
  LinearMap.ext fun t => induction (motive := fun t => p t = q t) (by simp) h
    (fun s t hs ht => by simp only [map_add, hs, ht]) t

variable (f g) in
/-- Multiplication of the first factor on the left. -/
def mulLeft : A →ₐ[k] Module.End k (BalancedTensor f g) :=
  AlgHom.ofLinearMap
    { toFun := fun a => lift ((tmul f g).comp (LinearMap.mulLeft k a))
        fun a' b n => by simp [← mul_assoc, tmul_mul]
      map_add' := fun a a' => hom_ext fun c n => by
        show tmul f g ((a + a') * c) n = tmul f g (a * c) n + tmul f g (a' * c) n
        rw [add_mul, map_add, LinearMap.add_apply]
      map_smul' := fun r a => hom_ext fun c n => by
        show tmul f g ((r • a) * c) n = r • tmul f g (a * c) n
        rw [smul_mul_assoc, _root_.map_smul, LinearMap.smul_apply] }
    (hom_ext fun c n => by
      show tmul f g (1 * c) n = tmul f g c n
      rw [one_mul])
    fun a a' => hom_ext fun c n => by
      show tmul f g (a * a' * c) n = tmul f g (a * (a' * c)) n
      rw [mul_assoc]

/-- The left multiplication on a pure tensor. -/
@[simp] lemma mulLeft_tmul (a a' : A) (n : N) :
    mulLeft f g a (tmul f g a' n) = tmul f g (a * a') n :=
  rfl

/-- The balanced tensor product of finite modules is finite. -/
instance [Module.Finite k A] [Module.Finite k N] : Module.Finite k (BalancedTensor f g) :=
  Module.Finite.quotient k (relations f g)

end BalancedTensor

end Canon

end
