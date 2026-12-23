/-
The reflection equation and the cross relation in braided form; restriction of units.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Reflection and cross relations in braided form

Let `D` be an algebra, `R` an endomorphism of `V ⊗ V` and `A`, `B` elements of `End V ⊗ D`. With
`c = τ ∘ R`, the reflection equation of `A` becomes `c A c A = A c A c` and the cross relation of
`(A, B)` becomes `c B c A = A c B c⁻¹`, for `A`, `B` on the second leg, in any algebra that
`End (V ⊗ V) ⊗ D` maps to (`map_reflection`, `map_cross`).

Units that commute with a family of operators restrict to their common eigenspaces, in particular
to invariants (`unitsRestrict`).
-/

open TensorProduct

namespace EllipticLeg

section Monoid

variable {G : Type*} [Monoid G] {τ R R' a₁ a₂ b₁ b₂ : G}

/-- The reflection equation `R₂₁ a₁ R a₂ = a₂ R₂₁ a₁ R` becomes `c a₂ c a₂ = a₂ c a₂ c` for
`c = τ R`, when the flip `τ` exchanges `a₁` and `a₂`. -/
theorem braided_reflection (hτ : τ * τ = 1) (ha : τ * a₂ = a₁ * τ)
    (h : τ * R * τ * a₁ * R * a₂ = a₂ * (τ * R * τ) * a₁ * R) :
    τ * R * a₂ * (τ * R) * a₂ = a₂ * (τ * R) * a₂ * (τ * R) := by
  have e : τ * R * a₂ * (τ * R) = τ * R * τ * a₁ * R := by
    calc τ * R * a₂ * (τ * R) = τ * R * (τ * τ) * a₂ * (τ * R) := by rw [hτ, mul_one]
      _ = τ * R * τ * (τ * a₂) * τ * R := by simp only [mul_assoc]
      _ = τ * R * τ * a₁ * (τ * τ) * R := by rw [ha]; simp only [mul_assoc]
      _ = τ * R * τ * a₁ * R := by rw [hτ, mul_one]
  calc τ * R * a₂ * (τ * R) * a₂ = τ * R * τ * a₁ * R * a₂ := by rw [e]
    _ = a₂ * (τ * R * τ * a₁ * R) := by rw [h]; simp only [mul_assoc]
    _ = a₂ * (τ * R * a₂ * (τ * R)) := by rw [e]
    _ = a₂ * (τ * R) * a₂ * (τ * R) := by simp only [mul_assoc]

/-- The cross relation `R₂₁ b₁ R a₂ = a₂ R₂₁ b₁ R₂₁⁻¹` becomes `c b₂ c a₂ = a₂ c b₂ c⁻¹` for
`c = τ R` with inverse `R' τ`, when the flip `τ` exchanges `b₁` and `b₂`. -/
theorem braided_cross (hτ : τ * τ = 1) (hb : τ * b₂ = b₁ * τ)
    (h : τ * R * τ * b₁ * R * a₂ = a₂ * (τ * R * τ) * b₁ * (τ * R' * τ)) :
    τ * R * b₂ * (τ * R) * a₂ = a₂ * (τ * R) * b₂ * (R' * τ) := by
  have e₁ : τ * R * b₂ * (τ * R) = τ * R * τ * b₁ * R := by
    calc τ * R * b₂ * (τ * R) = τ * R * (τ * τ) * b₂ * (τ * R) := by rw [hτ, mul_one]
      _ = τ * R * τ * (τ * b₂) * τ * R := by simp only [mul_assoc]
      _ = τ * R * τ * b₁ * (τ * τ) * R := by rw [hb]; simp only [mul_assoc]
      _ = τ * R * τ * b₁ * R := by rw [hτ, mul_one]
  have e₂ : τ * R * τ * b₁ * (τ * R' * τ) = τ * R * b₂ * (R' * τ) := by
    calc τ * R * τ * b₁ * (τ * R' * τ) = τ * R * τ * (b₁ * τ) * (R' * τ) := by
          simp only [mul_assoc]
      _ = τ * R * (τ * τ) * b₂ * (R' * τ) := by rw [← hb]; simp only [mul_assoc]
      _ = τ * R * b₂ * (R' * τ) := by rw [hτ, mul_one]
  calc τ * R * b₂ * (τ * R) * a₂ = τ * R * τ * b₁ * R * a₂ := by rw [e₁]
    _ = a₂ * (τ * R * τ * b₁ * (τ * R' * τ)) := by rw [h]; simp only [mul_assoc]
    _ = a₂ * (τ * R * b₂ * (R' * τ)) := by rw [e₂]
    _ = a₂ * (τ * R) * b₂ * (R' * τ) := by simp only [mul_assoc]

end Monoid

section Legs

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] {D : Type*} [Ring D]
  [Algebra k D] {S : Type*} [Ring S] [Algebra k S]

variable (k V D) in
/-- `End V ⊗ D → End (V ⊗ V) ⊗ D`, acting on the first leg. -/
noncomputable def firstLeg :
    Module.End k V ⊗[k] D →ₐ[k] Module.End k (V ⊗[k] V) ⊗[k] D :=
  Algebra.TensorProduct.map (Module.End.rTensorAlgHom k V V) (AlgHom.id k D)

variable (k V D) in
/-- `End V ⊗ D → End (V ⊗ V) ⊗ D`, acting on the second leg. -/
noncomputable def secondLeg :
    Module.End k V ⊗[k] D →ₐ[k] Module.End k (V ⊗[k] V) ⊗[k] D :=
  Algebra.TensorProduct.map (Module.End.lTensorAlgHom k V V) (AlgHom.id k D)

/-- The flip of `V ⊗ V` is an involution. -/
theorem flip_mul_flip :
    ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) *
      (TensorProduct.comm k V V).toLinearMap = 1 := by
  ext
  simp

/-- The flip carries the second leg to the first. -/
theorem flip_mul_secondLeg (a : Module.End k V ⊗[k] D) :
    ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) ⊗ₜ[k] (1 : D) *
        secondLeg k V D a =
      firstLeg k V D a *
        ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) ⊗ₜ[k] (1 : D) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f d =>
    have e : ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) *
        LinearMap.lTensor V f = LinearMap.rTensor V f *
          (TensorProduct.comm k V V).toLinearMap := by
      ext
      simp
    rw [firstLeg, secondLeg, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] d) e
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]

/-- Under an algebra map out of `End (V ⊗ V) ⊗ D`, a solution of the reflection equation
satisfies `c A c A = A c A c`, with `c = τ R` and `A` on the second leg. -/
theorem map_reflection (Φ : Module.End k (V ⊗[k] V) ⊗[k] D →ₐ[k] S)
    (R : Module.End k (V ⊗[k] V)) (A : Module.End k V ⊗[k] D)
    (hA : ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] (1 : D) * firstLeg k V D A *
          R ⊗ₜ[k] 1 * secondLeg k V D A =
      secondLeg k V D A * ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1 * firstLeg k V D A * R ⊗ₜ[k] 1) :
    Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) * Φ (secondLeg k V D A) *
        Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) * Φ (secondLeg k V D A) =
      Φ (secondLeg k V D A) * Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) *
        Φ (secondLeg k V D A) * Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) := by
  set τ := (Algebra.TensorProduct.includeLeft : _ →ₐ[k] Module.End k (V ⊗[k] V) ⊗[k] D)
    ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) with hτ
  have key := congrArg Φ (braided_reflection (τ := τ) (R := R ⊗ₜ[k] (1 : D))
    (a₁ := firstLeg k V D A) (a₂ := secondLeg k V D A)
    (by rw [hτ, ← map_mul, flip_mul_flip, map_one]) (flip_mul_secondLeg A)
    (by simpa [hτ, Algebra.TensorProduct.tmul_mul_tmul] using hA))
  simpa [hτ, Algebra.TensorProduct.tmul_mul_tmul] using key

/-- Under an algebra map out of `End (V ⊗ V) ⊗ D`, the cross relation becomes
`c B c A = A c B c⁻¹`, with `c = τ R`, `c⁻¹ = R' τ` and `A`, `B` on the second leg. -/
theorem map_cross (Φ : Module.End k (V ⊗[k] V) ⊗[k] D →ₐ[k] S)
    (R R' : Module.End k (V ⊗[k] V)) (A B : Module.End k V ⊗[k] D)
    (hAB : ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] (1 : D) * firstLeg k V D B *
          R ⊗ₜ[k] 1 * secondLeg k V D A =
      secondLeg k V D A * ((TensorProduct.comm k V V).toLinearMap * R *
        (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1 * firstLeg k V D B *
          ((TensorProduct.comm k V V).toLinearMap * R' *
            (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1) :
    Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) * Φ (secondLeg k V D B) *
        Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) * Φ (secondLeg k V D A) =
      Φ (secondLeg k V D A) * Φ (((TensorProduct.comm k V V).toLinearMap * R) ⊗ₜ[k] 1) *
        Φ (secondLeg k V D B) * Φ ((R' * (TensorProduct.comm k V V).toLinearMap) ⊗ₜ[k] 1) := by
  set τ := (Algebra.TensorProduct.includeLeft : _ →ₐ[k] Module.End k (V ⊗[k] V) ⊗[k] D)
    ((TensorProduct.comm k V V).toLinearMap : Module.End k (V ⊗[k] V)) with hτ
  have key := congrArg Φ (braided_cross (τ := τ) (R := R ⊗ₜ[k] (1 : D))
    (R' := R' ⊗ₜ[k] (1 : D)) (b₁ := firstLeg k V D B) (a₂ := secondLeg k V D A)
    (b₂ := secondLeg k V D B)
    (by rw [hτ, ← map_mul, flip_mul_flip, map_one]) (flip_mul_secondLeg B)
    (by simpa [hτ, Algebra.TensorProduct.tmul_mul_tmul] using hAB))
  simpa [hτ, Algebra.TensorProduct.tmul_mul_tmul] using key

end Legs

section Restrict

variable {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N] [Module k N]

/-- The units of `End N` that map a submodule onto itself. -/
def unitsStabilizer (W : Submodule k N) : Subgroup (Module.End k N)ˣ where
  carrier := {u | (∀ w ∈ W, u.val w ∈ W) ∧ ∀ w ∈ W, (u⁻¹).val w ∈ W}
  one_mem' := by simp
  mul_mem' := fun {u v} hu hv =>
    ⟨fun w hw => hu.1 _ (hv.1 w hw), fun w hw => by
      rw [mul_inv_rev]; exact hv.2 _ (hu.2 w hw)⟩
  inv_mem' := fun {u} hu => ⟨hu.2, by simpa using hu.1⟩

/-- The action of the stabilising units on the submodule. -/
def unitsRestrict (W : Submodule k N) : unitsStabilizer W →* (W ≃ₗ[k] W) where
  toFun u :=
    LinearEquiv.ofLinearMap (u.1.val.restrict u.2.1) ((u.1⁻¹).val.restrict u.2.2)
      (LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun u.1.mul_inv w.1))
      (LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun u.1.inv_mul w.1))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The restricted unit acts by the given endomorphism. -/
@[simp] theorem unitsRestrict_apply (W : Submodule k N) (u : unitsStabilizer W) (w : W) :
    (unitsRestrict W u w : N) = u.1.val w := rfl

end Restrict

end EllipticLeg
