import Canon.Other.Proofs.Lemmas.Algebra.CornerAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Multiplicative maps out of quotients and tensor products of algebras

A multiplicative linear map `φ : B → A` of unital algebras need not send `1` to `1`. It still
factors through a quotient of `B` by relations that it respects, being unital into the corner of
`φ 1`. Two such maps with commuting images multiply to one on the tensor product.

## Main definitions

* `RingQuot.liftNonUnital`: the factorisation through a quotient.
* `NonUnitalAlgHom.mulTensor`: the product of two maps with commuting images.
* `AlgHom.mulIdempotent`: an algebra map cut down by a commuting idempotent.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u

open scoped TensorProduct

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- An algebra map multiplied by an idempotent that commutes with its image. -/
def AlgHom.mulIdempotent (f : B →ₐ[k] A) {E : A} (hE : E * E = E) (hc : ∀ b, Commute E (f b)) :
    B →ₙₐ[k] A where
  toFun b := f b * E
  map_smul' c b := by simp
  map_zero' := by simp
  map_add' a b := by simp [add_mul]
  map_mul' a b := by
    rw [map_mul, ← mul_assoc (f a * E) (f b) E, mul_assoc (f a) E (f b), (hc b).eq]
    simp only [mul_assoc, hE]

@[simp] lemma AlgHom.mulIdempotent_apply (f : B →ₐ[k] A) {E : A} (hE : E * E = E)
    (hc : ∀ b, Commute E (f b)) (b : B) : f.mulIdempotent hE hc b = f b * E := rfl

namespace RingQuot

variable (φ : B →ₙₐ[k] A)

/-- A multiplicative linear map seen as an algebra map to the corner of the image of one. -/
def toCorner : B →ₐ[k] (IsIdempotentElem.map IsIdempotentElem.one φ).Corner :=
  AlgHom.ofLinearMap
    { toFun := fun b => ⟨φ b, φ b, by simp only [← map_mul, one_mul, mul_one]⟩
      map_add' := fun a b => IsIdempotentElem.Corner.val_injective (map_add φ a b)
      map_smul' := fun c b => IsIdempotentElem.Corner.val_injective (map_smul φ c b) }
    (IsIdempotentElem.Corner.val_injective rfl)
    fun a b => IsIdempotentElem.Corner.val_injective (map_mul φ a b)

variable {r : B → B → Prop} (hφ : ∀ ⦃a b⦄, r a b → φ a = φ b)

/-- A multiplicative linear map that respects relations descends to the quotient by them. -/
def liftNonUnital : RingQuot r →ₙₐ[k] A :=
  (IsIdempotentElem.Corner.inclusion k (IsIdempotentElem.map IsIdempotentElem.one φ)).comp
    (AlgHom.toNonUnitalAlgHom <| liftAlgHom k
      ⟨toCorner φ, fun _ _ h => IsIdempotentElem.Corner.val_injective (hφ h)⟩)

@[simp] lemma liftNonUnital_mkAlgHom (b : B) : liftNonUnital φ hφ (mkAlgHom k r b) = φ b :=
  congrArg IsIdempotentElem.Corner.val (liftAlgHom_mkAlgHom_apply k _ _ b)

end RingQuot

namespace NonUnitalAlgHom

variable {C : Type*} [Ring C] [Algebra k C]

/-- The product of two multiplicative linear maps with commuting images. -/
def mulTensor (f : B →ₙₐ[k] A) (g : C →ₙₐ[k] A) (h : ∀ b c, Commute (f b) (g c)) :
    B ⊗[k] C →ₙₐ[k] A :=
  let L : B ⊗[k] C →ₗ[k] A :=
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (f : B →ₗ[k] A) (g : C →ₗ[k] A))
  { L with
    map_zero' := map_zero L
    map_mul' := fun x y => by
      show L (x * y) = L x * L y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp [add_mul, hx, hx']
      | tmul b c =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp [mul_add, hy, hy']
        | tmul b' c' =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          show f (b * b') * g (c * c') = f b * g c * (f b' * g c')
          rw [map_mul, map_mul, mul_assoc (f b), ← mul_assoc (f b') (g c), (h b' c).eq]
          simp only [mul_assoc] }

@[simp] lemma mulTensor_tmul (f : B →ₙₐ[k] A) (g : C →ₙₐ[k] A) (h : ∀ b c, Commute (f b) (g c))
    (b : B) (c : C) : mulTensor f g h (b ⊗ₜ c) = f b * g c := rfl

end NonUnitalAlgHom

end
