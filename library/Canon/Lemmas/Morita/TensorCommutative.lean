/-
The relative tensor product over a commutative algebra.
-/
import Canon.Morita.RelativeTensor

/-!
# The relative tensor product over a commutative algebra

Let `X` be an `(A, B)`-bimodule and `Y` a `(B, C)`-bimodule over a commutative algebra `B`.  Then the
relative tensor product `X ⊗_B Y` is Mathlib's tensor product of the `B`-modules `X` and `Y`.

## Main results

* `Morita.Bimodule.exists_tensor_equiv_tensorProduct`: the isomorphism, `x ⊗ y ↦ x ⊗ y`.
-/

open MulOpposite
open scoped TensorProduct

namespace Morita.Bimodule

variable {k : Type*} [CommRing k] {A B C : Type*} [Ring A] [Algebra k A] [CommRing B] [Algebra k B]
  [Ring C] [Algebra k C] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- Over a commutative algebra `B` the relative tensor product `X ⊗_B Y` is Mathlib's tensor
product of the `B`-modules `X` and `Y`, by the map that sends `x ⊗ y` to `x ⊗ y`. -/
theorem exists_tensor_equiv_tensorProduct [Module B X] [Module B Y] [IsScalarTower k B X]
    [IsScalarTower k B Y] (s : Bimodule k A B X) (t : Bimodule k B C Y)
    (hs : ∀ b x, s.rsmul (op b) x = b • x) (ht : ∀ b y, t.lsmul b y = b • y) :
    ∃ e : Tensor s t ≃ₗ[k] X ⊗[B] Y, ∀ x y, e (tmul s t x y) = x ⊗ₜ[B] y := by
  let φ : Tensor s t →ₗ[k] X ⊗[B] Y :=
    Tensor.lift ((TensorProduct.mk k X Y).compr₂ (TensorProduct.mapOfCompatibleSMul B k k X Y))
      fun b x y => by
        rw [hs, ht]
        exact TensorProduct.smul_tmul b x y
  let ψ : X ⊗[B] Y →+ Tensor s t :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun x => (tmul s t x).toAddMonoidHom) fun x x' => by
        ext y
        simp)
      fun b x y => by
        simp only [AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe, ← hs, ← ht, tmul_rsmul]
  have hψφ : ∀ z, ψ (φ z) = z := fun z => by
    induction z using Tensor.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  have hφψ : ∀ z, φ (ψ z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  exact ⟨LinearEquiv.ofBijective φ ⟨Function.LeftInverse.injective hψφ,
    Function.RightInverse.surjective hφψ⟩, fun _ _ => rfl⟩

end Morita.Bimodule
