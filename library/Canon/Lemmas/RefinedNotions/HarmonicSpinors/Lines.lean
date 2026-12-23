import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# Tensor powers of lines

## Main definitions

* `RefinedNotions.topPowerEquiv b`: the top exterior power of a free module with the basis `b`.
* `RefinedNotions.tensorPowerEquiv e m`: the tensor powers of a free module of rank one, with
  coefficients in a ring that need not be commutative.
-/

open scoped TensorProduct

noncomputable section

namespace RefinedNotions

variable {R₀ : Type*} [CommRing R₀] {H L : Type*} [AddCommGroup H] [Module R₀ H] [AddCommGroup L]
  [Module R₀ L] {k : ℕ}

/-- The top exterior power of a free module is free of rank one: a basis identifies a product of
vectors with their determinant. -/
def topPowerEquiv (b : Module.Basis (Fin k) R₀ H) : ⋀[R₀]^k H ≃ₗ[R₀] R₀ :=
  .ofLinearMap (exteriorPower.alternatingMapLinearEquiv b.det)
    (LinearMap.toSpanSingleton R₀ _ (exteriorPower.ιMulti R₀ k b))
    (LinearMap.ext_ring (by simp [b.det_self]))
    (exteriorPower.linearMap_ext (b.ext_alternating fun v hv => by
      let σ : Equiv.Perm (Fin k) := .ofBijective v (Finite.injective_iff_bijective.1 hv)
      have h : exteriorPower.ιMulti R₀ k (fun i => b (v i)) =
        Equiv.Perm.sign σ • exteriorPower.ιMulti R₀ k b := AlternatingMap.map_perm _ b σ
      simp [h, b.det_self]))

theorem topPowerEquiv_ιMulti (b : Module.Basis (Fin k) R₀ H) (v : Fin k → H) :
    topPowerEquiv b (exteriorPower.ιMulti R₀ k v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

variable {R : Type*} [Ring R] [Module R₀ R] [SMulCommClass R₀ R R]

/-- The tensor powers of a free module of rank one with coefficients in a ring `R`. -/
def tensorPowerEquiv (e : L ≃ₗ[R₀] R₀) (m : ℕ) : R ⊗[R₀] (⨂[R₀]^m L) ≃ₗ[R] R :=
  let e' : R ⊗[R₀] (⨂[R₀]^m L) ≃ₗ[R₀] R :=
    (TensorProduct.congr (.refl R₀ R) ((PiTensorProduct.congr fun _ => e).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) R₀).toLinearEquiv)).trans
        (TensorProduct.rid R₀ R)
  { e' with
    map_smul' := fun r x => by
      induction x with
      | zero => simp
      | tmul c y => exact smul_comm _ r c
      | add x y hx hy => simp_all [mul_add] }

theorem tensorPowerEquiv_tmul_tprod (e : L ≃ₗ[R₀] R₀) (m : ℕ) (c : R) (x : Fin m → L) :
    tensorPowerEquiv e m (c ⊗ₜ[R₀] PiTensorProduct.tprod R₀ x) = (∏ i, e (x i)) • c := by
  simp [tensorPowerEquiv]

theorem exists_tensorPowerEquiv_tmul (e : L ≃ₗ[R₀] R₀) (m : ℕ) (x : ⨂[R₀]^m L) :
    ∃ r : R₀, ∀ c : R, tensorPowerEquiv e m (c ⊗ₜ[R₀] x) = r • c :=
  ⟨PiTensorProduct.constantBaseRingEquiv (Fin m) R₀ (PiTensorProduct.congr (fun _ => e) x),
    fun _ => rfl⟩

theorem prod_mul_map_prod {A B : Type*} [CommRing A] [CommRing B] (p : A →+* B) {m : ℕ}
    {F : Fin m → B} {x y z : Fin m → A} {D : B} (hF : ∀ a, F a = p (x a) * D) (hD : D * D = 1)
    (hz : ∀ a, z a = x a * y a) : (∏ a, F a) * (p (∏ a, y a) * D ^ m) = p (∏ a, z a) := by
  rw [map_prod, map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by
    rw [hF, hz, map_mul, mul_mul_mul_comm, hD, mul_one]

end RefinedNotions

end
