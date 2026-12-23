import Canon.LinearAlgebra.TensorProduct.BilinearPairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `TensorProduct.BilinearPairing`

Pairings correspond to bilinear maps; the evaluation pairing of a space with its dual, the
multiplication of the ground ring and the dot product are pairings with the expected values;
a map that is not bilinear, or only additive, gives no pairing; the pairings of two
finite-dimensional spaces form a space of dimension `dim V * dim W`; the integer-valued pairings
of `ℤ/2` with itself vanish.
-/

namespace TensorProduct.BilinearPairingSanity

open scoped TensorProduct

variable {k : Type*} [CommSemiring k] {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
  [Module k V] [Module k W]

/-- A pairing is determined by its values `⟨v | w⟩` on elementary tensors. -/
theorem ext_tmul {β γ : BilinearPairing k V W} (h : ∀ v w, β (v ⊗ₜ[k] w) = γ (v ⊗ₜ[k] w)) :
    β = γ :=
  TensorProduct.ext' h

/-- Every bilinear map `B : V × W → k` comes from exactly one pairing `β`, with
`β (v ⊗ w) = B (v, w)`. -/
theorem existsUnique_of_bilinear (B : V →ₗ[k] W →ₗ[k] k) :
    ∃! β : BilinearPairing k V W, ∀ v w, β (v ⊗ₜ[k] w) = B v w :=
  ⟨TensorProduct.lift B, fun _ _ => TensorProduct.lift.tmul _ _,
    fun _ h => ext_tmul fun v w => (h v w).trans (TensorProduct.lift.tmul v w).symm⟩

/-- Conversely the value `⟨v | w⟩` of a pairing is linear in `v`. -/
theorem map_add_smul_left (β : BilinearPairing k V W) (a : k) (v v' : V) (w : W) :
    β ((a • v + v') ⊗ₜ[k] w) = a * β (v ⊗ₜ[k] w) + β (v' ⊗ₜ[k] w) := by
  rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, smul_eq_mul]

/-- The value `⟨v | w⟩` of a pairing is linear in `w`. -/
theorem map_add_smul_right (β : BilinearPairing k V W) (a : k) (v : V) (w w' : W) :
    β (v ⊗ₜ[k] (a • w + w')) = a * β (v ⊗ₜ[k] w) + β (v ⊗ₜ[k] w') := by
  rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, smul_eq_mul]

/-- Pairings and bilinear maps correspond bijectively: the map sending a bilinear map `B` to the
pairing with `⟨v | w⟩ = B (v, w)` is a bijection. -/
theorem bijective_lift :
    Function.Bijective fun B : V →ₗ[k] W →ₗ[k] k => (TensorProduct.lift B : BilinearPairing k V W) :=
  (TensorProduct.lift.equiv (.id k) V W k).bijective

/-- The source's case, vector spaces over a field: a pairing of `V` and `W` is a linear map
`V ⊗ W → k`, and a bilinear map gives the pairing with the same values. -/
theorem exists_of_bilinear_of_field {F X Y : Type*} [Field F] [AddCommGroup X] [AddCommGroup Y]
    [Module F X] [Module F Y] (B : X →ₗ[F] Y →ₗ[F] F) :
    ∃ β : X ⊗[F] Y →ₗ[F] F, (β : BilinearPairing F X Y) = TensorProduct.lift B ∧
      ∀ x y, β (x ⊗ₜ[F] y) = B x y :=
  ⟨TensorProduct.lift B, rfl, fun _ _ => TensorProduct.lift.tmul _ _⟩

/-- The evaluation of functionals is a pairing of the dual of `V` with `V`:
`⟨φ | v⟩ = φ v`. -/
theorem contractLeft_tmul (φ : Module.Dual k V) (v : V) :
    (contractLeft k V : BilinearPairing k (Module.Dual k V) V) (φ ⊗ₜ[k] v) = φ v :=
  contractLeft_apply φ v

/-- The multiplication of the ground ring is a pairing of `k` with itself: `⟨a | b⟩ = a b`. -/
theorem mul'_tmul (a b : k) : (LinearMap.mul' k k : BilinearPairing k k k) (a ⊗ₜ[k] b) = a * b :=
  LinearMap.mul'_apply

/-- The dot product on `ℚ²`, a pairing of `ℚ²` with itself: `⟨x | y⟩ = x₀ y₀ + x₁ y₁`. -/
def dot : BilinearPairing ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1))

/-- The value of the dot product on an elementary tensor. -/
theorem dot_tmul (x y : Fin 2 → ℚ) : dot (x ⊗ₜ[ℚ] y) = x 0 * y 0 + x 1 * y 1 := by
  simp [dot]

/-- Values of the dot product: `⟨(1, 2) | (3, 4)⟩ = 11` and `⟨e₀ | e₁⟩ = 0`. -/
theorem dot_values :
    dot (![1, 2] ⊗ₜ[ℚ] ![3, 4]) = 11 ∧
      dot ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = 0 := by
  constructor
  · rw [dot_tmul]; norm_num
  · rw [dot_tmul]; simp

/-- The sum `(v, w) ↦ v + w` is not bilinear, so no pairing of `ℚ` with itself has
`⟨v | w⟩ = v + w`. -/
theorem not_exists_add : ¬ ∃ β : BilinearPairing ℚ ℚ ℚ, ∀ v w : ℚ, β (v ⊗ₜ[ℚ] w) = v + w := by
  rintro ⟨β, h⟩
  have h1 := h 1 0
  rw [TensorProduct.tmul_zero, map_zero] at h1
  norm_num at h1

/-- Complex conjugation is additive but not `ℂ`-linear, so no pairing of `ℂ` with itself over
`ℂ` has `⟨z | 1⟩` equal to the conjugate of `z` for every `z`. -/
theorem not_exists_conj :
    ¬ ∃ β : BilinearPairing ℂ ℂ ℂ, ∀ z : ℂ, β (z ⊗ₜ[ℂ] 1) = (starRingEnd ℂ) z := by
  rintro ⟨β, h⟩
  have h1 := h Complex.I
  have h2 := h 1
  have h3 : β (Complex.I ⊗ₜ[ℂ] 1) = Complex.I * β (1 ⊗ₜ[ℂ] 1) := by
    have := map_add_smul_left β Complex.I 1 0 1
    simpa using this
  rw [h1, h2] at h3
  simp only [Complex.conj_I, map_one, mul_one] at h3
  have h4 := congrArg Complex.im h3
  simp at h4
  norm_num at h4

/-- For finite-dimensional vector spaces the pairings of `V` and `W` form a vector space of
dimension `dim V * dim W`. -/
theorem finrank_eq {F X Y : Type*} [Field F] [AddCommGroup X] [AddCommGroup Y] [Module F X]
    [Module F Y] [FiniteDimensional F X] [FiniteDimensional F Y] :
    Module.finrank F (BilinearPairing F X Y) = Module.finrank F X * Module.finrank F Y := by
  rw [Module.finrank_linearMap, Module.finrank_tensorProduct, Module.finrank_self, mul_one]

/-- The pairings of `ℚ²` with `ℚ³` form a space of dimension `6`, the product of the dimensions
and not their sum. -/
theorem finrank_two_three :
    Module.finrank ℚ (BilinearPairing ℚ (Fin 2 → ℚ) (Fin 3 → ℚ)) = 6 := by
  rw [finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- A pairing goes from the tensor product to the scalars, not the other way: over `ℤ` the only
pairing of `ℤ/2` with itself is zero, since its values are integers killed by `2`, although
`ℤ/2 ⊗ ℤ/2` is not zero. -/
theorem subsingleton_int_zmod_two : Subsingleton (BilinearPairing ℤ (ZMod 2) (ZMod 2)) := by
  refine ⟨fun β γ => ext_tmul fun v w => ?_⟩
  have key : ∀ δ : BilinearPairing ℤ (ZMod 2) (ZMod 2), δ (v ⊗ₜ[ℤ] w) = 0 := by
    intro δ
    have h2 : (2 : ℤ) * δ (v ⊗ₜ[ℤ] w) = 0 := by
      have h := map_add_smul_left δ 2 v 0 w
      have hv : (2 : ℤ) • v = 0 := by
        rw [ofNat_smul_eq_nsmul, two_nsmul]
        exact CharTwo.add_self_eq_zero v
      rw [hv] at h
      simpa using h.symm
    simpa using h2
  rw [key β, key γ]

end TensorProduct.BilinearPairingSanity
