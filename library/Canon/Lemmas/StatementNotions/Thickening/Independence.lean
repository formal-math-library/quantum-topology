/-
Generating families with as many elements as a basis.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Generating families of the kernel of a map of rings

## Main result

* `StatementNotions.Thickening.map_eq_zero_of_sum_mul_eq_zero`: as many generators as there are
  elements in a basis are independent.
-/

open Matrix

namespace StatementNotions.Thickening

/-- **As many generators as there are elements in a basis are independent.**  The elements `t i` are
a basis of the kernel of `p`, up to coefficients in this kernel. -/
theorem map_eq_zero_of_sum_mul_eq_zero {A B ι κ : Type*} [Ring A] [Ring B] [IsNoetherianRing B]
    [Fintype ι] [Fintype κ] {p : A →+* B} {t : ι → A} (ht : ∀ i, p (t i) = 0)
    (hgen : ∀ n, p n = 0 → ∃ b : ι → A, n = ∑ i, b i * t i)
    (hind : ∀ b : ι → A, ∑ i, b i * t i = 0 → ∀ i, p (b i) = 0) {c : κ → A}
    (hc : ∀ j, p (c j) = 0) (hgen' : ∀ n, p n = 0 → ∃ b : κ → A, n = ∑ j, b j * c j)
    (hcard : Fintype.card κ ≤ Fintype.card ι) {b : κ → A} (hb : ∑ j, b j * c j = 0) (j : κ) :
    p (b j) = 0 := by
  classical
  choose Q hQ using fun j => hgen (c j) (hc j)
  choose P hP using fun i => hgen' (t i) (ht i)
  have h0 (a : κ → A) : ∑ j, a j * c j = ∑ i, (∑ j, a j * Q j i) * t i := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, ← hQ]
  have h1 : (of P).map p * (of Q).map p = 1 := by
    ext i k
    have h2 := hind (fun k => ∑ j, P i j * Q j k - if i = k then 1 else 0) (by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← h0, ← hP]
      simp) k
    rw [map_sub, sub_eq_zero, map_sum] at h2
    simpa [mul_apply, one_apply, apply_ite p] using h2
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have h2 := OrzechProperty.injective_of_surjective_of_injective
    (Function.ExtendByZero.linearMap B e) (vecMulLinear ((of Q).map p))
    (Function.extend_injective e.injective _) fun y => ⟨y ᵥ* (of P).map p, by
      rw [vecMulLinear_apply, vecMul_vecMul, h1, vecMul_one]⟩
  refine congrFun (h2 (a₁ := fun j => p (b j)) (a₂ := 0) (funext fun i => ?_)) j
  have h3 := hind _ ((h0 b).symm.trans hb) i
  rw [map_sum] at h3
  simpa [vecMul, dotProduct] using h3

end StatementNotions.Thickening
