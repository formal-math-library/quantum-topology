import Canon.Lemmas.ModularData.PremodularData
import Canon.Lemmas.ModularData.SMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Modular subdata on two labels

Let `y` be a self-dual label of pre-modular data such that the set `{one, y}` is closed under
the fusion rule, so that `y y = one + m y`, and let the block of the `S`-matrix on this set be
invertible.  Then `d y ^ 2 = 1 + m * d y`, and if `m = 0` the twist of `y` is a square root of
`-1`: the subdata are those of the Fibonacci rule or of a semion.

* `ModularData.IsPremodularData.dim_sq_and_twist_sq_of_isUnit_det`: the statement above.
-/

namespace ModularData

open Finset

variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F] {N : I → I → I → ℕ} {dual : I → I}
  {one : I} {S : Matrix I I F} {d θ : I → F}

/-- **Modular subdata on two labels.**  Let `y` be a self-dual label other than the unit label
such that the product of `y` with itself contains the labels `one` and `y` only, and let the
block of the `S`-matrix on `{one, y}` be invertible.  Then, with `m` the multiplicity of `y` in
the product of `y` with itself, `d y ^ 2 = 1 + m * d y`, and if `m = 0` then `θ y ^ 2 = -1`. -/
theorem IsPremodularData.dim_sq_and_twist_sq_of_isUnit_det
    (h : IsPremodularData N dual one S d θ) {y : I} (hy : y ≠ one) (hdual : dual y = y)
    (hK : ∀ z, N y y z ≠ 0 → z = one ∨ z = y)
    (hdet : IsUnit (Matrix.of fun a b : ({one, y} : Finset I) => S a b).det) :
    d y ^ 2 = 1 + (N y y y : F) * d y ∧ (N y y y = 0 → θ y ^ 2 = -1) := by
  have hN1 : N y y one = 1 := by
    have h1 := h.hN1 y
    rwa [hdual] at h1
  have hsum : ∀ f : I → F, ∑ z, (N y y z : F) * f z = f one + (N y y y : F) * f y := by
    intro f
    rw [← sum_subset (subset_univ ({one, y} : Finset I)) (fun z _ hz => ?_),
      sum_pair (Ne.symm hy), hN1, Nat.cast_one, one_mul]
    have h0 : N y y z = 0 := by
      by_contra hne
      rcases hK z hne with h1 | h1 <;> simp [h1] at hz
    rw [h0, Nat.cast_zero, zero_mul]
  have hdd : d y * d y = 1 + (N y y y : F) * d y := by
    rw [dim_mul_dim_eq_sum h.hS h.hsymm h.hone h.hd1 y y, hsum, h.hd1]
  have hSS : S y y * S y y = d y * (d y + (N y y y : F) * S y y) := by
    rw [h.hS y y y, hsum, h.hone]
  have hθθ : θ y * θ y * S y y = 1 + (N y y y : F) * (θ y * d y) := by
    rw [h.hθ y y, hsum, h.hθ1, h.hd1, one_mul]
  have hne : S y y ≠ d y * d y := by
    intro heq
    refine hdet.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun b => if (b : I) = one then d y else -1, fun h0 => ?_, ?_⟩)
    · have h1 := congrFun h0 ⟨y, by simp⟩
      simp [hy] at h1
    · funext a
      have ha := a.2
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [sum_coe_sort ({one, y} : Finset I) (fun b => S a b * if b = one then d y else -1),
        sum_pair (Ne.symm hy), if_pos rfl, if_neg hy]
      rcases mem_insert.mp ha with h1 | h1
      · rw [h1, h.hsymm one one, h.hone, h.hd1, h.hsymm one y, h.hone]
        ring
      · rw [mem_singleton.mp h1, h.hone, heq]
        ring
  refine ⟨by rw [pow_two, hdd], fun hm => ?_⟩
  rw [hm, Nat.cast_zero, zero_mul, add_zero] at hdd hθθ
  rw [hm, Nat.cast_zero, zero_mul, add_zero, hdd] at hSS
  rw [hdd] at hne
  have h1 : (S y y - 1) * (S y y + 1) = 0 := by linear_combination hSS
  have h2 : S y y = -1 :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne))
  rw [h2] at hθθ
  linear_combination -hθθ

end ModularData
