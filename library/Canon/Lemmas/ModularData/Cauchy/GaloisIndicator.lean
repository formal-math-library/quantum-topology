import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.ModularData.Twist

/-!
# Indicator sums of modular data under a Galois automorphism

On the data of `Canon.Lemmas.ModularData.Twist` (structure constants `N`, an invertible matrix
`S`, dimensions `d`, twists `θ`) let `σ` be an automorphism of the field with
`σ (θ x) = θ x ^ p` for all labels `x`. The function `σ⁻¹ ∘ d` is multiplicative for `N`, hence a
column of `S` divided by a dimension, and the two Gauss sum identities give
`∑ z, σ (d z) * ∑ x, ∑ y, N x y z * (d x * d y) * (θ x / θ y) ^ p = σ (∑ x, d x ^ 2)`
(`ModularData.sum_map_dim_mul_indicatorSum`). The inner sums are the sums of the formula of
Bantay for the `p`-th Frobenius–Schur indicators.
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d θ : I → k}

/-- **The indicator sums weighted by the conjugate dimensions.** For modular data with an
invertible matrix `S` and a field automorphism `σ` raising every twist to its `p`-th power, the
sum over the labels `z` of `σ (d z)` times the `p`-th indicator sum at `z` is the image under
`σ` of the global dimension `∑ x, d x ^ 2`. -/
theorem sum_map_dim_mul_indicatorSum (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0)
    (σ : k ≃+* k) {p : ℕ} (hσθ : ∀ x, σ (θ x) = θ x ^ p) :
    ∑ z, σ (d z) * ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ p =
      σ (∑ x, d x ^ 2) := by
  have hmul : ∀ x y, d x * d y = ∑ z, (N x y z : k) * d z :=
    dim_mul_dim_eq_sum hS hsymm hone hd1
  have hψ : ∀ x y, σ.symm (d x) * σ.symm (d y) = ∑ z, (N x y z : k) * σ.symm (d z) := by
    intro x y
    rw [← map_mul, hmul, map_sum]
    exact sum_congr rfl fun z _ => by rw [map_mul, map_natCast]
  have hψ0 : (fun z => σ.symm (d z)) ≠ 0 := by
    intro h
    have h1 := congrFun h one
    simp only [Pi.zero_apply, EmbeddingLike.map_eq_zero_iff] at h1
    exact hd one h1
  obtain ⟨j, hj⟩ := exists_eq_S_div_of_mul_eq_sum hdet hdual hfrob hcomm hS hd hψ hψ0
  have hσd : ∀ x, σ (S j x / d j) = d x := fun x => by rw [← hj x, RingEquiv.apply_symm_apply]
  have h58 : ∑ x, θ x * d x * S x j = (θ j)⁻¹ * d j * ∑ z, θ z * d z ^ 2 := by
    have h := theta_mul_sum_theta_dim_S hfrob hS hsymm hone hddual hd1 hθ j
    rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ (hθ0 j), one_mul]
  have h61 := sum_inv_theta_dim_S hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
    hθ hθdual hθ1 hθ0 j
  have hτ := gaussSum_mul_gaussSum hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 hθ hθ1 hθ0
  have e3 : ∑ x, d x * σ (d x) * θ x ^ p = σ ((θ j)⁻¹ * ∑ z, θ z * d z ^ 2) := by
    have h1 : (θ j)⁻¹ * ∑ z, θ z * d z ^ 2 = ∑ x, S j x / d j * d x * θ x := by
      have h2 : ∑ x, S j x / d j * d x * θ x = (∑ x, θ x * d x * S x j) / d j := by
        rw [sum_div]
        exact sum_congr rfl fun x _ => by rw [hsymm j x]; ring
      rw [h2, h58]
      have := hd j
      field_simp
    rw [h1, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul, map_mul, hσd, hσθ]
  have e4 : ∑ y, d y * σ (d y) * (θ y ^ p)⁻¹ = σ (θ j * ∑ x, (θ x)⁻¹ * d x ^ 2) := by
    have h1 : θ j * ∑ x, (θ x)⁻¹ * d x ^ 2 = ∑ y, S j y / d j * d y * (θ y)⁻¹ := by
      have h2 : ∑ y, S j y / d j * d y * (θ y)⁻¹ = (∑ x, (θ x)⁻¹ * d x * S x j) / d j := by
        rw [sum_div]
        exact sum_congr rfl fun x _ => by rw [hsymm j x]; ring
      rw [h2, h61]
      have := hd j
      field_simp
    rw [h1, map_sum]
    exact sum_congr rfl fun y _ => by rw [map_mul, map_mul, hσd, map_inv₀, hσθ]
  calc ∑ z, σ (d z) * ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ p
      = ∑ x, ∑ y, d x * d y * (θ x / θ y) ^ p * ∑ z, (N x y z : k) * σ (d z) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    _ = ∑ x, ∑ y, d x * σ (d x) * θ x ^ p * (d y * σ (d y) * (θ y ^ p)⁻¹) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        have h1 : ∑ z, (N x y z : k) * σ (d z) = σ (d x) * σ (d y) := by
          rw [← map_mul, hmul, map_sum]
          exact sum_congr rfl fun z _ => by rw [map_mul, map_natCast]
        rw [h1, div_pow, div_eq_mul_inv]
        ring
    _ = (∑ x, d x * σ (d x) * θ x ^ p) * ∑ y, d y * σ (d y) * (θ y ^ p)⁻¹ := by
        rw [sum_mul_sum]
    _ = σ (∑ x, d x ^ 2) := by
        rw [e3, e4, ← map_mul, ← hτ]
        congr 1
        have := hθ0 j
        field_simp

end ModularData
