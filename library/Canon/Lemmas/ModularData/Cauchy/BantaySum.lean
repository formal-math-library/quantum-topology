import Canon.Lemmas.FrobeniusSchur.EuclidDescent
import Canon.Lemmas.ModularData.Cauchy.GaloisIndicator

/-!
# The sum of Bantay under the Frobenius automorphism of a cyclotomic field

Complex modular data whose twists are `n`-th roots of unity and whose dimensions lie in the
cyclotomic field `ℚ(ζ)`, `ζ` a primitive `n`-th root of unity, are defined over `ℚ(ζ)`. For an
automorphism `σ` of `ℚ(ζ)` raising `ζ` to the power `p` and numbers `ν k` given by the formula
of Bantay, `(∑ x, d x ^ 2) * ν k = ∑ a, ∑ b, d a * (N a k b * ((θ b / θ a) ^ p * d b))`, we get
`(∑ x, d x ^ 2) * ∑ k, σ (d k) * ν k = σ (∑ x, d x ^ 2)`
(`ModularData.sum_algEquiv_dim_mul_indicator`).
-/

namespace ModularData

open Finset Matrix IntermediateField

section Reindex

variable {I k : Type*} [Fintype I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {d θ : I → k}

/-- The two forms of the indicator sums: replacing the label `a` by the dual of `y` and using
Frobenius reciprocity turns `∑ a, ∑ b, d a * (N a z b * ((θ b / θ a) ^ m * d b))` into
`∑ x, ∑ y, N x y z * (d x * d y) * (θ x / θ y) ^ m`. -/
theorem sum_dim_mul_fusion_mul_twist_reindex (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hddual : ∀ x, d (dual x) = d x) (hθdual : ∀ x, θ (dual x) = θ x) (m : ℕ) (z : I) :
    ∑ a, ∑ b, d a * ((N a z b : k) * ((θ b / θ a) ^ m * d b)) =
      ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ m := by
  calc ∑ a, ∑ b, d a * ((N a z b : k) * ((θ b / θ a) ^ m * d b))
      = ∑ y, ∑ b, d (dual y) * ((N (dual y) z b : k) * ((θ b / θ (dual y)) ^ m * d b)) :=
        (Equiv.sum_comp hdual.toPerm
          (fun a => ∑ b, d a * ((N a z b : k) * ((θ b / θ a) ^ m * d b)))).symm
    _ = ∑ y, ∑ x, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ m :=
        sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
          rw [hddual, hθdual, hcomm (dual y) z x, ← hfrob x y z]
          ring
    _ = ∑ x, ∑ y, (N x y z : k) * (d x * d y) * (θ x / θ y) ^ m := sum_comm

end Reindex

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ}

/-- **The sum of Bantay under the Frobenius automorphism.** For complex modular data with an
invertible matrix `S`, twists that are `n`-th roots of unity and dimensions in the cyclotomic
field `ℚ(ζ)`, `ζ` a primitive `n`-th root of unity, let `σ` be an automorphism of `ℚ(ζ)` raising
`ζ` to the power `p` and let the numbers `ν k` satisfy the formula of Bantay for the `p`-th
indicators. Then the global dimension times `∑ k, σ (d k) * ν k` is the image under `σ` of the
global dimension. -/
theorem sum_algEquiv_dim_mul_indicator (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : ℂ) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : ℂ) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0)
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hθn : ∀ x, θ x ^ n = 1)
    (dK : I → ℚ⟮ζ⟯) (hdK : ∀ x, (dK x : ℂ) = d x) {p : ℕ}
    {σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯} (hσ : σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ (p : ℤ))
    {ν : I → ℂ} (hν : ∀ k, (∑ x, d x ^ 2) * ν k =
      ∑ a, ∑ b, d a * ((N a k b : ℂ) * ((θ b / θ a) ^ p * d b))) :
    (∑ x, d x ^ 2) * ∑ k, ((σ (dK k) : ℚ⟮ζ⟯) : ℂ) * ν k =
      ((σ (∑ x, dK x ^ 2) : ℚ⟮ζ⟯) : ℂ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have inj : Function.Injective ((↑) : ℚ⟮ζ⟯ → ℂ) := Subtype.coe_injective
  choose i _ hi using fun x => hζ.eq_pow_of_pow_eq_one (hθn x)
  let θK : I → ℚ⟮ζ⟯ := fun x => AdjoinSimple.gen ℚ ζ ^ i x
  have hθK : ∀ x, (θK x : ℂ) = θ x := fun x => by
    change ((AdjoinSimple.gen ℚ ζ ^ i x : ℚ⟮ζ⟯) : ℂ) = θ x
    rw [← hi x]
    push_cast
    rw [AdjoinSimple.coe_gen]
  let SK : Matrix I I ℚ⟮ζ⟯ := Matrix.of fun x y =>
    (θK x)⁻¹ * (θK y)⁻¹ * ∑ z, (N x y z : ℚ⟮ζ⟯) * (θK z * dK z)
  have hSK : ∀ x y, (SK x y : ℂ) = S x y := fun x y => by
    change (((θK x)⁻¹ * (θK y)⁻¹ * ∑ z, (N x y z : ℚ⟮ζ⟯) * (θK z * dK z) : ℚ⟮ζ⟯) : ℂ) = S x y
    push_cast
    simp only [hθK, hdK]
    rw [← hθ x y]
    have := hθ0 x
    have := hθ0 y
    field_simp
  have hσθ : ∀ x, σ.toRingEquiv (θK x) = θK x ^ p := fun x => by
    change σ (AdjoinSimple.gen ℚ ζ ^ i x) = (AdjoinSimple.gen ℚ ζ ^ i x) ^ p
    rw [map_pow, hσ, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
  have hdetK : IsUnit SK.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (algebraMap ℚ⟮ζ⟯ ℂ) SK.det = S.det := by
      rw [RingHom.map_det]
      congr 1
      ext x y
      exact hSK x y
    rw [h0, map_zero] at h1
    exact hdet.ne_zero h1.symm
  have key := sum_map_dim_mul_indicatorSum (N := N) (dual := dual) (one := one) (S := SK)
    (d := dK) (θ := θK) hdetK hdual hN1 hfrob hcomm
    (fun x y z => inj (by
      push_cast
      simp only [hSK, hdK]
      exact hS x y z))
    (fun x y => inj (by rw [hSK, hSK, hsymm]))
    (fun x => inj (by rw [hSK, hdK, hone]))
    (fun x y => inj (by rw [hSK, hSK, hSdual]))
    (fun x h => hd x (by rw [← hdK, h]; rfl))
    (fun x => inj (by rw [hdK, hdK, hddual]))
    (inj (by rw [hdK, hd1]; rfl))
    (fun x y => inj (by
      push_cast
      simp only [hSK, hdK, hθK]
      exact hθ x y))
    (fun x => inj (by rw [hθK, hθK, hθdual]))
    (inj (by rw [hθK, hθ1]; rfl))
    (fun x h => hθ0 x (by rw [← hθK, h]; rfl))
    σ.toRingEquiv hσθ
  have key' := congrArg ((↑) : ℚ⟮ζ⟯ → ℂ) key
  push_cast at key'
  simp only [hdK, hθK] at key'
  rw [mul_sum]
  have h2 : ∀ k, (∑ x, d x ^ 2) * (((σ (dK k) : ℚ⟮ζ⟯) : ℂ) * ν k) =
      ((σ.toRingEquiv (dK k) : ℚ⟮ζ⟯) : ℂ) *
        ∑ x, ∑ y, (N x y k : ℂ) * (d x * d y) * (θ x / θ y) ^ p := fun k => by
    rw [mul_left_comm, hν k,
      sum_dim_mul_fusion_mul_twist_reindex hdual hfrob hcomm hddual hθdual p k]
    rfl
  rw [sum_congr rfl fun k _ => h2 k, key']
  rfl

end ModularData
