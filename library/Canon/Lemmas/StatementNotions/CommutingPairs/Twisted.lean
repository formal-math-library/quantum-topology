import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Forms with values in a module

Let `D` be an odd derivation of an algebra `A`, and let operators `θ g` on a module `M` belong to
odd elements `y g` of `A`. They give a differential on `A ⊗ M`.

## Main definitions and results

* `StatementNotions.CommutingPairs.twist D y θ`: the differential.
* `StatementNotions.CommutingPairs.twist_map₂`: the differential of a product.
* `StatementNotions.CommutingPairs.twist_twist_tmul`: the square of the differential.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

variable {K A ι M N P : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] (D : A →ₗ[K] A)
  (y : ι → A)

/-- The *differential* on forms with values in a module on which the operators `θ` act. -/
def twist (θ : ι → Module.End K M) : A ⊗[K] M →ₗ[K] A ⊗[K] M :=
  D.rTensor M + ∑ g, TensorProduct.map (LinearMap.mulLeft K (y g)) (θ g)

@[simp]
theorem twist_tmul (θ : ι → Module.End K M) (u : A) (m : M) :
    twist D y θ (u ⊗ₜ m) = D u ⊗ₜ m + ∑ g, (y g * u) ⊗ₜ θ g m := by
  simp [twist, LinearMap.sum_apply]

/-- Linear maps that commute with the operators commute with the differentials. -/
theorem lTensor_twist {θ : ι → Module.End K M} {θ' : ι → Module.End K N} {l : M →ₗ[K] N}
    (hl : ∀ g m, l (θ g m) = θ' g (l m)) (X : A ⊗[K] M) :
    l.lTensor A (twist D y θ X) = twist D y θ' (l.lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y h h' => simp [h, h']
  | tmul u m => simp [hl]

variable {D y}

/-- The differential of coefficients. -/
theorem twist_rTensor {Q : Type*} [AddCommGroup Q] [Module K Q] {j : Q →ₗ[K] A}
    {d : ι → Module.End K Q} (hj : ∀ q, D (j q) = ∑ i, y i * j (d i q)) (θ : ι → Module.End K M)
    (a : Q ⊗[K] M) :
    twist D y θ (j.rTensor M a) = ∑ g, (LinearMap.mulLeft K (y g) ∘ₗ j).rTensor M
      ((d g).rTensor M a + (θ g).lTensor Q a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' =>
    simp only [map_add, h, h', Finset.sum_add_distrib]
    abel
  | tmul q m => simp [hj, sum_tmul, Finset.sum_add_distrib]

variable {ε : A →ₐ[K] A} (hD : ∀ u v, D (u * v) = D u * v + ε u * D v)
  (hy : ∀ g u, y g * u = ε u * y g)

include hD hy

/-- The differential of a product. -/
theorem twist_map₂ {θ : ι → Module.End K M} {θ' : ι → Module.End K N} {θ'' : ι → Module.End K P}
    {β : M →ₗ[K] N →ₗ[K] P} (hβ : ∀ g m n, θ'' g (β m n) = β (θ g m) n + β m (θ' g n))
    (X : A ⊗[K] M) (Y : A ⊗[K] N) :
    twist D y θ'' (TensorProduct.map₂ (LinearMap.mul K A) β X Y) =
      TensorProduct.map₂ (LinearMap.mul K A) β (twist D y θ X) Y +
        TensorProduct.map₂ (LinearMap.mul K A) β (ε.toLinearMap.rTensor M X) (twist D y θ' Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h']
    abel
  | tmul u m =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' =>
      simp only [map_add, h, h']
      abel
    | tmul v n =>
      have (g : ι) : y g * (u * v) = ε u * (y g * v) := by rw [← mul_assoc, hy, mul_assoc]
      simp only [map₂_apply_tmul, map_tmul, twist_tmul, LinearMap.mul_apply', map_add, map_sum,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.rTensor_tmul, hD, hβ, add_tmul,
        tmul_add, Finset.sum_add_distrib, AlgHom.toLinearMap_apply, mul_assoc, this]
      abel

/-- The square of the differential. -/
theorem twist_twist_tmul [CharZero K] (hε : ∀ g, ε (y g) = -y g) {c : ι → ι → ι → K}
    {θ : ι → Module.End K M} (hθ : ∀ g h m, θ g (θ h m) - θ h (θ g m) = ∑ k, c g h k • θ k m)
    (hDy : ∀ k, D (y k) = -((2 : K)⁻¹ • ∑ i, ∑ j, c i j k • (y i * y j))) (u : A) (m : M) :
    twist D y θ (twist D y θ (u ⊗ₜ m)) = D (D u) ⊗ₜ m := by
  let R := ∑ i, ∑ j, (y i * y j * u) ⊗ₜ[K] θ i (θ j m)
  have h₂ : ∑ i, ∑ j, (y j * y i * u) ⊗ₜ[K] θ j (θ i m) = R := Finset.sum_comm
  have h₃ : ∑ k, ∑ i, ∑ j, c i j k • (y i * y j * u) ⊗ₜ[K] θ k m = (2 : K) • R := by
    have h (i j : ι) : ∑ k, c i j k • (y i * y j * u) ⊗ₜ[K] θ k m =
        (y i * y j * u) ⊗ₜ θ i (θ j m) + (y j * y i * u) ⊗ₜ θ j (θ i m) := by
      have hij : y i * y j = -(y j * y i) := by rw [hy, hε, neg_mul]
      simp only [← tmul_smul, ← tmul_sum, ← hθ]
      rw [tmul_sub, sub_eq_add_neg, ← neg_tmul, ← neg_mul, hij, neg_neg]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_)
    simp only [h, Finset.sum_add_distrib, h₂, two_smul]
    rfl
  have h₁ : ∑ k, (D (y k) * u) ⊗ₜ[K] θ k m = -R := by
    simp only [hDy, neg_mul, smul_mul_assoc, Finset.sum_mul, neg_tmul, ← smul_tmul', sum_tmul,
      Finset.sum_neg_distrib, ← Finset.smul_sum, h₃, inv_smul_smul₀ (two_ne_zero' K)]
  simp only [twist_tmul, map_add, map_sum, hD, hε, neg_mul, add_tmul, neg_tmul,
    Finset.sum_add_distrib, ← mul_assoc, h₁, h₂, Finset.sum_neg_distrib]
  abel

end StatementNotions.CommutingPairs
