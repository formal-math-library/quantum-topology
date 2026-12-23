/-
The anti-involution of the quantum group that fixes the Chevalley generators and inverts the
torus.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# The anti-involution `σ` of `U_q(𝔤)`

The Drinfeld–Jimbo relations of `QuantumGroup.Uq k q R` are stable under reversing all products
while replacing every `K_μ` by `K_μ⁻¹ = K_(-μ)`.  Hence there is a unique `k`-linear map
`σ : U_q(𝔤) → U_q(𝔤)` with

* `σ 1 = 1` and `σ (x y) = σ y · σ x`;
* `σ E_i = E_i`, `σ F_i = F_i`, `σ K_μ = K_(-μ)`;

and it is an involution.  This is the anti-automorphism that conjugates Lusztig's braid operators
into their inverses.

## Main definitions and results

* `Uq.sigmaHom`: `σ` as an algebra map into the opposite algebra.
* `Uq.sigma`: `σ` as a linear endomorphism, with `Uq.sigma_one`, `Uq.sigma_mul`, `Uq.sigma_E`,
  `Uq.sigma_F`, `Uq.sigma_K`, `Uq.sigma_sigma`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section Def

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The anti-involution `σ` of `U_q(𝔤)` as an algebra map into the opposite algebra: it sends
`E_i`, `F_i`, `K_μ` to (the classes of) `E_i`, `F_i`, `K_(-μ)`. -/
noncomputable def sigmaHom : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  lift (fun i => MulOpposite.op (E k q R i)) (fun i => MulOpposite.op (F k q R i))
    (fun μ => MulOpposite.op (K k q R (-μ)))
    (by rw [neg_zero, K_zero, MulOpposite.op_one])
    (fun μ ν => by rw [← MulOpposite.op_mul, K_mul_K, neg_add_rev])
    (fun μ i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, K_mul_E, smul_smul,
        ← Units.val_mul, ← zpow_add, map_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul])
    (fun μ i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, K_mul_F, smul_smul,
        ← Units.val_mul, ← zpow_add, map_neg, neg_neg, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul])
    (fun i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul, neg_neg, ← neg_sub (E k q R i * F k q R i), E_mul_F_sub,
        ← smul_neg, neg_sub])
    (fun i j hij => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, E_mul_F_comm hij])
    (fun _ _ hij => qSerre_op_eq_zero _ _ (qSerre_E hij))
    (fun _ _ hij => qSerre_op_eq_zero _ _ (qSerre_F hij))

/-- The anti-involution `σ` of `U_q(𝔤)`: the linear endomorphism that reverses products, fixes
the `E_i` and the `F_i`, and sends `K_μ` to `K_(-μ)`. -/
noncomputable def sigma : Uq k q R →ₗ[k] Uq k q R :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (sigmaHom k q R).toLinearMap

end Def

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `σ` is the unopposite of `Uq.sigmaHom`. -/
theorem sigma_apply (x : Uq k q R) : sigma k q R x = MulOpposite.unop (sigmaHom k q R x) :=
  rfl

/-- `σ` fixes the unit. -/
@[simp]
theorem sigma_one : sigma k q R 1 = 1 := by
  rw [sigma_apply, map_one, MulOpposite.unop_one]

/-- `σ` reverses products. -/
theorem sigma_mul (x y : Uq k q R) : sigma k q R (x * y) = sigma k q R y * sigma k q R x := by
  rw [sigma_apply, map_mul, MulOpposite.unop_mul, ← sigma_apply, ← sigma_apply]

/-- `σ` fixes the scalars. -/
@[simp]
theorem sigma_algebraMap (r : k) :
    sigma k q R (algebraMap k (Uq k q R) r) = algebraMap k (Uq k q R) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, sigma_one]

/-- `σ` fixes `E_i`. -/
@[simp]
theorem sigma_E (i : I) : sigma k q R (E k q R i) = E k q R i := by
  rw [sigma_apply, sigmaHom, lift_E, MulOpposite.unop_op]

/-- `σ` fixes `F_i`. -/
@[simp]
theorem sigma_F (i : I) : sigma k q R (F k q R i) = F k q R i := by
  rw [sigma_apply, sigmaHom, lift_F, MulOpposite.unop_op]

/-- `σ` inverts the torus: it sends `K_μ` to `K_(-μ)`. -/
@[simp]
theorem sigma_K (μ : Λ) : sigma k q R (K k q R μ) = K k q R (-μ) := by
  rw [sigma_apply, sigmaHom, lift_K, MulOpposite.unop_op]

/-- `σ` is an involution. -/
@[simp]
theorem sigma_sigma (x : Uq k q R) : sigma k q R (sigma k q R x) = x := by
  induction x using induction_on with
  | algebraMap r => rw [sigma_algebraMap, sigma_algebraMap]
  | E i => rw [sigma_E, sigma_E]
  | F i => rw [sigma_F, sigma_F]
  | K μ => rw [sigma_K, sigma_K, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [sigma_mul, sigma_mul, hx, hy]

end Uq

end QuantumGroup
