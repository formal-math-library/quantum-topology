import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BosonTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Base

/-!
# The Kashiwara operators of the boson tensor product

On `V(λ) ⊗ f` the operator `e_i` is locally nilpotent, so every element is uniquely a sum of
`Θ_i^(m) z` with `e_i z = 0`; this defines the Kashiwara operators, and linear maps that
intertwine the two pairs of operators intertwine them.

## Main definitions

* `Canon.BosonTensor.kashiwaraF`, `Canon.BosonTensor.kashiwaraE`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BosonTensor

open NegativeHalf QuantumGroup StringDecomposition

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

lemma exists_E_pow_mul_K (i : I) (γ : I →₀ ℤ) (k : ℕ) : ∃ c : RatFunc ℚ,
    (E i : QuantumGroup D.rootLattice qVar) ^ k * K γ = c • (K γ * E i ^ k) := by
  have h : (E i : QuantumGroup D.rootLattice qVar) * K γ =
      ((qVar ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (K γ * E i) := by
    rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul]
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨_, by rw [pow_succ', mul_assoc, hc, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      smul_smul, mul_assoc]⟩

lemma eDer_pow_thetaT {i l : I} (m : ℕ) (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D)
    (h : (eDer D (HighestWeightModule D n) i ^ m) A = 0) :
    (eDer D (HighestWeightModule D n) i ^ (m + 1)) (thetaT D _ l A) = 0 := by
  classical
  induction m generalizing A with
  | zero => rw [pow_zero, Module.End.one_apply] at h; simp [h]
  | succ m ih =>
    have hA : (eDer D (HighestWeightModule D n) i ^ m) (eDer D _ i A) = 0 := by
      rwa [pow_succ, Module.End.mul_apply] at h
    rw [pow_succ, Module.End.mul_apply, eDer_thetaT, map_add, map_smul, ih _ hA, smul_zero,
      add_zero]
    split_ifs
    · exact h
    · exact map_zero _

/-- The operators `e_i` are locally nilpotent on `V(λ) ⊗ f`. -/
lemma exists_eDer_pow_eq_zero (i : I)
    (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    ∃ m, (eDer D (HighestWeightModule D n) i ^ m) A = 0 := by
  induction A using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add A B hA hB =>
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨a + b, ?_⟩
    rw [map_add, add_comm a b, pow_add, Module.End.mul_apply, ha, map_zero, zero_add, ← pow_add,
      add_comm b a, pow_add, Module.End.mul_apply, hb, map_zero]
  | tmul m x =>
    induction x using induction_left generalizing m with
    | one =>
      obtain ⟨k, hk⟩ := ((highestWeightModule_isIntegrable D n).2 i m).1
      refine ⟨k, ?_⟩
      induction k generalizing m with
      | zero => rw [pow_zero, one_smul] at hk; simp [hk]
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply, eDer_tmul, skewDerivation_one,
          TensorProduct.tmul_zero, add_zero, map_smul, ih, smul_zero]
        obtain ⟨c, hc⟩ := exists_E_pow_mul_K (D := D) i (D.rootLattice.root i) k
        rw [← mul_smul, ← mul_assoc, Ki_eq, hc, smul_mul_assoc, mul_assoc, ← pow_succ, smul_assoc,
          mul_smul, hk, smul_zero, smul_zero]
    | theta l x ih =>
      obtain ⟨a, ha⟩ := ih ((K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • m)
      obtain ⟨b, hb⟩ := ih ((F l : QuantumGroup D.rootLattice qVar) •
        (K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • m)
      have e : m ⊗ₜ[RatFunc ℚ] (theta l * x) =
          thetaT D _ l (((K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ x) -
            ((F l : QuantumGroup D.rootLattice qVar) •
              (K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • m) ⊗ₜ x := by
        rw [thetaT_tmul, ← mul_smul (Ki l), Ki_eq, K_mul_K_neg, one_smul, add_sub_cancel_left]
      refine ⟨b + (a + 1), ?_⟩
      rw [e, map_sub, pow_add, Module.End.mul_apply, eDer_pow_thetaT a _ ha, map_zero, zero_sub,
        ← pow_add, add_comm b, pow_add, Module.End.mul_apply, hb, map_zero, neg_zero]
    | add u w hu hw =>
      obtain ⟨a, ha⟩ := hu m
      obtain ⟨b, hb⟩ := hw m
      refine ⟨a + b, ?_⟩
      rw [TensorProduct.tmul_add, map_add, add_comm a b, pow_add, Module.End.mul_apply, ha,
        map_zero, zero_add, ← pow_add, add_comm b a, pow_add, Module.End.mul_apply, hb, map_zero]
    | smul c u hu =>
      obtain ⟨a, ha⟩ := hu m
      exact ⟨a, by rw [TensorProduct.tmul_smul, map_smul, ha, smul_zero]⟩

variable (D n) in
/-- The divided power `Θ_i^(m)`. -/
def dividedTheta (i : I) (m : ℕ) :
    Module.End (RatFunc ℚ) (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
  dividedPow (thetaT D (HighestWeightModule D n) i) (qFactorial (qVar ^ D.d i)) m

lemma dividedTheta_bijective (i : I) : Function.Bijective
    (Finsupp.lsum (RatFunc ℚ) fun m => dividedTheta D n i m ∘ₗ
      (LinearMap.ker (eDer D (HighestWeightModule D n) i)).subtype) := by
  classical
  refine boson_bijective
    (a := (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) (fun A => ?_)
    (exists_eDer_pow_eq_zero i)
    (qFactorial_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i))
    (sum_qi_pow_ne_zero i)
  rw [eDer_thetaT, if_pos rfl, D.dot_self, ← zpow_natCast qVar (D.d i), ← zpow_mul,
    show -(2 * (D.d i : ℤ)) = (D.d i : ℤ) * -2 by ring]

variable (D n) in
/-- The decomposition of `V(λ) ⊗ f` as the sum of the `Θ_i^(m) ker e_i`. -/
def stringEquiv (i : I) : (ℕ →₀ LinearMap.ker (eDer D (HighestWeightModule D n) i)) ≃ₗ[RatFunc ℚ]
    HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D :=
  LinearEquiv.ofBijective _ (dividedTheta_bijective i)

variable (D n) in
/-- The Kashiwara operator `f̃_i` of `V(λ) ⊗ f`. -/
def kashiwaraF (i : I) :
    Module.End (RatFunc ℚ) (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
  (Finsupp.lsum (RatFunc ℚ) fun m => dividedTheta D n i (m + 1) ∘ₗ
      (LinearMap.ker (eDer D (HighestWeightModule D n) i)).subtype) ∘ₗ
    (stringEquiv D n i).symm.toLinearMap

variable (D n) in
/-- The Kashiwara operator `ẽ_i` of `V(λ) ⊗ f`. -/
def kashiwaraE (i : I) :
    Module.End (RatFunc ℚ) (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
  (Finsupp.lsum (RatFunc ℚ) fun m => (if m = 0 then 0 else dividedTheta D n i (m - 1)) ∘ₗ
      (LinearMap.ker (eDer D (HighestWeightModule D n) i)).subtype) ∘ₗ
    (stringEquiv D n i).symm.toLinearMap

variable {i : I} {z : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D}

lemma stringEquiv_symm_apply (hz : eDer D _ i z = 0) (m : ℕ) :
    (stringEquiv D n i).symm (dividedTheta D n i m z) =
      Finsupp.single m ⟨z, LinearMap.mem_ker.2 hz⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  simp [stringEquiv]

lemma kashiwaraF_dividedTheta (hz : eDer D _ i z = 0) (m : ℕ) :
    kashiwaraF D n i (dividedTheta D n i m z) = dividedTheta D n i (m + 1) z := by
  simp [kashiwaraF, stringEquiv_symm_apply hz]

lemma kashiwaraE_dividedTheta (hz : eDer D _ i z = 0) (m : ℕ) :
    kashiwaraE D n i (dividedTheta D n i (m + 1) z) = dividedTheta D n i m z := by
  simp [kashiwaraE, stringEquiv_symm_apply hz]

@[simp] lemma dividedTheta_zero (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    dividedTheta D n i 0 A = A := by
  simp [dividedTheta, dividedPow, qFactorial_zero]

lemma kashiwaraE_eq_zero (hz : eDer D _ i z = 0) : kashiwaraE D n i z = 0 := by
  have h := stringEquiv_symm_apply hz 0
  rw [dividedTheta_zero] at h
  simp [kashiwaraE, h]

/-- To prove a linear property of every element it is enough to prove it on every string. -/
lemma string_induction (i : I)
    {motive : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D → Prop} (zero : motive 0)
    (add : ∀ A B, motive A → motive B → motive (A + B))
    (string : ∀ m z, eDer D _ i z = 0 → motive (dividedTheta D n i m z))
    (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) : motive A := by
  obtain ⟨s, rfl⟩ := (stringEquiv D n i).surjective A
  induction s using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single m z =>
    rw [stringEquiv, LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    exact string m _ (LinearMap.mem_ker.1 z.2)

lemma negativeHalf_string_induction (i : I) {motive : NegativeHalf D → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (string : ∀ m u, skewDerivation i u = 0 → motive (dividedPower i m * u))
    (x : NegativeHalf D) : motive x := by
  obtain ⟨s, rfl⟩ := (dividedPowerEquiv D i).surjective x
  induction s using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single m u =>
    rw [dividedPowerEquiv, LinearEquiv.ofBijective_apply, Finsupp.lsum_single]
    exact string m _ (LinearMap.mem_ker.1 u.2)

section Intertwine

variable {J : NegativeHalf D →ₗ[RatFunc ℚ] HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D}
  (hθ : ∀ x, J (theta i * x) = thetaT D _ i (J x))
  (he : ∀ x, J (skewDerivation i x) = eDer D _ i (J x))

include hθ

lemma map_dividedPower_mul (m : ℕ) (x : NegativeHalf D) :
    J (dividedPower i m * x) = dividedTheta D n i m (J x) := by
  rw [dividedPower, smul_mul_assoc, map_smul, dividedTheta, dividedPow, LinearMap.smul_apply]
  congr 1
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, hθ, ih, pow_succ', Module.End.mul_apply]

include he

/-- A map that intertwines `θ_i`, `e'_i` with `Θ_i`, `e_i` intertwines the operators `f̃_i`. -/
lemma map_kashiwaraF (x : NegativeHalf D) :
    J (NegativeHalf.kashiwaraF D i x) = kashiwaraF D n i (J x) := by
  induction x using negativeHalf_string_induction i with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | string m u hu =>
    rw [NegativeHalf.kashiwaraF_dividedPower_mul hu, map_dividedPower_mul hθ,
      map_dividedPower_mul hθ, kashiwaraF_dividedTheta (by rw [← he, hu, map_zero])]

/-- A map that intertwines `θ_i`, `e'_i` with `Θ_i`, `e_i` intertwines the operators `ẽ_i`. -/
lemma map_kashiwaraE (x : NegativeHalf D) :
    J (NegativeHalf.kashiwaraE D i x) = kashiwaraE D n i (J x) := by
  induction x using negativeHalf_string_induction i with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | string m u hu =>
    have h0 : eDer D _ i (J u) = 0 := by rw [← he, hu, map_zero]
    cases m with
    | zero =>
      have h1 : dividedPower i 0 * u = u := by simp [dividedPower, qFactorial_zero]
      rw [h1, NegativeHalf.kashiwaraE_eq_zero hu, map_zero, kashiwaraE_eq_zero h0]
    | succ m =>
      rw [NegativeHalf.kashiwaraE_dividedPower_mul hu, map_dividedPower_mul hθ,
        map_dividedPower_mul hθ, kashiwaraE_dividedTheta h0]

end Intertwine

/-- `x ↦ x (v_λ ⊗ 1)` intertwines the operators `f̃_i`. -/
lemma embed_kashiwaraF (i : I) (x : NegativeHalf D) :
    embed (highestWeightVector D n) (NegativeHalf.kashiwaraF D i x) =
      kashiwaraF D n i (embed (highestWeightVector D n) x) :=
  map_kashiwaraF (embed_theta_mul i) (embed_skewDerivation E_smul_highestWeightVector i) x

/-- `x ↦ x (v_λ ⊗ 1)` intertwines the operators `ẽ_i`. -/
lemma embed_kashiwaraE (i : I) (x : NegativeHalf D) :
    embed (highestWeightVector D n) (NegativeHalf.kashiwaraE D i x) =
      kashiwaraE D n i (embed (highestWeightVector D n) x) :=
  map_kashiwaraE (embed_theta_mul i) (embed_skewDerivation E_smul_highestWeightVector i) x

/-- When `n i = 0` the operator `f̃_i` acts on `v_λ ⊗ f` through the second factor. -/
lemma kashiwaraF_highestWeightVector_tmul {i : I} (hi : n i = 0) (x : NegativeHalf D) :
    kashiwaraF D n i (highestWeightVector D n ⊗ₜ x) =
      highestWeightVector D n ⊗ₜ NegativeHalf.kashiwaraF D i x :=
  (map_kashiwaraF (J := TensorProduct.mk (RatFunc ℚ) _ _ (highestWeightVector D n))
    (fun y => (thetaT_highestWeightVector_tmul hi y).symm)
    (fun y => (eDer_highestWeightVector_tmul hi y).symm) x).symm

lemma embedAdjoint_dividedTheta (i : I) (m : ℕ)
    (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    embedAdjoint D n (dividedTheta D n i m A) = dividedPower i m * embedAdjoint D n A := by
  rw [dividedPower, smul_mul_assoc, dividedTheta, dividedPow, LinearMap.smul_apply, map_smul]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, embedAdjoint_thetaT, ih, pow_succ', mul_assoc]

/-- The adjoint of `x ↦ x (v_λ ⊗ 1)` intertwines the operators `f̃_i`. -/
lemma embedAdjoint_kashiwaraF (i : I) (A : HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :
    embedAdjoint D n (kashiwaraF D n i A) =
      NegativeHalf.kashiwaraF D i (embedAdjoint D n A) := by
  induction A using string_induction i with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | string m z hz =>
    rw [kashiwaraF_dividedTheta hz, embedAdjoint_dividedTheta, embedAdjoint_dividedTheta,
      NegativeHalf.kashiwaraF_dividedPower_mul (by rw [← embedAdjoint_eDer, hz, map_zero])]

end Canon.BosonTensor

end
