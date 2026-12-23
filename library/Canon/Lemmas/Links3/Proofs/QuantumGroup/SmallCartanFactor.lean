/-
The Cartan factor of the R-matrix for the small quantum group of `sl₂` and the official one.
-/
import Canon.Bridge.Proofs.HenningsSmall.SmallWeights
import Canon.Lemmas.StatementNotions.ClusterRealisation.CartanConjugation
import Canon.StatementNotions.ClusterRealisation.UniversalRMatrix

/-!
# The Cartan factor of the R-matrix of quantum `sl₂`

The official Cartan factor `q ^ (∑ c i j H i ⊗ H' j)` is for a parameter `q` that is no root of
unity, while the small quantum group of the proofs is at a root of unity.  For `sl₂` both are
`q ^ (H H' / 2)` for the logarithms `H` and `H'` of two elements, `K ⊗ 1` and `1 ⊗ K'` for the
official one and `K ⊗ 1` and `1 ⊗ K` for that of the proofs.  This law is
`Published3.Links.IsCartanFactor`, and in the small quantum group only one element satisfies it.
With `1 ⊗ K⁻¹` in place of `1 ⊗ K`, as in the quotient by `K K' = 1`, it is the inverse.

## Main results

* `Published3.Links.cartanR_agreement`: the official Cartan factor satisfies the law, and in the
  small quantum group the law holds for the Cartan factor of the proofs alone.
* `Published3.Links.weightPair_agreement`: the same for the Cartan factor in weight idempotents,
  which with the exponent `s` is the `s`-th power.
* `Published3.Links.isCartanFactor_inv_iff`: the law with `K⁻¹` in the second factor.
-/

noncomputable section

open QuantumGroup TensorProduct UqSl2 UqSl2.SmallR

namespace Published3.Links

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The element `R` is `q ^ (H H' / 2)` for the logarithms `H` of `K` and `H'` of `K'` in the root
lattice of `sl₂`: it multiplies an element on which `K` and `K'` are `q ^ (2 a)` and `q ^ (2 b)` by
`q ^ (2 a b)`. -/
def IsCartanFactor {A : Type*} [Semiring A] [Algebra k A] (K K' R : A) : Prop :=
  ∀ (a b : ℤ) (x : A), K * x = ((q ^ (2 * a) : kˣ) : k) • x →
    K' * x = ((q ^ (2 * b) : kˣ) : k) • x → R * x = ((q ^ (2 * a * b) : kˣ) : k) • x

/-- An element fixed up to a scalar `c` by the function `g` is supported where `g` is `c`. -/
private theorem ite_mul_of_mul_eq_smul {S A : Type*} [Ring A] [Algebra k A] (φ : (S → k) →ₐ[k] A)
    {g : S → k} {c : k} {x : A} (h : φ g * x = c • x) [DecidablePred fun s => g s = c] :
    φ (fun s => if g s = c then 1 else 0) * x = x := by
  have h1 : φ (fun s => (g s - c)⁻¹) * (φ g * x - c • x) = 0 := by rw [h, sub_self, mul_zero]
  have h2 : φ g * x - c • x = φ (fun s => g s - c) * x := by
    rw [show (fun s => g s - c) = g - algebraMap k _ c from rfl, map_sub, AlgHom.commutes, sub_mul,
      Algebra.smul_def]
  rw [h2, ← mul_assoc, ← map_mul] at h1
  have h3 : (fun s => if g s = c then (1 : k) else 0) =
      1 - (fun s => (g s - c)⁻¹) * fun s => g s - c := by
    funext s
    by_cases hs : g s = c
    · simp [hs]
    · simp [hs, inv_mul_cancel₀ (sub_ne_zero.2 hs)]
  rw [h3, map_sub, map_one, sub_mul, one_mul, h1, sub_zero]

/-- Functions `f`, `g` and `g'`: where `g = c` and `g' = c'` the function `f` is `d`. -/
private theorem mul_eq_smul_of_forall {S A : Type*} [Ring A] [Algebra k A] (φ : (S → k) →ₐ[k] A)
    {f g g' : S → k} {c c' d : k} (hf : ∀ s, g s = c → g' s = c' → f s = d) {x : A}
    (h : φ g * x = c • x) (h' : φ g' * x = c' • x) : φ f * x = d • x := by
  classical
  have e := ite_mul_of_mul_eq_smul φ h
  have e' := ite_mul_of_mul_eq_smul φ h'
  have hd : f * ((fun s => if g s = c then 1 else 0) * (fun s => if g' s = c' then 1 else 0)) =
      d • ((fun s => if g s = c then 1 else 0) * (fun s => if g' s = c' then 1 else 0)) := by
    funext s
    by_cases hs : g s = c <;> by_cases hs' : g' s = c' <;> simp [hs, hs', hf s]
  calc φ f * x = φ f * (φ (fun s => if g s = c then 1 else 0) *
        (φ (fun s => if g' s = c' then 1 else 0) * x)) := by rw [e', e]
    _ = d • (φ (fun s => if g s = c then 1 else 0) *
        (φ (fun s => if g' s = c' then 1 else 0) * x)) := by
      rw [← mul_assoc (φ _) (φ _) x, ← map_mul, ← mul_assoc, ← map_mul, hd, map_smul,
        smul_mul_assoc]
    _ = d • x := by rw [e', e]

open StatementNotions.ClusterRealisation in
/-- The official Cartan factor for `sl₂` is `q ^ (H H' / 2)`, for every `q` in its domain, that is
for `q` no root of unity. -/
theorem isCartanFactor_cartanR (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) :
    IsCartanFactor q (ofTensorSquare k q 1 (BorelDouble.K k q 1 0 ⊗ₜ 1))
      (ofTensorSquare k q 1 (1 ⊗ₜ BorelDouble.K' k q 1 0))
      (StatementNotions.ClusterRealisation.cartanR k q 1) := by
  intro a b x hx hx'
  let φ : ((Fin 1 → ℤ) × (Fin 1 → ℤ) → k) →ₐ[k] TensorCompletion k q 1 :=
    { (HahnSeries.C : _ →+* TensorCompletion k q 1).comp
        (LogExtension.ofFun q (fun i : Fin 1 => BorelDouble.K k q 1 i ⊗ₜ[k] 1)
          fun i => (1 : BorelDouble k q 1) ⊗ₜ[k] BorelDouble.K' k q 1 i).toRingHom with
      commutes' := fun c => congrArg HahnSeries.C (AlgHom.commutes _ c) }
  have hinj {m m' : ℤ} (h : ((q ^ m : kˣ) : k) = ((q ^ m' : kˣ) : k)) : m = m' := by
    by_contra hne
    refine hq (m - m') (sub_ne_zero.2 hne) ?_
    rw [zpow_sub, Units.ext h, mul_inv_cancel]
  have hA (v : Fin 1 → ℤ) : (CartanMatrix.A 1).mulVec v 0 = 2 * v 0 := by
    simp [Matrix.mulVec, dotProduct, CartanMatrix.A]
  have hK : ofTensorSquare k q 1 (BorelDouble.K k q 1 0 ⊗ₜ 1) =
      φ fun h => ((q ^ (2 * h.1 0) : kˣ) : k) := by
    have h1 := RingQuot.mkAlgHom_rel k (LogRel.exp (q := q)
      (K := fun i : Fin 1 => BorelDouble.K k q 1 i ⊗ₜ[k] 1)
      (K' := fun i => (1 : BorelDouble k q 1) ⊗ₜ[k] BorelDouble.K' k q 1 i) 0)
    simp only [hA] at h1
    rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    refine (gradedMap_gen _ _ (.K 0)).trans ?_
    rw [show genHeight (.K (0 : Fin 1)) = 0 from rfl, mul_zero]
    exact congrArg (HahnSeries.single 0) h1
  have hK' : ofTensorSquare k q 1 (1 ⊗ₜ BorelDouble.K' k q 1 0) =
      φ fun h => ((q ^ (2 * h.2 0) : kˣ) : k) := by
    have h1 := RingQuot.mkAlgHom_rel k (LogRel.exp' (q := q)
      (K := fun i : Fin 1 => BorelDouble.K k q 1 i ⊗ₜ[k] 1)
      (K' := fun i => (1 : BorelDouble k q 1) ⊗ₜ[k] BorelDouble.K' k q 1 i) 0)
    simp only [hA] at h1
    rw [ofTensorSquare, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine (gradedMap_gen _ _ (.K' 0)).trans ?_
    rw [show genHeight (.K' (0 : Fin 1)) = 0 from rfl, mul_zero]
    exact congrArg (HahnSeries.single 0) h1
  rw [hK] at hx
  rw [hK'] at hx'
  refine mul_eq_smul_of_forall φ (fun s hs hs' => ?_) hx hx'
  have h1 := hinj hs
  have h2 := hinj hs'
  rw [sum_inverseCartan, Int.floor_intCast, dotProduct, Fin.sum_univ_one, hA,
    show s.1 0 = a by omega, show s.2 0 = b by omega]

variable (ℓ : ℕ) [IsSmallRoot q ℓ]

/-- The product of two idempotents, on which `K ⊗ 1` and `1 ⊗ K` are `q ^ (2 a)` and `q ^ (2 b)`. -/
private theorem K_mul_kProj_tmul (a b : ℕ) :
    (toSmall q ℓ (gen .K) ⊗ₜ[k] 1 * kProj q ℓ a ⊗ₜ[k] kProj q ℓ b =
      ((q ^ (2 * (a : ℤ)) : kˣ) : k) • kProj q ℓ a ⊗ₜ[k] kProj q ℓ b) ∧
    1 ⊗ₜ[k] toSmall q ℓ (gen .K) * kProj q ℓ a ⊗ₜ[k] kProj q ℓ b =
      ((q ^ (2 * (b : ℤ)) : kˣ) : k) • kProj q ℓ a ⊗ₜ[k] kProj q ℓ b := by
  have h (c : ℕ) : qp q ^ c = ((q ^ (2 * (c : ℤ)) : kˣ) : k) := by
    rw [qp, ← Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast]
    push_cast
    rfl
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_kProj,
    K_mul_kProj, one_mul, one_mul, h, h, smul_tmul', tmul_smul]
  exact ⟨rfl, rfl⟩

/-- An element is determined by its products with the `P_a ⊗ P_b`. -/
private theorem eq_of_mul_kProj_tmul {R S : SmallU q ℓ ⊗[k] SmallU q ℓ}
    (h : ∀ a b : ℕ, R * kProj q ℓ a ⊗ₜ[k] kProj q ℓ b = S * kProj q ℓ a ⊗ₜ[k] kProj q ℓ b) :
    R = S := by
  have h1 : ∑ a ∈ Finset.range ℓ, ∑ b ∈ Finset.range ℓ, kProj q ℓ a ⊗ₜ[k] kProj q ℓ b = 1 := by
    simp only [← tmul_sum, sum_kProj, ← sum_tmul, Algebra.TensorProduct.one_def]
  rw [← mul_one R, ← mul_one S, ← h1]
  simp only [Finset.mul_sum, h]

/-- The power `q ^ (2 a)` depends on `a` modulo `ℓ` only. -/
private theorem exists_nat_lt (a : ℤ) : ∃ n : ℕ, n < ℓ ∧ (q ^ 2) ^ a = (q ^ 2) ^ n := by
  have hℓ : (0 : ℤ) < ℓ := by exact_mod_cast IsSmallRoot.pos q (ℓ := ℓ)
  have h : (q ^ 2) ^ ℓ = 1 := Units.ext (by
    simpa using (IsSmallRoot.isPrimitiveRoot (q := q) (ℓ := ℓ)).pow_eq_one)
  refine ⟨(a % ℓ).toNat, by have := Int.emod_lt_of_pos a hℓ; omega, ?_⟩
  rw [zpow_eq_zpow_emod' a h, ← zpow_natCast _ (a % ℓ).toNat,
    Int.toNat_of_nonneg (Int.emod_nonneg a hℓ.ne')]

/-- The Cartan factor of the small quantum group is the only element of its tensor square that is
`q ^ (H H' / 2)`. -/
theorem isCartanFactor_iff (R : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .K)) R ↔
      R = UqSl2.cartanR q ℓ := by
  have hR : IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .K))
      (UqSl2.cartanR q ℓ) := by
    intro a b x hx hx'
    obtain ⟨m, hm, ha⟩ := exists_nat_lt q ℓ a
    obtain ⟨n, hn, hb⟩ := exists_nat_lt q ℓ b
    have hpow {y : SmallU q ℓ ⊗[k] SmallU q ℓ} {c : k} (h : y * x = c • x) (i : ℕ) :
        y ^ i * x = c ^ i • x := by
      induction i with
      | zero => rw [pow_zero, pow_zero, one_mul, one_smul]
      | succ i ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
    have hij (i j : ℕ) : (toSmall q ℓ (gen .K) ^ i) ⊗ₜ[k] (toSmall q ℓ (gen .K) ^ j) * x =
        (((q ^ (2 * a) : kˣ) : k) ^ i * ((q ^ (2 * b) : kˣ) : k) ^ j) • x := by
      have h : (toSmall q ℓ (gen .K) ^ i) ⊗ₜ[k] (toSmall q ℓ (gen .K) ^ j) =
          (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) ^ i * (1 ⊗ₜ[k] toSmall q ℓ (gen .K)) ^ j := by
        rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
          Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, one_mul, mul_one]
      rw [h, mul_assoc, hpow hx', mul_smul_comm, hpow hx, smul_smul, mul_comm]
    rw [cartanR_eq_sum, Finset.sum_mul]
    simp only [Finset.sum_mul, smul_mul_assoc, hij, smul_smul, ← Finset.sum_smul]
    congr 1
    have h2 (c : ℤ) : q ^ (2 * c) = (q ^ 2) ^ c := zpow_mul q 2 c
    have hab : q ^ (2 * a * b) = (q ^ 2) ^ (m * n) := by
      rw [mul_assoc, h2, zpow_mul, ha, ← zpow_natCast, zpow_comm, hb, pow_mul, zpow_natCast,
        pow_right_comm]
    rw [hab, h2, h2, ha, hb]
    have hs (i : ℕ) (hi : i ∈ Finset.range ℓ) : ∑ j ∈ Finset.range ℓ, (ℓ : k)⁻¹ * qm q ^ (i * j) *
        ((((q ^ 2) ^ m : kˣ) : k) ^ i * (((q ^ 2) ^ n : kˣ) : k) ^ j) =
          if n = i then qp q ^ (m * i) else 0 := by
      have h := sum_geom (q := q) n i hn (Finset.mem_range.1 hi)
      rw [Finset.sum_congr rfl fun j _ => show (ℓ : k)⁻¹ * qm q ^ (i * j) *
        ((((q ^ 2) ^ m : kˣ) : k) ^ i * (((q ^ 2) ^ n : kˣ) : k) ^ j) =
          (ℓ : k)⁻¹ * qp q ^ (m * i) * (qp q ^ n * qm q ^ i) ^ j by
            rw [Units.val_pow_eq_pow_val _ m, Units.val_pow_eq_pow_val _ n]; ring,
        ← Finset.mul_sum, h]
      split_ifs
      · rw [mul_right_comm, inv_mul_cancel₀ (ell_ne_zero q ℓ), one_mul]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hn),
      ← Units.val_pow_eq_pow_val]
  refine ⟨fun h => eq_of_mul_kProj_tmul q ℓ fun a b => ?_, fun h => h ▸ hR⟩
  obtain ⟨h1, h2⟩ := K_mul_kProj_tmul q ℓ a b
  rw [h _ _ _ h1 h2, hR _ _ _ h1 h2]

/-- With `K' = K⁻¹` in the second factor the law holds for the inverse Cartan factor alone. -/
theorem isCartanFactor_inv_iff (R : SmallU q ℓ ⊗[k] SmallU q ℓ) :
    IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .Kinv)) R ↔
      R = UqSl2.cartanRInv q ℓ := by
  have hlaw := (isCartanFactor_iff q ℓ _).2 rfl
  have hflip {x : SmallU q ℓ ⊗[k] SmallU q ℓ} {u : kˣ} {y z : SmallU q ℓ} (hyz : y * z = 1)
      (h : 1 ⊗ₜ[k] z * x = (u : k) • x) : 1 ⊗ₜ[k] y * x = ((u⁻¹ : kˣ) : k) • x := by
    have h1 := congrArg (fun w => ((u⁻¹ : kˣ) : k) • (1 ⊗ₜ[k] y * w)) h
    simp only [mul_smul_comm, smul_smul, Units.inv_mul, one_smul] at h1
    rw [← h1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hyz,
      ← Algebra.TensorProduct.one_def, one_mul]
  have hR : IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .Kinv))
      (UqSl2.cartanRInv q ℓ) := by
    intro a b x hx hx'
    have h := hflip K_mul_Kinv' hx'
    rw [← zpow_neg, ← mul_neg] at h
    have h1 := congrArg (fun w => ((q ^ (2 * a * b) : kˣ) : k) • (cartanRInv q ℓ * w))
      (hlaw a (-b) x hx h)
    simp only [← mul_assoc, cartanRInv_mul_cartanR, one_mul, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, mul_neg, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul] at h1
    exact h1.symm
  refine ⟨fun h => eq_of_mul_kProj_tmul q ℓ fun a b => ?_, fun h => h ▸ hR⟩
  obtain ⟨h1, h2⟩ := K_mul_kProj_tmul q ℓ a b
  have h3 := hflip Kinv_mul_K' h2
  rw [← zpow_neg, ← mul_neg] at h3
  rw [h _ _ _ h1 h3, hR _ _ _ h1 h3]

/-- The factor with the exponent `s` is the `s`-th power of the Cartan factor. -/
theorem weightPair_eq_zpow [NeZero ℓ] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (s : ℤ) :
    UqSl2.weightPair q ℓ s =
      ((isUnit_cartanR (q := q) (ℓ := ℓ)).unit ^ s : (SmallU q ℓ ⊗[k] SmallU q ℓ)ˣ) := by
  have h1 (s : ℤ) : UqSl2.weightPair q ℓ (s + 1) =
      UqSl2.weightPair q ℓ s * (isUnit_cartanR (q := q) (ℓ := ℓ)).unit := by
    rw [IsUnit.unit_spec, cartanR_eq_weightPair hq hℓ, weightPair_mul_weightPair hq]
  induction s with
  | zero => rw [weightPair_zero hq, zpow_zero, Units.val_one]
  | succ n ih => rw [h1, ih, zpow_add_one, Units.val_mul]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ← ih, ← sub_add_cancel (-(n : ℤ)) 1, h1,
      Units.mul_inv_cancel_right, add_sub_cancel_right]

section Agreement

variable {k₀ : Type*} [Field k₀] {q₀ : k₀ˣ} (hq₀ : ∀ m : ℤ, m ≠ 0 → q₀ ^ m ≠ 1)

include hq₀

open StatementNotions.ClusterRealisation in
/-- **The Cartan factors agree.**  The official one for `sl₂`, at a parameter `q₀` that is no root
of unity, is `q₀ ^ (H H' / 2)`, and in the small quantum group at a root of unity `q` the only
element that is `q ^ (H H' / 2)` is the Cartan factor of the proofs. -/
theorem cartanR_agreement :
    IsCartanFactor q₀ (ofTensorSquare k₀ q₀ 1 (BorelDouble.K k₀ q₀ 1 0 ⊗ₜ 1))
        (ofTensorSquare k₀ q₀ 1 (1 ⊗ₜ BorelDouble.K' k₀ q₀ 1 0))
        (StatementNotions.ClusterRealisation.cartanR k₀ q₀ 1) ∧
      ∀ R : SmallU q ℓ ⊗[k] SmallU q ℓ,
        IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .K)) R ↔
          R = UqSl2.cartanR q ℓ :=
  ⟨isCartanFactor_cartanR q₀ hq₀, isCartanFactor_iff q ℓ⟩

open StatementNotions.ClusterRealisation in
/-- **The Cartan factors agree**, for the one in weight idempotents: with the exponent `1` it is the
only element of the small quantum group's tensor square that is `q ^ (H H' / 2)`, as the official
one is at `q₀`, and with the exponent `s` it is its `s`-th power. -/
theorem weightPair_agreement [NeZero ℓ] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) :
    IsCartanFactor q₀ (ofTensorSquare k₀ q₀ 1 (BorelDouble.K k₀ q₀ 1 0 ⊗ₜ 1))
        (ofTensorSquare k₀ q₀ 1 (1 ⊗ₜ BorelDouble.K' k₀ q₀ 1 0))
        (StatementNotions.ClusterRealisation.cartanR k₀ q₀ 1) ∧
      (∀ R : SmallU q ℓ ⊗[k] SmallU q ℓ,
        IsCartanFactor q (toSmall q ℓ (gen .K) ⊗ₜ[k] 1) (1 ⊗ₜ[k] toSmall q ℓ (gen .K)) R ↔
          R = UqSl2.weightPair q ℓ 1) ∧
      ∃ u : (SmallU q ℓ ⊗[k] SmallU q ℓ)ˣ, ∀ s : ℤ, UqSl2.weightPair q ℓ s = ((u ^ s : _ˣ) : _) :=
  ⟨isCartanFactor_cartanR q₀ hq₀,
    fun R => by rw [isCartanFactor_iff, cartanR_eq_weightPair hq hℓ],
    _, weightPair_eq_zpow q ℓ hq hℓ⟩

end Agreement

end Published3.Links
