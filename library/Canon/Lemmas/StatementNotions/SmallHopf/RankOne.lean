/-
The quantum sl₂-triples of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The quantum `sl₂`-triples of the small quantum group

The generators `E_i`, `F_i`, `K_i` of the finite-dimensional small quantum group act on every
representation as a quantum `sl₂`-triple.  So the weight decides which powers of `F_i` take a
highest weight vector to a highest weight vector.

## Main results

* `StatementNotions.SmallHopf.isQuantumSl2Triple`: the triple.
* `StatementNotions.SmallHopf.E_F_pow_apply_eq_zero`: a highest weight vector below another one.
* `StatementNotions.SmallHopf.eq_zero_of_F_pow_apply`: powers of `F_i` that do not vanish.
-/

open QuantumGroup ChainFactorization TensorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- `E_i` and `F_j` commute for different `i` and `j`. -/
theorem commute_E_F {i j : I} (h : i ≠ j) : Commute (E G q i) (F G q j) := by
  refine congrArg (Ideal.Quotient.mk (kernel G q)) (?_ :
    (⟨_, RestrictedUq.E_one_mem_firstPowers G.latticeDatum ℂ q i⟩ : G.smallSubalgebra q) *
      ⟨_, RestrictedUq.F_one_mem_firstPowers G.latticeDatum ℂ q j⟩ = ⟨_, _⟩ * ⟨_, _⟩)
  exact Subtype.ext (RestrictedUq.E_mul_F_comm _ _ _ h)

/-- The relation between `E_i` and `F_i`. -/
theorem smul_E_mul_F_sub (i : I) :
    (((q ^ G.cartan.d i : ℂˣ) : ℂ) - (((q ^ G.cartan.d i)⁻¹ : ℂˣ) : ℂ)) •
        (E G q i * F G q i - F G q i * E G q i) =
      K G q (G.latticeDatum.root i) - K G q (-G.latticeDatum.root i) := by
  let e : G.smallSubalgebra q := ⟨_, RestrictedUq.E_one_mem_firstPowers G.latticeDatum ℂ q i⟩
  let f : G.smallSubalgebra q := ⟨_, RestrictedUq.F_one_mem_firstPowers G.latticeDatum ℂ q i⟩
  let k (μ : Λ →+ ℤ) : G.smallSubalgebra q :=
    ⟨_, RestrictedUq.K_mem_firstPowers G.latticeDatum ℂ q μ⟩
  have h : (((q ^ G.cartan.d i : ℂˣ) : ℂ) - (((q ^ G.cartan.d i)⁻¹ : ℂˣ) : ℂ)) •
      (e * f - f * e) = k (G.latticeDatum.root i) - k (-G.latticeDatum.root i) := Subtype.ext <| by
    have h1 := RestrictedUq.sub_inv_smul_kBinomial_one G.latticeDatum ℂ q i 0
    rw [← RestrictedUq.E_mul_F_sub, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul] at h1
    exact h1
  exact congrArg (Ideal.Quotient.mk (kernel G q)) h

/-- A product of two vectors that `E_i` kills is killed by `E_i`. -/
theorem rep_E_tmul_eq_zero {V W : FreeLusztigRep G ℂ q} {i : I} {v : V.obj.V} {w : W.obj.V}
    (hv : rep V (E G q i) v = 0) (hw : rep W (E G q i) w = 0) :
    rep (ModuliGenerators.tensorObj V W) (E G q i) (v ⊗ₜ w) = 0 := by
  have hv : V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) v = 0 := hv
  have hw : W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) w = 0 := hw
  have h : RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ
      (RestrictedUq.E G.latticeDatum ℂ q i 1) (v ⊗ₜ[ℂ] w) = 0 := by
    rw [RestrictedUq.tensorRep_E_one, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, hv, hw, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  exact h

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A power of `q_i` is one for the multiples of the order of `q` only. -/
theorem pow_d_zpow_eq_one_iff {i : I} {n : ℤ} :
    (q ^ G.cartan.d i) ^ n = 1 ↔ (orderOf q : ℤ) ∣ n :=
  (hq.1.isPrimitiveRoot_pow_d i).zpow_eq_one_iff_dvd n

/-- The difference of two opposite powers of `q_i`. -/
theorem pow_d_sub_ne_zero {i : I} {n : ℤ} (hn : ¬(orderOf q : ℤ) ∣ n) :
    (((q ^ G.cartan.d i) ^ n : ℂˣ) : ℂ) - (((q ^ G.cartan.d i) ^ (-n) : ℂˣ) : ℂ) ≠ 0 := fun h => by
  have h1 : (q ^ G.cartan.d i) ^ (2 * n) = 1 := by
    rw [two_mul, zpow_add]
    nth_rw 1 [Units.ext (sub_eq_zero.1 h)]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  have h2 : IsCoprime (orderOf q : ℤ) 2 :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hq.1.odd)
  exact hn (h2.dvd_of_dvd_mul_left (pow_d_zpow_eq_one_iff.1 h1))

/-- **The quantum `sl₂`-triple** of a simple root in a representation of the small quantum group. -/
theorem isQuantumSl2Triple {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M) (i : I) :
    IsQuantumSl2Triple (q ^ G.cartan.d i) (ρ (E G q i)) (ρ (F G q i))
      (ρ (K G q (G.latticeDatum.root i))) (ρ (K G q (-G.latticeDatum.root i))) := by
  have h1 : G.latticeDatum.root i (G.root i) = G.cartan.d i * 2 := by
    simp [G.coroot_root, G.cartan.cartan_diag]
  have h2 : q ^ G.latticeDatum.root i (G.root i) = (q ^ G.cartan.d i) ^ 2 := by
    rw [h1, zpow_mul, zpow_natCast, zpow_ofNat]
  have h0 : ((q ^ G.cartan.d i : ℂˣ) : ℂ) - (((q ^ G.cartan.d i)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    simpa using pow_d_sub_ne_zero (G := G) (i := i) (n := 1) (q := q) fun h =>
      hq.1.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, K_mul_K_neg, map_one]
  · nth_rw 2 [← neg_neg (G.latticeDatum.root i)]
    rw [← map_mul, K_mul_K_neg, map_one]
  · rw [← map_mul, K_mul_E, map_smul, map_mul, h2]
  · rw [← map_mul, K_mul_F, map_smul, map_mul, zpow_neg, h2]
  · rw [eq_inv_smul_iff₀ h0, ← map_mul, ← map_mul, ← map_sub, ← map_smul, smul_E_mul_F_sub, map_sub]

omit hq in
/-- A power of `F_i` lowers the weight. -/
theorem K_F_pow_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M} {μ : Λ →+ ℤ} {m : M} {y : Λ}
    (hK : ρ (K G q μ) m = ((q ^ μ y : ℂˣ) : ℂ) • m) (i : I) (r : ℕ) :
    ρ (K G q μ) (ρ (F G q i ^ r) m) =
      ((q ^ μ (y - r • G.root i) : ℂˣ) : ℂ) • ρ (F G q i ^ r) m := by
  induction r with
  | zero => simpa using hK
  | succ r ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, K_mul_F,
      map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, ih, map_smul, smul_smul,
      ← Units.val_mul, ← zpow_add, succ_nsmul', ← sub_sub, sub_right_comm, map_sub μ (y - _)]
    ring_nf

section Highest

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M} {i : I}
  {m : M} (hE : ρ (E G q i) m = 0) {y : Λ}
  (hK : ∀ μ, ρ (K G q μ) m = ((q ^ μ y : ℂˣ) : ℂ) • m)

include hE hK

/-- `E_i` on a power of `F_i` at a highest weight vector. -/
theorem smul_E_F_pow_apply (r : ℕ) : ∃ c : ℂ, c ≠ 0 ∧
    c • ρ (E G q i) (ρ (F G q i ^ (r + 1)) m) =
      (((((q ^ G.cartan.d i) ^ (r + 1 : ℤ) : ℂˣ) : ℂ) -
        (((q ^ G.cartan.d i) ^ (-(r + 1 : ℤ)) : ℂˣ) : ℂ)) *
      ((((q ^ G.cartan.d i) ^ (G.coroot i y - r) : ℂˣ) : ℂ) -
        (((q ^ G.cartan.d i) ^ (-(G.coroot i y - r)) : ℂˣ) : ℂ))) • ρ (F G q i ^ r) m := by
  have h0 : ((q ^ G.cartan.d i : ℂˣ) : ℂ) - ((q ^ G.cartan.d i : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
    simpa using pow_d_sub_ne_zero (G := G) (i := i) (n := 1) (q := q) fun h =>
      hq.1.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h))
  have h1 := LinearMap.congr_fun ((isQuantumSl2Triple ρ i).E_mul_F_pow r) m
  have h2 : q ^ G.latticeDatum.root i y = (q ^ G.cartan.d i) ^ G.coroot i y := by
    rw [← zpow_natCast, ← zpow_mul]
    simp
  have hK1 := hK (G.latticeDatum.root i)
  have hK2 := hK (-G.latticeDatum.root i)
  rw [AddMonoidHom.neg_apply, zpow_neg] at hK2
  rw [h2] at hK1 hK2
  generalize q ^ G.cartan.d i = u at *
  refine ⟨_, pow_ne_zero 2 h0, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hE, map_zero,
    sub_zero, hK1, hK2, map_sub, map_smul] at h1
  rw [map_pow, map_pow, h1, ← smul_assoc, ← smul_assoc, ← sub_smul, ← smul_assoc]
  congr 1
  simp only [smul_eq_mul, zpow_sub, zpow_add, zpow_neg, neg_sub, Units.val_mul, zpow_natCast,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, zpow_one, mul_inv_rev, inv_pow, pow_succ]
  ring

/-- A power of `F_i` takes a highest weight vector to a highest weight vector if the weight allows
it. -/
theorem E_F_pow_apply_eq_zero {r : ℕ} (hr : (orderOf q : ℤ) ∣ G.coroot i y - r) :
    ρ (E G q i) (ρ (F G q i ^ (r + 1)) m) = 0 := by
  obtain ⟨c, hc, h⟩ := smul_E_F_pow_apply hE hK r
  rw [zpow_neg _ (G.coroot i y - r), pow_d_zpow_eq_one_iff.2 hr, inv_one, sub_self, mul_zero,
    zero_smul] at h
  exact (smul_eq_zero.1 h).resolve_left hc

/-- The first `ℓ - 1` powers of `F_i` do not kill a highest weight vector of weight `-1` modulo the
order `ℓ` of `q`. -/
theorem eq_zero_of_F_pow_apply (hy : (orderOf q : ℤ) ∣ G.coroot i y + 1) {r : ℕ}
    (hr : r < orderOf q) (h : ρ (F G q i ^ r) m = 0) : m = 0 := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    refine ih (by omega) ?_
    obtain ⟨c, hc, h1⟩ := smul_E_F_pow_apply hE hK r
    have h2 : ¬(orderOf q : ℤ) ∣ r + 1 := fun h2 => by
      have := Int.le_of_dvd (by omega) h2
      omega
    have h3 : ¬(orderOf q : ℤ) ∣ G.coroot i y - r := fun h3 => h2 (by
      have := Int.dvd_sub hy h3
      rwa [show G.coroot i y + 1 - (G.coroot i y - r) = r + 1 by ring] at this)
    rw [h, map_zero, smul_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left
      (mul_ne_zero (pow_d_sub_ne_zero h2) (pow_d_sub_ne_zero h3))

end Highest

end StatementNotions.SmallHopf

end
