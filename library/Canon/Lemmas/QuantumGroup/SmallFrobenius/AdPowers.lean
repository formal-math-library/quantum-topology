/-
The higher quantum Serre relations between arbitrary divided powers of two generators.
-/
import Canon.Lemmas.QuantumGroup.FrobeniusHigherSerre
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations

/-!
# Powers of the twisted adjoint map

For elements `X`, `K`, `K'` of an algebra with `K K' = 1 = K' K` and `K X = v ^ 2 X K` the map
`D y = X y - K y K' X` is a twisted derivation, `D (y z) = D y z + K y K' (D z)`, and commutes
with `y ↦ K y K'` up to a scalar.  Hence `D ^ (N + M - 1)` kills a product when `D ^ N` kills
the first factor and `D ^ M` the second.  On an eigenvector of `y ↦ K y K'` the powers of `D`
are multiples of the alternating sums of the higher quantum Serre relations.

* `QuantumGroup.twistedAd_pow_mul_eq_zero`, `QuantumGroup.twistedAd_pow_pow_eq_zero`: the
  vanishing on products and on powers.
* `QuantumGroup.exists_higherSerreSum_eq_smul`: the alternating sums.
* `QuantumGroup.RestrictedUq.sum_higherSerre_E_pow`,
  `QuantumGroup.RestrictedUq.sum_higherSerre_F_pow`: for `i ≠ j` and `m > -a_ij n`,
  `∑ r, (-1)^r ζ_i^(r (1 - a_ij n - m)) E_i^(r) E_j^(n) E_i^(m - r) = 0`, and the same for `F`.
-/

noncomputable section

namespace QuantumGroup

section Algebra

variable {k U : Type*} [Field k] [Ring U] [Algebra k U] {v : kˣ} {X K K' : U}

variable (k X K K') in
/-- The twisted adjoint map `y ↦ X y - K y K' X`. -/
def twistedAd : U →ₗ[k] U :=
  LinearMap.mulLeft k X -
    LinearMap.mulRight k X ∘ₗ LinearMap.mulRight k K' ∘ₗ LinearMap.mulLeft k K

/-- The value of the twisted adjoint map. -/
theorem twistedAd_apply (y : U) : twistedAd k X K K' y = X * y - K * y * K' * X := rfl

/-- The twisted adjoint map is a twisted derivation. -/
theorem twistedAd_mul (hK'K : K' * K = 1) (y z : U) :
    twistedAd k X K K' (y * z) =
      twistedAd k X K K' y * z + K * y * K' * twistedAd k X K K' z := by
  have h : K' * (K * (z * (K' * X))) = z * (K' * X) := by rw [← mul_assoc K' K, hK'K, one_mul]
  simp only [twistedAd_apply, mul_sub, sub_mul, mul_assoc, h]
  abel

/-- The twisted adjoint map commutes with conjugation by `K` up to the factor `v ^ 2`. -/
theorem conj_twistedAd (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) (y : U) :
    K * twistedAd k X K K' y * K' = (v : k) ^ (2 : ℤ) • twistedAd k X K K' (K * y * K') := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h2 : X * K' = (v : k) ^ (2 : ℤ) • (K' * X) := by
    rw [KBinomial.K'_mul_of_mul_eq hKK' hK'K hKX, smul_smul, ← zpow_add₀ hv0, add_neg_cancel,
      zpow_zero, one_smul]
  simp only [twistedAd_apply, mul_sub, sub_mul, smul_sub, mul_assoc]
  rw [← mul_assoc K X, hKX, h2]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- If `D ^ N` kills `y`, it kills `K y K'`. -/
theorem twistedAd_pow_conj_eq_zero (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) :
    ∀ (N : ℕ) (y : U), (twistedAd k X K K' ^ N) y = 0 →
      (twistedAd k X K K' ^ N) (K * y * K') = 0
  | 0, y, h => by rw [pow_zero, Module.End.one_apply] at h ⊢; rw [h, mul_zero, zero_mul]
  | N + 1, y, h => by
    have hv0 : (v : k) ^ (2 : ℤ) ≠ 0 := zpow_ne_zero _ v.ne_zero
    rw [pow_succ, Module.End.mul_apply] at h ⊢
    have h1 := twistedAd_pow_conj_eq_zero hKK' hK'K hKX N _ h
    rw [conj_twistedAd hKK' hK'K hKX, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hv0

/-- If `D ^ N` kills `y` and `D ^ M` kills `z`, then `D ^ n` kills `y z` for `N + M ≤ n + 1`. -/
theorem twistedAd_pow_mul_eq_zero (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) :
    ∀ (n N M : ℕ) (y z : U), (twistedAd k X K K' ^ N) y = 0 →
      (twistedAd k X K K' ^ M) z = 0 →
      N + M ≤ n + 1 → (twistedAd k X K K' ^ n) (y * z) = 0 := by
  intro n
  induction n with
  | zero =>
    intro N M y z hy hz hle
    rw [pow_zero, Module.End.one_apply]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, zero_mul]
    · obtain rfl : M = 0 := by omega
      rw [pow_zero, Module.End.one_apply] at hz
      rw [hz, mul_zero]
  | succ n ih =>
    intro N M y z hy hz hle
    rcases N with _ | N
    · rw [pow_zero, Module.End.one_apply] at hy
      rw [hy, zero_mul, map_zero]
    rcases M with _ | M
    · rw [pow_zero, Module.End.one_apply] at hz
      rw [hz, mul_zero, map_zero]
    rw [pow_succ, Module.End.mul_apply, twistedAd_mul hK'K, map_add,
      ih N (M + 1) _ z (by rwa [← Module.End.mul_apply, ← pow_succ]) hz (by omega),
      ih (N + 1) M _ _ (twistedAd_pow_conj_eq_zero hKK' hK'K hKX (N + 1) y hy)
        (by rwa [← Module.End.mul_apply, ← pow_succ]) (by omega), add_zero]

/-- If `D ^ (d + 1)` kills `y`, then `D ^ (d n + 1)` kills `y ^ n`. -/
theorem twistedAd_pow_pow_eq_zero (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) {d : ℕ} {y : U}
    (hy : (twistedAd k X K K' ^ (d + 1)) y = 0) :
    ∀ n : ℕ, (twistedAd k X K K' ^ (d * n + 1)) (y ^ n) = 0
  | 0 => by rw [pow_zero, mul_zero, zero_add, pow_one, twistedAd_apply, mul_one, mul_one, hKK',
      one_mul, sub_self]
  | n + 1 => by
    rw [pow_succ y n]
    exact twistedAd_pow_mul_eq_zero hKK' hK'K hKX (d * (n + 1) + 1) (d * n + 1) (d + 1) _ _
      (twistedAd_pow_pow_eq_zero hKK' hK'K hKX hy n) hy (by rw [Nat.mul_succ]; omega)

/-- On an eigenvector `y` of weight `c = 1 - N` the alternating sum of index `m` is a nonzero
multiple of `D ^ m y`. -/
theorem exists_higherSerreSum_eq_smul (hv : ∀ n : ℕ, qFactorial v n ≠ 0) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) {y : U} {N : ℕ}
    (hy : K * y * K' = (v : k) ^ (1 - (N : ℤ)) • y) (m : ℕ) :
    ∃ a : k, a ≠ 0 ∧ higherSerreSum v X y N m = a • (twistedAd k X K K' ^ m) y := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hwt : ∀ m : ℕ, K * (twistedAd k X K K' ^ m) y * K' =
      (v : k) ^ (1 - (N : ℤ) + 2 * m) • (twistedAd k X K K' ^ m) y := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, conj_twistedAd hKK' hK'K hKX, ih, map_smul, smul_smul,
        ← zpow_add₀ hv0]
      congr 2
      push_cast
      ring
  induction m with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    simp [higherSerreSum, dividedPower_zero]
  | succ m ih =>
    obtain ⟨a, ha, hm⟩ := ih
    have hq : qInt v ((m : ℤ) + 1) ≠ 0 := fun h0 =>
      hv (m + 1) (by rw [qFactorial_succ, h0, mul_zero])
    have h := qInt_smul_higherSerreSum_succ v hv X y N m
    rw [hm] at h
    have hD : (twistedAd k X K K' ^ (m + 1)) y = X * (twistedAd k X K K' ^ m) y -
        (v : k) ^ (1 - (N : ℤ) + 2 * m) • ((twistedAd k X K K' ^ m) y * X) := by
      rw [pow_succ', Module.End.mul_apply, twistedAd_apply, hwt, smul_mul_assoc]
    refine ⟨-((qInt v ((m : ℤ) + 1))⁻¹ * a * (v : k) ^ ((N : ℤ) - 2 * m - 1)),
      neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero hq) ha) (zpow_ne_zero _ hv0)), ?_⟩
    rw [← inv_smul_smul₀ hq (higherSerreSum v X y N (m + 1)), h, hD,
      Units.val_zpow_eq_zpow_val]
    simp only [neg_smul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    have e : (qInt v ((m : ℤ) + 1))⁻¹ * a * (v : k) ^ ((N : ℤ) - 2 * m - 1) *
        (v : k) ^ (1 - (N : ℤ) + 2 * m) = (qInt v ((m : ℤ) + 1))⁻¹ * a := by
      rw [mul_assoc _ _ ((v : k) ^ (1 - (N : ℤ) + 2 * (m : ℤ))), ← zpow_add₀ hv0]
      ring_nf
      simp
    rw [neg_mul, e, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
    congr 2
    ring

/-- The alternating sum vanishes where the power of the twisted adjoint map does. -/
theorem higherSerreSum_pow_eq_zero (hv : ∀ n : ℕ, qFactorial v n ≠ 0) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKX : K * X = (v : k) ^ (2 : ℤ) • (X * K)) {y : U} {d : ℕ}
    (hy : K * y * K' = (v : k) ^ (-(d : ℤ)) • y) (hS : higherSerreSum v X y (d + 1) (d + 1) = 0)
    (n : ℕ) {m : ℕ} (hm : d * n < m) : higherSerreSum v X (y ^ n) (d * n + 1) m = 0 := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  obtain ⟨a, ha, h1⟩ := exists_higherSerreSum_eq_smul (y := y) (N := d + 1) hv hKK' hK'K hKX
    (by rw [hy]; congr 2; push_cast; ring) (d + 1)
  rw [hS] at h1
  have hD := twistedAd_pow_pow_eq_zero hKK' hK'K hKX
    ((smul_eq_zero.1 h1.symm).resolve_left ha) n
  have hyn : ∀ n : ℕ, K * y ^ n * K' = (v : k) ^ (1 - ((d * n + 1 : ℕ) : ℤ)) • y ^ n := by
    intro n
    induction n with
    | zero => simp [hKK']
    | succ n ih =>
      rw [pow_succ, show K * (y ^ n * y) * K' = (K * y ^ n * K') * (K * y * K') by
          simp only [mul_assoc]; rw [← mul_assoc K' K, hK'K, one_mul],
        ih, hy, smul_mul_smul_comm, ← zpow_add₀ hv0]
      congr 2
      push_cast
      ring
  obtain ⟨b, -, h2⟩ := exists_higherSerreSum_eq_smul (N := d * n + 1) hv hKK' hK'K hKX (hyn n) m
  rw [h2, show m = (m - (d * n + 1)) + (d * n + 1) by omega, pow_add, Module.End.mul_apply, hD,
    map_zero, smul_zero]

end Algebra

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

open Finset

/-- The higher Serre relation against a divided power, with `X` either `E` or `F` and `μ` either
the coweight of `K_i` or its negative. -/
theorem sum_higherSerre_pow_aux {i j : I} (hij : i ≠ j) (μ : Λ)
    (X : I → Uq (RatFunc ℚ) (genericParameter ℚ) R)
    (hX : ∀ l n,
      dividedPowerB (genericParameter ℚ ^ C.d l) (X l) n ∈ Uq.lusztigForm ℤ ℚ R)
    (hμ : ∀ l, Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ * X l =
      ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ C.cartan i l •
        (X l * Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ))
    (hS : qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j) (X i) (X j) = 0)
    (n : ℕ) {m : ℕ} (hm : -C.cartan i j * n < m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * (1 - C.cartan i j * n - m)) : Bˣ) : B)) •
        (ofLusztigForm R B ζ ⟨_, hX i r⟩ * ofLusztigForm R B ζ ⟨_, hX j n⟩ *
          ofLusztigForm R B ζ ⟨_, hX i (m - r)⟩) = 0 := by
  have hgen : ∀ l n, qFactorial (genericParameter ℚ ^ C.d l) n ≠ 0 := fun l =>
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos l).ne')
  obtain ⟨d, hd⟩ : ∃ d : ℕ, C.cartan i j = -(d : ℤ) :=
    ⟨(-C.cartan i j).toNat, by have := C.cartan_nonpos i j hij; omega⟩
  have hexp : C.serreExp i j = d + 1 := by rw [CartanDatum.serreExp, hd]; omega
  rw [hd] at hm ⊢
  have hKX := hμ i
  rw [C.cartan_diag] at hKX
  have hKy : Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ * X j *
      Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-μ) =
      ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (-(d : ℤ)) • X j := by
    rw [hμ, hd, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one]
  have hbase := sum_higherSerre_eq_zero _ (hgen i) (X i) (X j) hS le_rfl
  rw [hexp] at hbase
  have hzero := higherSerreSum_pow_eq_zero (hgen i) (Uq.K_mul_K_neg μ) (Uq.K_neg_mul_K μ) hKX
    hKy hbase n (m := m) (by exact_mod_cast (by simpa using hm : (d : ℤ) * n < m))
  let a : ℕ → laurentSubalgebra ℤ ℚ := fun r =>
    (-1) ^ r * (((parameterUnit ^ C.d i) ^ ((r : ℤ) * (1 - -(d : ℤ) * n - m)) :
      (laurentSubalgebra ℤ ℚ)ˣ) : laurentSubalgebra ℤ ℚ)
  have ha : ∀ r, ((a r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = (-1) ^ r *
      (((genericParameter ℚ ^ C.d i) ^ ((r : ℤ) * (((d * n + 1 : ℕ) : ℤ) - m)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    intro r
    have h1 := map_val_zpow (parameterUnit ^ C.d i)
      (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) ((r : ℤ) * (1 - -(d : ℤ) * n - m))
    rw [map_pow, parameterUnit, map_unitOfMem] at h1
    change algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) (a r) = _
    rw [map_mul, map_pow, map_neg, map_one]
    refine (congrArg (fun x => (-1 : RatFunc ℚ) ^ r * x) h1).trans ?_
    push_cast
    ring_nf
  have key : ∑ r ∈ range (m + 1), a r •
      ((⟨_, hX i r⟩ : Uq.lusztigForm ℤ ℚ R) * ⟨_, hX j n⟩ * ⟨_, hX i (m - r)⟩) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have hz := congrArg ((qFactorial (genericParameter ℚ ^ C.d j) n)⁻¹ • ·) hzero
    simp only [smul_zero, higherSerreSum, smul_sum] at hz
    refine Eq.trans (sum_congr rfl fun r _ => ?_) hz
    change ((a r : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
      (dividedPowerB (genericParameter ℚ ^ C.d i) (X i) r *
        dividedPowerB (genericParameter ℚ ^ C.d j) (X j) n *
        dividedPowerB (genericParameter ℚ ^ C.d i) (X i) (m - r)) = _
    rw [ha r, dividedPower_eq_inv_smul (genericParameter ℚ ^ C.d j), mul_smul_comm,
      smul_mul_assoc, smul_comm]
  have h := congrArg (ofLusztigForm R B ζ) key
  rw [map_sum, map_zero] at h
  refine Eq.trans (sum_congr rfl fun r _ => ?_) h
  have h3 : specializationHom B ζ (a r) =
      (-1) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * (1 - -(d : ℤ) * n - m)) : Bˣ) : B) := by
    have h1 := map_val_zpow (parameterUnit ^ C.d i) (specializationHom B ζ)
      ((r : ℤ) * (1 - -(d : ℤ) * n - m))
    rw [map_pow, map_parameterUnit] at h1
    rw [map_mul, map_pow, map_neg, map_one]
    exact congrArg (fun x => (-1 : B) ^ r * x) h1
  rw [ofLusztigForm_smul, h3, map_mul, map_mul]

/-- For `i ≠ j` and `m > -a_ij n`:
`∑ r, (-1)^r ζ_i^(r (1 - a_ij n - m)) E_i^(r) E_j^(n) E_i^(m - r) = 0`. -/
theorem sum_higherSerre_E_pow {i j : I} (hij : i ≠ j) (n : ℕ) {m : ℕ}
    (hm : -C.cartan i j * n < m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * (1 - C.cartan i j * n - m)) : Bˣ) : B)) •
        (E R B ζ i r * E R B ζ j n * E R B ζ i (m - r)) = 0 :=
  sum_higherSerre_pow_aux R B ζ hij (R.root i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R)
    (fun l n => Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, n, rfl⟩)))
    (fun l => Uq.K_root_mul_E_of _ _ R i l) (Uq.qSerre_E hij) n hm

/-- For `i ≠ j` and `m > -a_ij n`:
`∑ r, (-1)^r ζ_i^(r (1 - a_ij n - m)) F_i^(r) F_j^(n) F_i^(m - r) = 0`. -/
theorem sum_higherSerre_F_pow {i j : I} (hij : i ≠ j) (n : ℕ) {m : ℕ}
    (hm : -C.cartan i j * n < m) :
    ∑ r ∈ range (m + 1),
      ((-1 : B) ^ r * (((ζ ^ C.d i) ^ ((r : ℤ) * (1 - C.cartan i j * n - m)) : Bˣ) : B)) •
        (F R B ζ i r * F R B ζ j n * F R B ζ i (m - r)) = 0 :=
  sum_higherSerre_pow_aux R B ζ hij (-R.root i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R)
    (fun l n => Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, n, rfl⟩)))
    (fun l => by
      rw [Uq.K_mul_F, map_neg, neg_neg, R.pairing_root, zpow_mul, zpow_natCast,
        Units.val_zpow_eq_zpow_val])
    (Uq.qSerre_F hij) n hm

end RestrictedUq

end QuantumGroup

end
