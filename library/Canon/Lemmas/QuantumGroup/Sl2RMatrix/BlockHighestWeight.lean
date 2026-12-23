import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Block
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPowerRel
import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir

/-!
# The last strand around a block, on highest weight vectors

Let `x` be a highest weight vector of the `(p + 1)`-st tensor power of the Weyl module of highest
weight `n` of quantum `sl₂`, on which the Casimir operator of the first `p` tensor factors has
the value of the weight `l`.  This file shows that the weight of `x` is `l + n - 2 c` for some
`c ≤ n`, and that the product `R₂₁ R₁₂` of the universal `R`-matrices of the block of the first
`p` sites and the last site multiplies `x` by `v ^ (p n² - n l + 2 c (n + l - c + 1))`.

The proofs cut a vector on `p + 1` sites into its slices, the vectors on the first `p` sites
obtained by fixing the label of the last site.  The slices of a highest weight vector are
determined by the first one, the last non-zero slice is a highest weight vector of the `p`-th
tensor power, and the label `c` at which it sits is read off from the weight.  The slice at `c`
of `R₂₁ R₁₂ x` is computed directly; the difference of `R₂₁ R₁₂ x` and the multiple of `x` is
then a highest weight vector without a slice at `c`, hence zero.

## Main definitions

* `QuantumGroup.Sl2RMatrix.slice n k`: the slice of a vector at the label `k` of the last site.

## Main results

* `QuantumGroup.Sl2RMatrix.exists_weight_eq_of_mulVec_extend_casimir`: the weight of `x`.
* `QuantumGroup.Sl2RMatrix.mulVec_thetaLastOp_mul_thetaLast`: the value of `R₂₁ R₁₂` on `x`.
-/

namespace QuantumGroup.Sl2RMatrix

open SiteMatrix QuantumGroup.Sl2Weight

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) {p : ℕ}

/-! ### Slices -/

/-- The slice of a vector on `p + 1` sites at the label `k` of the last site, as a vector on
the first `p` sites; zero when `k` is not a label. -/
def slice (k : ℕ) :
    ((Fin (p + 1) → Fin (n + 1)) → 𝕜) →ₗ[𝕜] ((Fin p → Fin (n + 1)) → 𝕜) :=
  if h : k < n + 1 then
    LinearMap.funLeft 𝕜 𝕜 fun a : Fin p → Fin (n + 1) =>
      (Fin.snoc a ⟨k, h⟩ : Fin (p + 1) → Fin (n + 1))
  else 0

variable {n}

/-- The entries of a slice. -/
theorem slice_apply {k : ℕ} (h : k < n + 1) (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜)
    (a : Fin p → Fin (n + 1)) : slice n k x a = x (Fin.snoc a ⟨k, h⟩) := by
  unfold slice
  rw [dif_pos h]
  rfl

/-- The slices beyond the last label vanish. -/
theorem slice_of_lt {k : ℕ} (h : n < k) (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) :
    slice n k x = 0 := by
  unfold slice
  rw [dif_neg (by omega)]
  rfl

/-- A vector all of whose slices vanish is zero. -/
theorem eq_zero_of_slice_eq_zero {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜}
    (h : ∀ k, k ≤ n → slice n k x = 0) : x = 0 := by
  funext a
  have h1 := congrFun (h (a (Fin.last p)) (by have := (a (Fin.last p)).isLt; omega)) (Fin.init a)
  rw [slice_apply (a (Fin.last p)).isLt] at h1
  simpa [Fin.snoc_init_self] using h1

/-- An operator on the first `p` sites acts slice by slice. -/
theorem slice_extend_mulVec (Y : Matrix (Fin p → Fin (n + 1)) (Fin p → Fin (n + 1)) 𝕜)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((extend Y).mulVec x) = Y.mulVec (slice n k x) := by
  by_cases h : k < n + 1
  · funext a
    rw [slice_apply h, extend_mulVec]
    congr 1
    funext a'
    rw [slice_apply h]
  · rw [slice_of_lt (by omega), slice_of_lt (by omega), Matrix.mulVec_zero]

/-- An operator at the last site acts on the slices through its matrix. -/
theorem slice_single_last_mulVec (G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) {k : ℕ} (h : k < n + 1) :
    slice n k ((single (Fin.last p) G).mulVec x) =
      ∑ c' : Fin (n + 1), G ⟨k, h⟩ c' • slice n (c' : ℕ) x := by
  funext a
  rw [slice_apply h, single_last_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Pi.smul_apply, slice_apply c'.isLt, smul_eq_mul]

/-- A raising operator at the last site moves the slices down. -/
theorem slice_single_last_up_mulVec (r : ℕ) (c : ℕ → 𝕜)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((single (Fin.last p) (Sl2Weyl.up n r c)).mulVec x) = c k • slice n (k + r) x := by
  by_cases h : k < n + 1
  · rw [slice_single_last_mulVec _ _ h]
    by_cases h2 : k + r < n + 1
    · rw [Finset.sum_eq_single (⟨k + r, h2⟩ : Fin (n + 1))]
      · rw [Sl2Weyl.up_apply, if_pos rfl]
      · intro b _ hb
        rw [Sl2Weyl.up_apply, if_neg, zero_smul]
        exact fun e => hb (Fin.ext e.symm)
      · intro hb
        exact absurd (Finset.mem_univ _) hb
    · rw [slice_of_lt (by omega) x, smul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Sl2Weyl.up_apply, if_neg, zero_smul]
      have := b.isLt
      intro e
      simp only at e
      omega
  · rw [slice_of_lt (by omega), slice_of_lt (by omega), smul_zero]

/-- A lowering operator at the last site: the slice at the label `0`. -/
theorem slice_zero_single_last_down_mulVec (r : ℕ) (c : ℕ → 𝕜)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) :
    slice n 0 ((single (Fin.last p) (Sl2Weyl.down n r c)).mulVec x) =
      if r = 0 then c 0 • slice n 0 x else 0 := by
  rw [slice_single_last_mulVec _ _ (Nat.succ_pos n)]
  split_ifs with hr
  · subst hr
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Sl2Weyl.down_apply, if_pos (by simp)]
      rfl
    · intro b _ hb
      rw [Sl2Weyl.down_apply, if_neg, zero_smul]
      intro e
      exact hb (Fin.ext (by simpa using e.symm))
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [Sl2Weyl.down_apply, if_neg, zero_smul]
    intro e
    simp only at e
    omega

/-- A diagonal operator at the last site multiplies the slices by its entries. -/
theorem slice_single_last_diagonal_mulVec (f : Fin (n + 1) → 𝕜)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) {k : ℕ} (h : k < n + 1) :
    slice n k ((single (Fin.last p) (Matrix.diagonal f)).mulVec x) = f ⟨k, h⟩ • slice n k x := by
  rw [slice_single_last_mulVec _ _ h, Finset.sum_eq_single (⟨k, h⟩ : Fin (n + 1))]
  · rw [Matrix.diagonal_apply_eq]
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_smul]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

/-- Powers of an operator at the last site. -/
theorem single_last_pow (G : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (r : ℕ) :
    single (Fin.last p) G ^ r = single (Fin.last p) (G ^ r) :=
  (map_pow (singleHom (Fin.last p)) G r).symm

/-- Powers of an operator on the first `p` sites. -/
theorem extend_pow (Y : Matrix (Fin p → Fin (n + 1)) (Fin p → Fin (n + 1)) 𝕜) (r : ℕ) :
    extend Y ^ r = extend (Y ^ r) :=
  (map_pow extendHom Y r).symm

/-- The slices of `E ^ r` at the last site. -/
theorem slice_single_last_E_pow_mulVec (r : ℕ) (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((single (Fin.last p) (Sl2Weyl.E v n) ^ r).mulVec x) =
      (qFactorial v r * qBinomial v (n - k) r) • slice n (k + r) x := by
  rw [single_last_pow, Sl2Weyl.E_pow, Sl2Weyl.EDiv, Sl2Weyl.smul_up, slice_single_last_up_mulVec]

/-- The slices of `E` at the last site. -/
theorem slice_single_last_E_mulVec (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((single (Fin.last p) (Sl2Weyl.E v n)).mulVec x) =
      qInt v ((n - k : ℕ) : ℤ) • slice n (k + 1) x := by
  rw [Sl2Weyl.E, slice_single_last_up_mulVec]

/-- The slice at the label `0` of `F ^ r` at the last site. -/
theorem slice_zero_single_last_F_pow_mulVec (r : ℕ) (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) :
    slice n 0 ((single (Fin.last p) (Sl2Weyl.F v n) ^ r).mulVec x) =
      if r = 0 then slice n 0 x else 0 := by
  rw [single_last_pow, Sl2Weyl.F_pow, Sl2Weyl.FDiv, Sl2Weyl.smul_down,
    slice_zero_single_last_down_mulVec]
  split_ifs with h
  · subst h
    rw [qFactorial_zero, qBinomial_zero_right, one_mul, one_smul]
  · rfl

/-- The slices of `K` at the last site. -/
theorem slice_single_last_K_mulVec (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) {k : ℕ} (h : k ≤ n) :
    slice n k ((single (Fin.last p) (Sl2Weyl.K v n)).mulVec x) =
      ((v ^ ((n : ℤ) - 2 * (k : ℤ)) : 𝕜ˣ) : 𝕜) • slice n k x := by
  rw [Sl2Weyl.K, slice_single_last_diagonal_mulVec _ _ (Nat.lt_succ_of_le h)]

/-! ### Weights -/

omit [Field 𝕜] in
/-- The weight of a labelling of `p + 1` sites. -/
theorem weight_snoc (a : Fin p → Fin (n + 1)) (c : Fin (n + 1)) :
    weight n (p + 1) (Fin.snoc a c) = weight n p a + ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) := by
  unfold weight
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The slices of a weight vector are weight vectors. -/
theorem slice_mem_weightSpace {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜} {μ : ℤ}
    (hx : x ∈ weightSpace 𝕜 (weight n (p + 1)) μ) (k : ℕ) :
    slice n k x ∈ weightSpace 𝕜 (weight n p) (μ - n + 2 * k) := by
  by_cases h : k < n + 1
  · intro a ha
    rw [slice_apply h]
    refine hx _ fun e => ha ?_
    rw [weight_snoc] at e
    simp only at e
    linarith
  · rw [slice_of_lt (by omega)]
    exact Submodule.zero_mem _

/-- The slices of the image of a vector under `E` on `p + 1` sites. -/
theorem slice_eAll_succ_mulVec (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((eAll v n (p + 1)).mulVec x) =
      (eAll v n p).mulVec (slice n k x) +
        qInt v ((n - k : ℕ) : ℤ) • (kSet v n Finset.univ).mulVec (slice n (k + 1) x) := by
  rw [eAll_succ_last, Matrix.add_mulVec, map_add, slice_extend_mulVec, ← Matrix.mulVec_mulVec,
    slice_extend_mulVec, slice_single_last_E_mulVec, Matrix.mulVec_smul]

/-! ### The top slice of a highest weight vector -/

/-- A non-zero vector has a last non-zero slice. -/
theorem exists_slice_top {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜} (hx : x ≠ 0) :
    ∃ t, slice n t x ≠ 0 ∧ ∀ k, t < k → slice n k x = 0 := by
  classical
  obtain ⟨k, hk, hk0⟩ : ∃ k, k ≤ n ∧ slice n k x ≠ 0 := by
    by_contra h
    exact hx (eq_zero_of_slice_eq_zero fun k hk => by_contra fun h0 => h ⟨k, hk, h0⟩)
  refine ⟨Nat.findGreatest (fun k => slice n k x ≠ 0) n,
    Nat.findGreatest_spec (P := fun k => slice n k x ≠ 0) hk hk0, fun j hj => ?_⟩
  by_cases hjn : j ≤ n
  · exact not_not.mp (Nat.findGreatest_is_greatest (P := fun k => slice n k x ≠ 0) hj hjn)
  · exact slice_of_lt (by omega) x

/-- The last non-zero slice of a highest weight vector of weight `μ` of the `(p + 1)`-st tensor
power is a highest weight vector of the `p`-th tensor power; when the Casimir operator of the
first `p` factors has the value of the weight `l` and the slice sits at the label `t`, this
gives `μ = l + n - 2 t`. -/
theorem weight_eq_of_slice_top {d : 𝕜} (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1)
    (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) {l : ℕ} {μ : ℤ} {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜}
    (hx : x ∈ hwSpace (weight n (p + 1)) (eAll v n (p + 1)) μ)
    (hC : (extend (casimir v d (weight n p) (eAll v n p) (fAll v n p))).mulVec x =
      casimirValue v d l • x)
    {t : ℕ} (ht : slice n t x ≠ 0) (htop : ∀ k, t < k → slice n k x = 0) :
    μ = (l : ℤ) + n - 2 * t := by
  have hE : (eAll v n (p + 1)).mulVec x = 0 := LinearMap.mem_ker.mp hx.2
  have h1 := slice_eAll_succ_mulVec v x t
  rw [hE, map_zero, htop (t + 1) (Nat.lt_succ_self t), Matrix.mulVec_zero, smul_zero,
    add_zero] at h1
  have h2 : slice n t x ∈ hwSpace (weight n p) (eAll v n p) (μ - n + 2 * t) :=
    ⟨slice_mem_weightSpace hx.1 t, LinearMap.mem_ker.mpr h1.symm⟩
  have h3 : (casimir v d (weight n p) (eAll v n p) (fAll v n p)).mulVec (slice n t x) =
      casimirValue v d l • slice n t x := by
    rw [← slice_extend_mulVec, hC, map_smul]
  have h4 := eq_of_mem_hwSpace_of_mulVec_casimir
    (isRep_eAll_fAll (v := v) (n := n) (m := p) hd hv) h2 ht h3
  linarith

/-! ### The quasi-`R`-matrices and the Cartan twist on slices -/

/-- Two vectors with the same slices are equal. -/
theorem eq_of_slice_eq {x y : (Fin (p + 1) → Fin (n + 1)) → 𝕜}
    (h : ∀ k, k ≤ n → slice n k x = slice n k y) : x = y :=
  sub_eq_zero.mp (eq_zero_of_slice_eq_zero fun k hk => by rw [map_sub, h k hk, sub_self])

/-- The slice at the label `0` of the image under the quasi-`R`-matrix `thetaLast`: only the
term without `F` contributes. -/
theorem slice_zero_thetaLast_mulVec (w : (Fin (p + 1) → Fin (n + 1)) → 𝕜) :
    slice n 0 ((thetaLast v n p).mulVec w) = slice n 0 w := by
  unfold thetaLast
  rw [Matrix.sum_mulVec, map_sum, Finset.sum_eq_single 0]
  · rw [Matrix.smul_mulVec, map_smul, coeff_zero, one_smul, pow_zero, pow_zero, one_mul,
      Matrix.one_mulVec]
  · intro r _ hr
    rw [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, extend_pow, slice_extend_mulVec,
      slice_zero_single_last_F_pow_mulVec, if_neg hr, Matrix.mulVec_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- The slices of the image under the quasi-`R`-matrix `thetaLastOp`. -/
theorem slice_thetaLastOp_mulVec (w : (Fin (p + 1) → Fin (n + 1)) → 𝕜) (k : ℕ) :
    slice n k ((thetaLastOp v n p).mulVec w) =
      ∑ r ∈ Finset.range (n + 1), (coeff v r * (qFactorial v r * qBinomial v (n - k) r)) •
        (fAll v n p ^ r).mulVec (slice n (k + r) w) := by
  unfold thetaLastOp
  rw [Matrix.sum_mulVec, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, slice_single_last_E_pow_mulVec,
    extend_pow, slice_extend_mulVec, smul_smul]

/-- A product of powers of a unit is the power with the sum of the exponents. -/
theorem prod_val_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, ((v ^ f i : 𝕜ˣ) : 𝕜) = ((v ^ ∑ i ∈ s, f i : 𝕜ˣ) : 𝕜) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← val_zpow_add]

omit [Field 𝕜] in
/-- The weight of a labelling in terms of the sum of its labels. -/
theorem weight_eq (m : ℕ) (a : Fin m → Fin (n + 1)) :
    weight n m a = m * n - 2 * ∑ i, ((a i : ℕ) : ℤ) := by
  unfold weight
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  simp

/-- The entry of the Cartan twist between the first `p` sites and the last site, at a
labelling of the first `p` sites of weight `p n - 2 s` and the label `c` of the last site. -/
theorem prod_cartanFun (a : Fin p → Fin (n + 1)) (c : Fin (n + 1)) {s : ℤ}
    (hs : weight n p a = p * n - 2 * s) :
    ∏ i : Fin p, cartanFun v n (a i) c =
      ((v ^ (((n : ℤ) - 2 * ((c : ℕ) : ℤ)) * s + p * n * ((c : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜) := by
  have hs' : ∑ i, ((a i : ℕ) : ℤ) = s := by
    have := weight_eq p a
    linarith
  unfold cartanFun
  rw [prod_val_zpow]
  refine val_zpow_congr v ?_
  have h1 : ∀ i : Fin p, (n : ℤ) * (((a i : ℕ) : ℤ) + ((c : ℕ) : ℤ)) -
      2 * ((a i : ℕ) : ℤ) * ((c : ℕ) : ℤ) =
      ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) * ((a i : ℕ) : ℤ) + n * ((c : ℕ) : ℤ) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.mul_sum, hs']
  simp
  ring

/-- The Cartan twist multiplies a slice of weight `p n - 2 s` at the label `k` by
`v ^ ((n - 2 k) s + p n k)`. -/
theorem slice_cartanLast_mulVec {w : (Fin (p + 1) → Fin (n + 1)) → 𝕜} {k : ℕ} (hk : k ≤ n)
    {s : ℤ} (hw : slice n k w ∈ weightSpace 𝕜 (weight n p) (p * n - 2 * s)) :
    slice n k ((cartanLast v n p).mulVec w) =
      ((v ^ (((n : ℤ) - 2 * k) * s + p * n * k) : 𝕜ˣ) : 𝕜) • slice n k w := by
  funext a
  rw [slice_apply (Nat.lt_succ_of_le hk), cartanLast, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul, slice_apply (Nat.lt_succ_of_le hk)]
  by_cases ha : weight n p a = p * n - 2 * s
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [prod_cartanFun v a _ ha]
  · have h0 := hw a ha
    rw [slice_apply (Nat.lt_succ_of_le hk)] at h0
    rw [h0, mul_zero, mul_zero]

/-! ### The image of a highest weight vector under `R₁₂` -/

/-- The quantum integers `[m + 1]` do not vanish when the quantum factorials do not. -/
theorem qInt_ne_zero_of_qFactorial (hfac : ∀ r, qFactorial v r ≠ 0) {m : ℕ} (hm : 0 < m) :
    qInt v (m : ℤ) ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := hfac (j + 1)
  rw [qFactorial_succ] at h
  exact_mod_cast right_ne_zero_of_mul h

/-- The slices of the image `y` of a vector killed by `E` under `R₁₂ = thetaLast * cartanLast`
satisfy `[n - k] y_(k+1) + v ^ (n - 2 k) E y_k = 0`. -/
theorem slice_thetaLast_mul_cartanLast_succ (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜}
    (hE : (eAll v n (p + 1)).mulVec x = 0) {k : ℕ} (hk : k ≤ n) :
    qInt v ((n - k : ℕ) : ℤ) •
          slice n (k + 1) ((thetaLast v n p * cartanLast v n p).mulVec x) +
        ((v ^ ((n : ℤ) - 2 * (k : ℤ)) : 𝕜ˣ) : 𝕜) •
          (eAll v n p).mulVec (slice n k ((thetaLast v n p * cartanLast v n p).mulVec x)) =
      0 := by
  have h1 : (thetaLast v n p * cartanLast v n p * eAll v n (p + 1)).mulVec x = 0 := by
    rw [← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero]
  rw [thetaLast_mul_cartanLast_mul_eAll (v := v) (n := n) hfac hd p,
    ← Matrix.mulVec_mulVec x _ (thetaLast v n p * cartanLast v n p)] at h1
  have h2 := congrArg (slice n k) h1
  rw [Matrix.add_mulVec, map_add, slice_single_last_E_mulVec,
    ← Matrix.mulVec_mulVec _ (single (Fin.last p) (Sl2Weyl.K v n)),
    slice_single_last_K_mulVec v _ hk, slice_extend_mulVec, map_zero] at h2
  exact h2

/-- The slices of the image of a highest weight vector `x` of weight `μ` under
`R₁₂ = thetaLast * cartanLast`: the slice at the label `k` is `v ^ (n s + k (μ + 2))` times
the slice of `x`, where `p n - 2 s = μ - n` is the weight of the slice of `x` at `0`. -/
theorem slice_thetaLast_mul_cartanLast_mulVec (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) {μ : ℤ} {x : (Fin (p + 1) → Fin (n + 1)) → 𝕜}
    (hx : x ∈ hwSpace (weight n (p + 1)) (eAll v n (p + 1)) μ) {s : ℤ}
    (hs : μ - n = p * n - 2 * s) {k : ℕ} (hk : k ≤ n) :
    slice n k ((thetaLast v n p * cartanLast v n p).mulVec x) =
      ((v ^ ((n : ℤ) * s + k * (μ + 2)) : 𝕜ˣ) : 𝕜) • slice n k x := by
  have hE : (eAll v n (p + 1)).mulVec x = 0 := LinearMap.mem_ker.mp hx.2
  induction k with
  | zero =>
    have hw : slice n 0 x ∈ weightSpace 𝕜 (weight n p) (p * n - 2 * s) := by
      have := slice_mem_weightSpace hx.1 0
      rwa [show μ - n + 2 * ((0 : ℕ) : ℤ) = p * n - 2 * s by push_cast; linarith] at this
    rw [← Matrix.mulVec_mulVec, slice_zero_thetaLast_mulVec, slice_cartanLast_mulVec v hk hw]
    congr 1
    exact val_zpow_congr v (by push_cast; ring)
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hq : qInt v ((n - k : ℕ) : ℤ) ≠ 0 := qInt_ne_zero_of_qFactorial v hfac (by omega)
    have hy := slice_thetaLast_mul_cartanLast_succ v hfac hd hE hkn
    rw [ih hkn, Matrix.mulVec_smul] at hy
    have hxk := slice_eAll_succ_mulVec v x k
    rw [hE, map_zero, kSet_univ_eq_kMat, mulVec_kMat_of_mem v (slice_mem_weightSpace hx.1 (k + 1))]
      at hxk
    have e1 : (eAll v n p).mulVec (slice n k x) =
        -(qInt v ((n - k : ℕ) : ℤ) •
          ((v ^ (μ - n + 2 * ((k + 1 : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜) • slice n (k + 1) x) :=
      eq_neg_of_add_eq_zero_left hxk.symm
    have e2 := eq_neg_of_add_eq_zero_left hy
    rw [e1] at e2
    refine smul_right_injective _ hq ?_
    simp only
    rw [e2]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1
    have key : ((v ^ ((n : ℤ) * s + ((k + 1 : ℕ) : ℤ) * (μ + 2)) : 𝕜ˣ) : 𝕜) =
        ((v ^ ((n : ℤ) - 2 * (k : ℤ)) : 𝕜ˣ) : 𝕜) * (((v ^ ((n : ℤ) * s + k * (μ + 2)) : 𝕜ˣ) : 𝕜) *
          ((v ^ (μ - n + 2 * ((k + 1 : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜)) := by
      rw [← val_zpow_add, ← val_zpow_add]
      exact val_zpow_congr v (by push_cast; ring)
    rw [key]
    ring

/-! ### `R₂₁ R₁₂` preserves the highest weight vectors -/

/-- A product `s (k - 1) ⋯ s 0 s 0 ⋯ s (k - 1)` commutes with everything that commutes with
the factors. -/
theorem commute_descProd_mul_ascProd {G : Type*} [Monoid G] {s : ℕ → G} {X : G}
    (h : ∀ i, Commute (s i) X) (k : ℕ) :
    Commute (Garside.descProd s k * Garside.ascProd s k) X := by
  have h1 : ∀ j, Commute (Garside.descProd s j) X := fun j => by
    induction j with
    | zero => exact Commute.one_left X
    | succ j ih => exact (h j).mul_left ih
  have h2 : ∀ j, Commute (Garside.ascProd s j) X := fun j => by
    induction j with
    | zero => exact Commute.one_left X
    | succ j ih => exact ih.mul_left (h j)
  exact (h1 k).mul_left (h2 k)

/-- `R₂₁ R₁₂` of the block of the first `p` sites and the last site commutes with `E` on all
the sites. -/
theorem thetaLastOp_mul_thetaLast_commute_eAll (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) (p : ℕ) :
    Commute (thetaLastOp v n p * cartanLast v n p * (thetaLast v n p * cartanLast v n p))
      (eAll v n (p + 1)) := by
  rw [← descProd_braidingNat_mul_ascProd (v := v) (n := n) hfac hd p]
  refine commute_descProd_mul_ascProd (fun i => ?_) p
  unfold braidingNat
  split_ifs with h
  · exact braiding_commute_eAll (v := v) (n := n) (m := p + 1) rfl
  · exact Commute.one_left _

/-- `R₂₁ R₁₂` of the block of the first `p` sites and the last site commutes with `K` on all
the sites. -/
theorem thetaLastOp_mul_thetaLast_commute_kMat (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) (p : ℕ) :
    Commute (thetaLastOp v n p * cartanLast v n p * (thetaLast v n p * cartanLast v n p))
      (kMat v (weight n (p + 1))) := by
  rw [← descProd_braidingNat_mul_ascProd (v := v) (n := n) hfac hd p]
  refine commute_descProd_mul_ascProd (fun i => ?_) p
  unfold braidingNat
  split_ifs with h
  · exact braiding_commute_kSet_univ v n (p + 1) v (by simp [Fin.ext_iff])
  · exact Commute.one_left _

/-! ### The two theorems -/

variable (n)

/-- A non-zero highest weight vector of weight `μ` of the `(p + 1)`-st tensor power on which
the Casimir operator of the first `p` factors has the value of the weight `l` has
`μ = l + n - 2 c` for some `c ≤ n`: the label of its last non-zero slice. -/
theorem exists_weight_eq_of_mulVec_extend_casimir {d : 𝕜}
    (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) (p l : ℕ)
    (μ : ℤ) (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜)
    (hx : x ∈ hwSpace (weight n (p + 1)) (eAll v n (p + 1)) μ) (hx0 : x ≠ 0)
    (hC : (extend (casimir v d (weight n p) (eAll v n p) (fAll v n p))).mulVec x =
      casimirValue v d l • x) :
    ∃ c : ℕ, c ≤ n ∧ μ = (l : ℤ) + n - 2 * c := by
  obtain ⟨t, ht, htop⟩ := exists_slice_top hx0
  refine ⟨t, ?_, weight_eq_of_slice_top v hd hv hx hC ht htop⟩
  by_contra h
  exact ht (slice_of_lt (by omega) x)

/-- Let `x` be a highest weight vector of weight `l + n - 2 c` of the `(p + 1)`-st tensor
power on which the Casimir operator of the first `p` factors has the value of the weight `l`.
Then `R₂₁ R₁₂`, for the block of the first `p` sites and the last site, multiplies `x` by
`v ^ (p n² - n l + 2 c (n + l - c + 1))`. -/
theorem mulVec_thetaLastOp_mul_thetaLast (hfac : ∀ r, qFactorial v r ≠ 0) {d : 𝕜}
    (hd : d * ((v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜)) = 1) (hv : ∀ a : ℤ, v ^ a = 1 → a = 0) (p l c : ℕ)
    (x : (Fin (p + 1) → Fin (n + 1)) → 𝕜)
    (hx : x ∈ hwSpace (weight n (p + 1)) (eAll v n (p + 1)) ((l : ℤ) + n - 2 * c))
    (hC : (extend (casimir v d (weight n p) (eAll v n p) (fAll v n p))).mulVec x =
      casimirValue v d l • x) :
    (thetaLastOp v n p * cartanLast v n p * (thetaLast v n p * cartanLast v n p)).mulVec x =
      ((v ^ ((p : ℤ) * n ^ 2 - n * l + 2 * c * ((n : ℤ) + l - c + 1)) : 𝕜ˣ) : 𝕜) • x := by
  by_cases hx0 : x = 0
  · rw [hx0, Matrix.mulVec_zero, smul_zero]
  have hd' : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0 := fun h => by
    rw [h, mul_zero] at hd
    exact zero_ne_one hd
  -- the last non-zero slice of `x` sits at the label `c`
  obtain ⟨t, ht, htop⟩ := exists_slice_top hx0
  obtain rfl : t = c := by
    have := weight_eq_of_slice_top v hd hv hx hC ht htop
    omega
  have htn : t ≤ n := by
    by_contra h
    exact ht (slice_of_lt (by omega) x)
  -- the weights of the slices
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (p : ℤ) * n - l = 2 * A := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx0
    have hw : weight n (p + 1) a = (l : ℤ) + n - 2 * t := by
      by_contra h
      exact ha (hx.1 a h)
    rw [weight_eq] at hw
    exact ⟨∑ i, ((a i : ℕ) : ℤ) - t, by push_cast at hw ⊢; linarith⟩
  have hxw : ∀ k : ℕ, slice n k x ∈ weightSpace 𝕜 (weight n p) (p * n - 2 * (A + t - k)) := by
    intro k
    have := slice_mem_weightSpace hx.1 k
    rwa [show (l : ℤ) + n - 2 * t - n + 2 * k = p * n - 2 * (A + t - k) by linarith] at this
  have hCx : ∀ k, (casimir v d (weight n p) (eAll v n p) (fAll v n p)).mulVec (slice n k x) =
      casimirValue v d l • slice n k x := by
    intro k
    rw [← slice_extend_mulVec, hC, map_smul]
  -- the slices of `y' = cartanLast * thetaLast * cartanLast * x`
  have hy : ∀ k, k ≤ n →
      slice n k ((cartanLast v n p).mulVec ((thetaLast v n p * cartanLast v n p).mulVec x)) =
        ((v ^ (((n : ℤ) - 2 * k) * (A + t - k) + p * n * k +
          ((n : ℤ) * (A + t) + k * ((l : ℤ) + n - 2 * t + 2))) : 𝕜ˣ) : 𝕜) • slice n k x := by
    intro k hk
    have h1 := slice_thetaLast_mul_cartanLast_mulVec v hfac hd' hx
      (show (l : ℤ) + n - 2 * t - n = p * n - 2 * (A + t) by linarith) hk
    rw [slice_cartanLast_mulVec v hk (s := A + t - k) (by
      rw [h1]
      exact Submodule.smul_mem _ _ (hxw k)), h1, smul_smul, ← val_zpow_add]
  -- `R₂₁ R₁₂ x` is a highest weight vector
  have hmem := mulVec_mem_hwSpace (isRep_eAll_fAll (v := v) (n := n) (m := p + 1) hd hv)
    (thetaLastOp_mul_thetaLast_commute_eAll v hfac hd' p)
    (thetaLastOp_mul_thetaLast_commute_kMat v hfac hd' p) _ x hx
  rw [Matrix.mulVecLin_apply] at hmem
  have hM : (thetaLastOp v n p * cartanLast v n p *
        (thetaLast v n p * cartanLast v n p)).mulVec x =
      (thetaLastOp v n p).mulVec
        ((cartanLast v n p).mulVec ((thetaLast v n p * cartanLast v n p).mulVec x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hM] at hmem ⊢
  generalize (cartanLast v n p).mulVec ((thetaLast v n p * cartanLast v n p).mulVec x) = y'
    at hy hmem ⊢
  have hy0 : ∀ k, t < k → slice n k y' = 0 := by
    intro k hk
    by_cases hkn : k ≤ n
    · rw [hy k hkn, htop k hk, smul_zero]
    · exact slice_of_lt (by omega) _
  have hCy : ∀ k, (casimir v d (weight n p) (eAll v n p) (fAll v n p)).mulVec (slice n k y') =
      casimirValue v d l • slice n k y' := by
    intro k
    by_cases hkn : k ≤ n
    · rw [hy k hkn, Matrix.mulVec_smul, hCx, smul_comm]
    · rw [slice_of_lt (by omega), Matrix.mulVec_zero, smul_zero]
  -- the slices of `z = thetaLastOp * y'` from the label `c` on
  have hz : ∀ k, t ≤ k → slice n k ((thetaLastOp v n p).mulVec y') = slice n k y' := by
    intro k hk
    rw [slice_thetaLastOp_mulVec, Finset.sum_eq_single 0]
    · rw [coeff_zero, qFactorial_zero, qBinomial_zero_right, one_mul, one_mul, one_smul,
        pow_zero, Matrix.one_mulVec, add_zero]
    · intro r _ hr
      rw [hy0 (k + r) (by omega), Matrix.mulVec_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  have hCz : (extend (casimir v d (weight n p) (eAll v n p) (fAll v n p))).mulVec
        ((thetaLastOp v n p).mulVec y') =
      casimirValue v d l • (thetaLastOp v n p).mulVec y' := by
    refine eq_of_slice_eq fun k _ => ?_
    rw [slice_extend_mulVec, map_smul, slice_thetaLastOp_mulVec, Matrix.mulVec_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ((casimir_commute (isRep_eAll_fAll (v := v) (n := n) (m := p) hd hv)).2.1.pow_right r).eq,
      ← Matrix.mulVec_mulVec, hCy, Matrix.mulVec_smul, smul_comm]
  -- the difference is a highest weight vector whose slices vanish from the label `c` on
  by_contra hne
  have hw0 := sub_ne_zero.mpr hne
  have hwC : (extend (casimir v d (weight n p) (eAll v n p) (fAll v n p))).mulVec
        ((thetaLastOp v n p).mulVec y' -
          ((v ^ ((p : ℤ) * n ^ 2 - n * l + 2 * t * ((n : ℤ) + l - t + 1)) : 𝕜ˣ) : 𝕜) • x) =
      casimirValue v d l • ((thetaLastOp v n p).mulVec y' -
          ((v ^ ((p : ℤ) * n ^ 2 - n * l + 2 * t * ((n : ℤ) + l - t + 1)) : 𝕜ˣ) : 𝕜) • x) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hCz, hC, smul_sub, smul_comm]
  obtain ⟨t', ht', htop'⟩ := exists_slice_top hw0
  have h1 := weight_eq_of_slice_top v hd hv
    (Submodule.sub_mem _ hmem (Submodule.smul_mem _ _ hx)) hwC ht' htop'
  obtain rfl : t' = t := by omega
  apply ht'
  rw [map_sub, map_smul, hz t' le_rfl, hy t' htn, sub_eq_zero]
  congr 1
  exact val_zpow_congr v (by linear_combination (-((n : ℤ) - t')) * hA)

end QuantumGroup.Sl2RMatrix
