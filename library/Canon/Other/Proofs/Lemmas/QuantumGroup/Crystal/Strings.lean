import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular

/-!
# Strings in a degree of `f`

A vector of degree `ν` is `∑_{m ≤ ν i} θ_i^(m) u_m` with `u_m` of degree `ν - m α_i` killed by
`e'_i`. On these sums the Kashiwara operators shift `m`, different `m` are orthogonal, and the
norm of `θ_i^(m) u` is that of `u` times a factor congruent to one modulo `q`.

## Main statements

* `Canon.NegativeHalf.exists_isString`
* `Canon.NegativeHalf.IsString.form_eq`
* `Canon.NegativeHalf.IsString.isSmall_form_kashiwaraF_sub`: `f̃ i` and `ẽ i` are adjoint
  modulo `q`.
* `Canon.NegativeHalf.span_latticePart`: the word vectors of a degree span it.
-/

noncomputable section

open Finset
open Finsupp (single)

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I} {i : I} {ν : I →₀ ℕ} {x y u v : NegativeHalf D}
  {c c' : ℕ → NegativeHalf D}

@[simp] lemma dividedPower_zero (i : I) : dividedPower (D := D) i 0 = 1 := by
  simp [dividedPower, qFactorial_zero]

/-! ### The form on strings -/

variable (D) in
/-- The norm `(θ_i^(m), θ_i^(m))`. -/
def dividedNorm (i : I) (m : ℕ) : RatFunc ℚ := form D (dividedPower i m) (dividedPower i m)

lemma formWeight_mul_inv_qNat (i : I) (m : ℕ) :
    formWeight D i * (qNat (qVar ^ D.d i) (m + 1))⁻¹ *
        (((qVar ^ D.d i) ^ (-(m : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (1 - RatFunc.X ^ (2 * D.d i * (m + 1)))⁻¹ := by
  have hd := D.d_pos i
  have hn := qNat_qVar_pow_ne_zero (D := D) i m
  have h1 := one_sub_qVar_pow_ne_zero (n := 2 * D.d i) (by omega)
  have h2 := one_sub_qVar_pow_ne_zero (n := 2 * D.d i * (m + 1)) (by positivity)
  have hs := sub_inv_mul_qNat (qVar ^ D.d i) (m + 1)
  simp only [formWeight, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, coe_qVar, ← pow_mul] at hs ⊢
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1' : (1 : RatFunc ℚ) - RatFunc.X ^ (D.d i * 2) ≠ 0 := by rwa [mul_comm]
  field_simp at hs ⊢
  have hs' : (1 - RatFunc.X ^ (D.d i * 2)) * qNat (qVar ^ D.d i) (m + 1) *
      RatFunc.X ^ (D.d i * m) = 1 - RatFunc.X ^ (D.d i * 2 * (m + 1)) :=
    mul_left_cancel₀ (pow_ne_zero (D.d i) hX) (by linear_combination -hs)
  linear_combination -hs'

lemma form_dividedPower_succ_mul (a : ℕ) (z : NegativeHalf D) :
    form D (dividedPower i (a + 1) * u) z = formWeight D i * (qNat (qVar ^ D.d i) (a + 1))⁻¹ *
      form D (dividedPower i a * u) (skewDerivation i z) := by
  have e : dividedPower i (a + 1) =
      (qNat (qVar ^ D.d i) (a + 1))⁻¹ • (theta i * dividedPower (D := D) i a) := by
    rw [theta_mul_dividedPower, smul_smul, inv_mul_cancel₀ (qNat_qVar_pow_ne_zero i a), one_smul]
  rw [e, smul_mul_assoc, mul_assoc, map_smul, LinearMap.smul_apply, smul_eq_mul, form_theta_mul]
  ring

lemma form_dividedPower_mul_eq (hu : skewDerivation i u = 0) (hv : skewDerivation i v = 0)
    (a b : ℕ) : form D (dividedPower i a * u) (dividedPower i b * v) =
      if a = b then (∏ j ∈ range a, (1 - RatFunc.X ^ (2 * D.d i * (j + 1)))⁻¹) * form D u v
      else 0 := by
  induction a generalizing b with
  | zero =>
    rcases b with _ | b
    · simp
    · rw [dividedPower_zero, one_mul, form_comm, form_dividedPower_succ_mul, hu, map_zero]
      simp
  | succ a ih =>
    rcases b with _ | b
    · simp [form_dividedPower_succ_mul, hv]
    · rw [form_dividedPower_succ_mul, skewDerivation_dividedPower_mul hv, map_smul, smul_eq_mul,
        ← mul_assoc, ih]
      rcases eq_or_ne a b with rfl | h
      · rw [if_pos rfl, if_pos rfl, formWeight_mul_inv_qNat, prod_range_succ]
        ring
      · simp [h]

variable (D) in
lemma dividedNorm_eq_prod (i : I) (m : ℕ) :
    dividedNorm D i m = ∏ j ∈ range m, (1 - RatFunc.X ^ (2 * D.d i * (j + 1)))⁻¹ := by
  simpa [dividedNorm] using form_dividedPower_mul_eq (D := D) (i := i)
    (skewDerivation_one i) (skewDerivation_one i) m m

/-- Strings are orthogonal, and `θ_i^(a)` multiplies the norm of a top by `(θ_i^(a), θ_i^(a))`. -/
lemma form_dividedPower_mul_dividedPower_mul (hu : skewDerivation i u = 0)
    (hv : skewDerivation i v = 0) (a b : ℕ) :
    form D (dividedPower i a * u) (dividedPower i b * v) =
      if a = b then dividedNorm D i a * form D u v else 0 := by
  rw [form_dividedPower_mul_eq hu hv, dividedNorm_eq_prod]

@[simp] lemma dividedNorm_zero (i : I) : dividedNorm D i 0 = 1 := by simp [dividedNorm_eq_prod]

lemma isSmall_dividedNorm_sub_one (i : I) (m : ℕ) :
    CrystalLattice.IsSmall (dividedNorm D i m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dividedNorm_eq_prod, prod_range_succ, ← dividedNorm_eq_prod]
    exact CrystalLattice.isSmall_mul_sub_one ih (CrystalLattice.isSmall_inv_one_sub_X_pow_sub_one
      (by have := D.d_pos i; positivity))

/-! ### Strings in a degree -/

/-- The vector `x` of degree `ν` is `∑_{m ≤ ν i} θ_i^(m) c m`, with `c m` of degree `ν - m α_i`
killed by `e'_i`. -/
structure IsString (i : I) (ν : I →₀ ℕ) (x : NegativeHalf D) (c : ℕ → NegativeHalf D) : Prop where
  mem : ∀ m, c m ∈ weightSpace (ν - single i m)
  killed : ∀ m, skewDerivation i (c m) = 0
  eq_zero : ∀ m, ν i < m → c m = 0
  sum_eq : x = ∑ m ∈ range (ν i + 1), dividedPower i m * c m

lemma tsub_single_succ (i : I) (ν : I →₀ ℕ) (m : ℕ) :
    ν - single i (m + 1) = ν - single i 1 - single i m := by
  rw [tsub_tsub, ← Finsupp.single_add, add_comm]

lemma single_add_tsub_single_succ (i : I) (ν : I →₀ ℕ) (m : ℕ) :
    single i 1 + ν - single i (m + 1) = ν - single i m := by
  rw [tsub_single_succ, add_tsub_cancel_left]

/-- Every vector of degree `ν` is a sum of strings. -/
theorem exists_isString (i : I) (hx : x ∈ weightSpace ν) : ∃ c, IsString i ν x c := by
  classical
  induction hk : ν i generalizing ν x with
  | zero =>
    refine ⟨fun m => if m = 0 then x else 0, fun m => ?_, fun m => ?_, fun m hm => ?_, ?_⟩
    · rcases m with _ | m <;> simp [hx]
    · rcases m with _ | m <;> simp [skewDerivation_eq_zero_of_apply_eq_zero i hk hx]
    · simp [show m ≠ 0 by omega]
    · simp [hk]
  | succ k ih =>
    have hle : single i 1 ≤ ν := Finsupp.single_le_iff.2 (by omega)
    have hk' : (ν - single i 1 : I →₀ ℕ) i = k := by simp [hk]
    have hex : skewDerivation i x ∈ weightSpace (ν - single i 1) :=
      skewDerivation_mem_weightSpace i (by rwa [add_tsub_cancel_of_le hle])
    obtain ⟨c, hmem, hkill, hzero, hsum⟩ := ih hex hk'
    rw [hk'] at hzero hsum
    let r : ℕ → RatFunc ℚ := fun m => (((qVar ^ D.d i) ^ (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
    let y := ∑ m ∈ range (k + 1), dividedPower i (m + 1) * (r m • c m)
    have hy : y ∈ weightSpace ν := by
      refine sum_mem fun m hm => ?_
      have := Finset.mem_range.1 hm
      have hm' := dividedPower_mul_mem_weightSpace i (m + 1)
        (Submodule.smul_mem _ (r m) (hmem m))
      rwa [← tsub_single_succ, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))] at hm'
    have hey : skewDerivation i y = skewDerivation i x := by
      simp only [y, map_sum, mul_smul_comm, map_smul, skewDerivation_dividedPower_mul (hkill _),
        smul_smul, r, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul, hsum]
    refine ⟨fun m => if m = 0 then x - y else r (m - 1) • c (m - 1), fun m => ?_, fun m => ?_,
      fun m hm => ?_, ?_⟩
    · rcases m with _ | m
      · simpa using sub_mem hx hy
      · rw [if_neg (Nat.succ_ne_zero m), tsub_single_succ, Nat.add_sub_cancel]
        exact Submodule.smul_mem _ (r m) (hmem m)
    · rcases m with _ | m
      · simp [hey]
      · simp [hkill m]
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp [hzero j (by omega)]
    · rw [hk, sum_range_succ']
      simp [y]

namespace IsString

variable (hx : IsString i ν x c)
include hx

lemma mem_weightSpace : x ∈ weightSpace ν := by
  rw [hx.sum_eq]
  refine sum_mem fun m hm => ?_
  have := dividedPower_mul_mem_weightSpace i m (hx.mem m)
  rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.lt_succ_iff.1 (mem_range.1 hm)))]
    at this

lemma kashiwaraF : IsString i (single i 1 + ν) (kashiwaraF D i x)
    (fun m => if m = 0 then 0 else c (m - 1)) where
  mem m := by
    rcases m with _ | m
    · simp
    · rw [if_neg (Nat.succ_ne_zero m), single_add_tsub_single_succ, Nat.add_sub_cancel]
      exact hx.mem m
  killed m := by rcases m with _ | m <;> simp [hx.killed]
  eq_zero m hm := by
    rcases m with _ | m
    · simp
    · simpa using hx.eq_zero m (by simp at hm; omega)
  sum_eq := by
    rw [show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ']
    conv_lhs => rw [hx.sum_eq]
    simp [map_sum, kashiwaraF_dividedPower_mul (hx.killed _)]

end IsString

lemma IsString.kashiwaraE (hx : IsString i (single i 1 + ν) x c) :
    IsString i ν (kashiwaraE D i x) (fun m => c (m + 1)) where
  mem m := single_add_tsub_single_succ i ν m ▸ hx.mem (m + 1)
  killed m := hx.killed _
  eq_zero m hm := hx.eq_zero _ (by simp; omega)
  sum_eq := by
    conv_lhs => rw [hx.sum_eq]
    rw [show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ',
      map_add, map_sum]
    simp [kashiwaraE_dividedPower_mul (hx.killed _), kashiwaraE_eq_zero (hx.killed 0)]

lemma kashiwaraF_mem_weightSpace (i : I) (hx : x ∈ weightSpace ν) :
    kashiwaraF D i x ∈ weightSpace (single i 1 + ν) := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  exact hc.kashiwaraF.mem_weightSpace

lemma kashiwaraE_mem_weightSpace (i : I) (hx : x ∈ weightSpace (single i 1 + ν)) :
    kashiwaraE D i x ∈ weightSpace ν := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  exact hc.kashiwaraE.mem_weightSpace

lemma kashiwaraE_eq_zero_of_apply_eq_zero (i : I) (hν : ν i = 0) (hx : x ∈ weightSpace ν) :
    kashiwaraE D i x = 0 :=
  kashiwaraE_eq_zero (skewDerivation_eq_zero_of_apply_eq_zero i hν hx)

namespace IsString

/-- The form in the strings of one index. -/
lemma form_eq (hx : IsString i ν x c) (hy : IsString i ν y c') :
    form D x y = ∑ m ∈ range (ν i + 1), dividedNorm D i m * form D (c m) (c' m) := by
  classical
  conv_lhs => rw [hx.sum_eq]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hy.sum_eq, map_sum]
  simp only [form_dividedPower_mul_dividedPower_mul (hx.killed m) (hy.killed _)]
  rw [Finset.sum_ite_eq, if_pos hm]

lemma form_kashiwaraF_sub (hx : IsString i ν x c) (hy : IsString i (single i 1 + ν) y c') :
    form D (NegativeHalf.kashiwaraF D i x) y - form D x (NegativeHalf.kashiwaraE D i y) =
      ∑ m ∈ range (ν i + 1),
        (dividedNorm D i (m + 1) - dividedNorm D i m) * form D (c m) (c' (m + 1)) := by
  rw [hx.kashiwaraF.form_eq hy, hx.form_eq hy.kashiwaraE,
    show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega, sum_range_succ']
  simp [sub_mul, Finset.sum_sub_distrib]

/-- `f̃ i` and `ẽ i` are adjoint modulo `q` once the forms of the string tops are regular. -/
lemma isSmall_form_kashiwaraF_sub (hx : IsString i ν x c)
    (hy : IsString i (single i 1 + ν) y c')
    (h : ∀ m ≤ ν i, form D (c m) (c' (m + 1)) ∈ regularAtZero) :
    CrystalLattice.IsSmall
      (form D (NegativeHalf.kashiwaraF D i x) y - form D x (NegativeHalf.kashiwaraE D i y)) := by
  rw [hx.form_kashiwaraF_sub hy]
  refine CrystalLattice.IsSmall.sum fun m hm => CrystalLattice.IsSmall.mul_right ?_
    (h m (Nat.lt_succ_iff.1 (mem_range.1 hm)))
  rw [← sub_sub_sub_cancel_right (dividedNorm D i (m + 1)) (dividedNorm D i m) 1]
  exact (isSmall_dividedNorm_sub_one i (m + 1)).sub (isSmall_dividedNorm_sub_one i m)

end IsString

/-! ### Spanning by word vectors -/

lemma theta_mul_mem_map_kashiwaraF (i : I) (hx : x ∈ weightSpace ν) :
    theta i * x ∈ (weightSpace ν).map (kashiwaraF D i) := by
  obtain ⟨c, hc⟩ := exists_isString i hx
  rw [hc.sum_eq, mul_sum]
  refine sum_mem fun m hm => ?_
  rw [← mul_assoc, theta_mul_dividedPower, smul_mul_assoc,
    ← kashiwaraF_dividedPower_mul (hc.killed m)]
  refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
  have := dividedPower_mul_mem_weightSpace i m (hc.mem m)
  rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.lt_succ_iff.1 (mem_range.1 hm)))]
    at this

lemma wordVector_mem_weightSpace (w : List I) :
    wordVector D w ∈ weightSpace (wordWeight w) := by
  induction w with
  | nil => exact one_mem_weightSpace
  | cons j w ih =>
    rw [wordVector_cons, wordWeight_cons]
    exact kashiwaraF_mem_weightSpace j ih

lemma wordVector_replicate (j : I) : ∀ r : ℕ,
    wordVector D (List.replicate r j) = dividedPower j r
  | 0 => by simp
  | r + 1 => by
    have h := kashiwaraF_dividedPower_mul (skewDerivation_one (D := D) j) r
    rw [mul_one, mul_one] at h
    rw [List.replicate_succ, wordVector_cons, wordVector_replicate j r, h]

lemma latticePart_le (ν : I →₀ ℕ) :
    latticePart D ν ≤ (weightSpace ν).restrictScalars regularAtZero :=
  Submodule.span_le.2 fun _ ⟨w, hw, hx⟩ => hx ▸ hw ▸ wordVector_mem_weightSpace w

/-- The word vectors of degree `ν` span the degree. -/
theorem span_latticePart (ν : I →₀ ℕ) :
    Submodule.span (RatFunc ℚ) (latticePart D ν : Set (NegativeHalf D)) = weightSpace ν := by
  refine le_antisymm (Submodule.span_le.2 (latticePart_le ν)) ?_
  induction ν using WellFoundedLT.induction with
  | _ ν ih =>
    rw [weightSpace, Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    cases w with
    | nil => exact Submodule.subset_span (wordVector_mem_latticePart D [])
    | cons j w =>
      obtain ⟨z, hz, hz'⟩ := theta_mul_mem_map_kashiwaraF (D := D) j (prod_mem_weightSpace w)
      have hlt : wordWeight w < wordWeight (j :: w) := by
        rw [wordWeight_cons]
        refine lt_of_le_of_ne le_add_self fun e => ?_
        simpa using DFunLike.congr_fun e j
      rw [SetLike.mem_coe, List.map_cons, List.prod_cons, ← hz']
      have hmem := ih _ hlt hz
      clear hz hz'
      induction hmem using Submodule.span_induction with
      | mem a ha =>
        rw [wordWeight_cons]
        exact Submodule.subset_span (kashiwaraF_mem_latticePart D j ha)
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end Canon.NegativeHalf

end
