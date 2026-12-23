/-
The relations of the quantum group on the Verma module structure of Lusztig's algebra `f`.
-/
import Canon.Lemmas.QuantumGroup.VermaOperator
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.LusztigSerre

/-!
# The Verma relations on Lusztig's algebra `f`

Identified with `f`, the Verma module of highest weight `λ`, `⟨h_i, λ⟩ = n i`, carries the
operators `F_i` (left multiplication by `θ_i`), `K_i = vermaTorus C n i` and
`E_i = vermaRaise C n i`.  This file proves the relations between them:

* the counit `x ↦ (1, x)` of `f` is multiplicative and kills the generators;
* the twists `τ_i`, the bar involution and Lusztig's maps `r_i` act on the weight spaces as
  expected, and the weight spaces span `f`;
* `E_i 1 = 0` and `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, which on an element
  of weight `ν` is multiplication by a quantum integer;
* `E_i` lowers the weight by `α_i` and is locally nilpotent.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The functional `x ↦ (1, x)` is multiplicative: it is the counit of `f`. -/
theorem form_one_mul (x y : LusztigAlgebraB C) :
    form C 1 (x * y) = form C 1 x * form C 1 y := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b =>
      rw [← map_mul, ← map_one (mk C), form_mk, form_mk, form_mk, LusztigFree.form_one,
        LusztigFree.form_one, LusztigFree.form_one, map_mul]

/-- The counit of `f` kills the generators. -/
theorem form_one_theta (i : I) : form C 1 (theta C i) = 0 := by
  have h := form_one_theta_mul C i 1
  rwa [mul_one] at h

/-- The weight spaces of `f` span `f`. -/
theorem iSup_weightSpace : ⨆ ν : I →₀ ℕ, weightSpace C ν = ⊤ := by
  have key : ∀ a : FreeAlgebra (RatFunc ℚ) I, mk C a ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    intro a
    induction a using LusztigFree.induction_word with
    | hw w =>
      exact (le_iSup (fun ν : I →₀ ℕ => weightSpace C ν) (LusztigFree.weight w))
        (mk_word_mem_weightSpace C w)
    | hadd a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
    | hsmul c a ha =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨a, rfl⟩ := mk_surjective C x
  exact key a

/-- The pairing of `i` with the weight of the word `j :: w` is `i·j` plus the pairing of `i`
with the weight of `w`. -/
theorem sum_weight_cons (i j : I) (w : List I) :
    ((LusztigFree.weight (j :: w)).sum fun l k => (k : ℤ) * C.pairing i l) =
      C.pairing i j + (LusztigFree.weight w).sum fun l k => (k : ℤ) * C.pairing i l := by
  rw [LusztigFree.weight_cons, Finsupp.sum_add_index' (fun l => by simp)
    (fun l a b => by push_cast; ring), Finsupp.sum_single_index (by simp)]
  simp

/-- `τ_i` multiplies the class of a monomial `w` by `q ^ (-i·|w|)`. -/
theorem twist_mk_word (i : I) (w : List I) :
    twist C i (mk C (LusztigFree.word w)) =
      ((RatFunc.X : RatFunc ℚ) ^
        (-((LusztigFree.weight w).sum fun j k => (k : ℤ) * C.pairing i j))) •
        mk C (LusztigFree.word w) := by
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one, map_one, LusztigFree.weight_nil, Finsupp.sum_zero_index,
      neg_zero, zpow_zero, one_smul]
  | cons j w ih =>
    rw [sum_weight_cons, LusztigFree.word_cons, map_mul, map_mul, ih, mk_ι, twist_theta,
      smul_mul_smul_comm, ← zpow_add₀ RatFunc.X_ne_zero, neg_add]

/-- `τ_i` multiplies an element of weight `ν` by `q ^ (-i·ν)`. -/
theorem twist_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) :
    twist C i x =
      ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) • x := by
  refine Submodule.span_induction (p := fun x _ => twist C i x =
    ((RatFunc.X : RatFunc ℚ) ^ (-(ν.sum fun j k => (k : ℤ) * C.pairing i j))) • x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    exact twist_mk_word C i w
  · rw [map_zero, smul_zero]
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, smul_add]
  · intro a b _ hb
    rw [map_smul, hb, smul_comm]

/-- `τ_i` preserves the weight spaces. -/
theorem twist_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : twist C i x ∈ weightSpace C ν := by
  rw [twist_of_mem_weightSpace C i hx]
  exact Submodule.smul_mem _ _ hx

/-- The bar involution preserves the weight spaces. -/
theorem bar_mem_weightSpace {ν : I →₀ ℕ} {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) :
    bar C x ∈ weightSpace C ν := by
  refine Submodule.span_induction (p := fun x _ => bar C x ∈ weightSpace C ν) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl, rfl⟩
    rw [bar_mk, LusztigFree.bar_word]
    exact mk_word_mem_weightSpace C w
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [bar_smul]
    exact Submodule.smul_mem _ _ hb

open Classical in
/-- The rule of `r_i` on left multiples of a generator:
`r_i (θ_j x) = δ_ij τ_i (x) + θ_j r_i (x)`. -/
theorem derRight_theta_mul (i j : I) (x : LusztigAlgebraB C) :
    derRight C i (theta C j * x) = (if j = i then twist C i x else 0) +
      theta C j * derRight C i x := by
  rw [derRight_mul, derRight_theta]
  split_ifs <;> simp

/-- A weight with a positive coefficient at `j` is a weight plus `α_j`. -/
theorem eq_tsub_add_single {ν : I →₀ ℕ} {j : I} (h : ν j ≠ 0) :
    ν = (ν - Finsupp.single j 1) + Finsupp.single j 1 := by
  classical
  ext k
  by_cases hk : k = j
  · subst hk
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne hk]

/-- On the class of a monomial `w`, `r_i` lowers the weight by `α_i`, and vanishes when `i` does
not occur in `w`. -/
theorem derRight_mk_word (i : I) (w : List I) :
    (∀ ν : I →₀ ℕ, LusztigFree.weight w = ν + Finsupp.single i 1 →
        derRight C i (mk C (LusztigFree.word w)) ∈ weightSpace C ν) ∧
      (LusztigFree.weight w i = 0 → derRight C i (mk C (LusztigFree.word w)) = 0) := by
  classical
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one, derRight_one]
    exact ⟨fun ν _ => zero_mem _, fun _ => rfl⟩
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, mk_ι, derRight_theta_mul, LusztigFree.weight_cons]
    refine ⟨fun ν hν => ?_, fun h0 => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [if_pos rfl]
        have hw : LusztigFree.weight w = ν := by
          rw [add_comm] at hν
          exact add_right_cancel hν
        refine add_mem (twist_mem_weightSpace C j (hw ▸ mk_word_mem_weightSpace C w)) ?_
        by_cases h0 : ν j = 0
        · rw [ih.2 (by rw [hw]; exact h0), mul_zero]
          exact zero_mem _
        · have hν' := eq_tsub_add_single h0
          have h1 := ih.1 (ν - Finsupp.single j 1) (hw.trans hν')
          have h2 := theta_mul_mem_weightSpace C j h1
          rwa [← hν'] at h2
      · rw [if_neg hj, zero_add]
        have hνj : ν j ≠ 0 := by
          have h1 := DFunLike.congr_fun hν j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hj, add_zero] at h1
          omega
        have hν' := eq_tsub_add_single hνj
        have hw : LusztigFree.weight w = (ν - Finsupp.single j 1) + Finsupp.single i 1 := by
          have h1 : Finsupp.single j 1 + LusztigFree.weight w =
              Finsupp.single j 1 + ((ν - Finsupp.single j 1) + Finsupp.single i 1) := by
            rw [hν, ← add_assoc, add_comm (Finsupp.single j 1) (ν - Finsupp.single j 1), ← hν']
          exact add_left_cancel h1
        have h2 := theta_mul_mem_weightSpace C j (ih.1 _ hw)
        rwa [← hν'] at h2
    · have h1 : (Finsupp.single j 1 : I →₀ ℕ) i = 0 ∧ LusztigFree.weight w i = 0 := by
        simpa using h0
      have hj : j ≠ i := by
        intro h
        rw [h, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1.1
      rw [if_neg hj, ih.2 h1.2, mul_zero, add_zero]

/-- `r_i` lowers the weight by `α_i`. -/
theorem derRight_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (ν + Finsupp.single i 1)) : derRight C i x ∈ weightSpace C ν := by
  refine Submodule.span_induction (p := fun x _ => derRight C i x ∈ weightSpace C ν)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact (derRight_mk_word C i w).1 ν hw
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `r_i` kills the weight spaces whose weight does not contain `α_i`. -/
theorem derRight_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (hν : ν i = 0) : derRight C i x = 0 := by
  refine Submodule.span_induction (p := fun x _ => derRight C i x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    exact (derRight_mk_word C i w).2 (by rw [hw]; exact hν)
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [map_smul, hb, smul_zero]

/-- `K_i` multiplies an element of weight `ν` of the Verma module by
`q ^ (d_i n_i - i·ν) = q_i ^ ⟨h_i, λ - ν⟩`. -/
theorem vermaTorus_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) :
    vermaTorus C n i x =
      ((RatFunc.X : RatFunc ℚ) ^
        ((C.d i : ℤ) * n i - ν.sum fun j k => (k : ℤ) * C.pairing i j)) • x := by
  rw [vermaTorus_apply, twist_of_mem_weightSpace C i hx, smul_smul, ← zpow_natCast,
    ← zpow_add₀ RatFunc.X_ne_zero, Nat.cast_mul, sub_eq_add_neg]

/-- `E_i` kills the highest weight vector of the Verma module. -/
theorem vermaRaise_one (i : I) : vermaRaise C n i 1 = 0 := by
  rw [vermaRaise_apply, derRight_one, map_one (bar C), derRight_one, map_zero, smul_zero,
    smul_zero, sub_zero, smul_zero]

open Classical in
/-- The commutation rule of `E_i` with `F_j` on the Verma module:
`E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, where `K_i⁻¹` is the conjugate of
`K_i` by the bar involution. -/
theorem vermaRaise_theta_mul (i j : I) (y : LusztigAlgebraB C) :
    vermaRaise C n i (theta C j * y) = theta C j * vermaRaise C n i y +
      if j = i then
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
          (vermaTorus C n i y - bar C (vermaTorus C n i (bar C y)))
      else 0 := by
  rw [vermaRaise_mul, bar_theta, derRight_theta]
  congr 1
  by_cases h : j = i
  · rw [if_pos h, if_pos h, one_mul, map_one, one_mul, vermaTorus_apply, vermaTorus_apply,
      bar_smul, map_pow, ratFuncBar_X, inv_pow]
  · rw [if_neg h, if_neg h, zero_mul, map_zero, zero_mul, smul_zero, smul_zero, sub_zero,
      smul_zero]

/-- `E_i` lowers the weight by `α_i`. -/
theorem vermaRaise_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (ν + Finsupp.single i 1)) :
    vermaRaise C n i x ∈ weightSpace C ν := by
  rw [vermaRaise_apply]
  refine Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
  · exact derRight_mem_weightSpace C i hx
  · exact bar_mem_weightSpace C (derRight_mem_weightSpace C i (bar_mem_weightSpace C hx))

/-- `E_i` kills the weight spaces whose weight does not contain `α_i`. -/
theorem vermaRaise_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (hν : ν i = 0) : vermaRaise C n i x = 0 := by
  rw [vermaRaise_apply, derRight_eq_zero_of_mem_weightSpace C i hx hν,
    derRight_eq_zero_of_mem_weightSpace C i (bar_mem_weightSpace C hx) hν, map_zero, smul_zero,
    smul_zero, sub_zero, smul_zero]

/-- On the weight space of weight `ν`, the power `ν i + 1` of `E_i` vanishes. -/
theorem vermaRaise_pow_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : (vermaRaise C n i ^ (ν i + 1)) x = 0 := by
  suffices h : ∀ (k : ℕ) (ν : I →₀ ℕ), ν i = k → ∀ x ∈ weightSpace C ν,
      (vermaRaise C n i ^ (k + 1)) x = 0 from h (ν i) ν rfl x hx
  intro k
  induction k with
  | zero =>
    intro ν hν x hx
    rw [zero_add, pow_one]
    exact vermaRaise_eq_zero_of_mem_weightSpace C n i hx hν
  | succ k ih =>
    intro ν hν x hx
    have hν' := eq_tsub_add_single (ν := ν) (j := i) (by omega)
    have hk : (ν - Finsupp.single i 1 : I →₀ ℕ) i = k := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [hν'] at hx
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ hk _ (vermaRaise_mem_weightSpace C n i hx)

/-- `E_i` is locally nilpotent on the Verma module. -/
theorem exists_vermaRaise_pow_eq_zero (i : I) (x : LusztigAlgebraB C) :
    ∃ N : ℕ, (vermaRaise C n i ^ N) x = 0 := by
  have hx : x ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (fun ν : I →₀ ℕ => weightSpace C ν)
    (motive := fun x => ∃ N : ℕ, (vermaRaise C n i ^ N) x = 0) hx ?_ ?_ ?_
  · intro ν y hy
    exact ⟨ν i + 1, vermaRaise_pow_eq_zero_of_mem_weightSpace C n i hy⟩
  · exact ⟨0, map_zero _⟩
  · rintro y z ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨M + N, ?_⟩
    rw [map_add, pow_add, Module.End.mul_apply, hN, map_zero, zero_add, pow_mul_comm,
      Module.End.mul_apply, hM, map_zero]

end LusztigAlgebraB

end QuantumGroup
