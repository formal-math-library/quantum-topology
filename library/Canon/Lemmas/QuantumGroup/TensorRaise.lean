/-
The generators `E_i` and `K_i` on the first factors of a tensor product of integrable modules.
-/
import Canon.Lemmas.QuantumGroup.TensorMapCommute
import Canon.Lemmas.QuantumGroup.TensorLowerFormula
import Canon.Lemmas.QuantumGroup.RaiseCommutator

/-!
# The generators `E_i` on the first factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

The generator `E_i` acts on the first `r` factors of a tensor product of integrable highest
weight modules through the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, and `K_i` acts on them by
`K_i ⊗ ⋯ ⊗ K_i`.  With the operators `F_j` on the first `r` factors (`lowerGen`) they satisfy
the relations of the quantum group, and the commutator of `E_i` with the action of an element
of Lusztig's algebra `f` through the `F_j` is given by the twisted derivations of `f`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.torusUpTo C lam r i`, `torusInvUpTo C lam r i`: the
operators
  `K_i` and `K_i⁻¹` on the first `r` factors.
* `QuantumGroup.IntegrableModule.RootForm.raiseGen C lam r i`: the operator `E_i` on the first `r`
  factors, through the coproduct.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.lowerGen_mul_raiseGen_sub`:
  `F_j E_i - E_i F_j = δ_ij (K_i⁻¹ - K_i) / (q_i - q_i⁻¹)` on the first `r` factors.
* `QuantumGroup.IntegrableModule.RootForm.lowerUpTo_mul_raiseGen_sub`: for `a` in `f_ν`,
  `a⁻ E_i - E_i a⁻ = q^(i·ν - i·i) ((_i r a)⁻ K_i⁻¹ - K_i (r_i a)⁻) / (q_i - q_i⁻¹)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The operators `K_i⁻¹` and `K_j⁻¹` of `V(λ)` commute. -/
theorem opKInv_opKInv_comm (n : I → ℕ) (i j : I) (x : IntegrableModule.RootForm C n) :
    opKInv C n i (opKInv C n j x) = opKInv C n j (opKInv C n i x) := by
  have h := opK_opKInv_comm C n i j (opKInv C n i x)
  rw [opK_opKInv] at h
  have h2 := congrArg (opKInv C n i) h
  rw [opKInv_opK] at h2
  exact h2.symm

/-- A step of the computation of a commutator of two sums: if `k`, `f` commute with `R` and
`T`, `L` commutes with `e`, `L T = a T L` and `e k = a k e`, then
`[L k + f, R + T e] = [L, R] k + T [f, e]`. -/
theorem add_mul_add_sub_comm {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (a : RatFunc ℚ)
    (L R T k f e : A) (hkR : Commute k R) (hfR : Commute f R) (hkT : Commute k T)
    (hfT : Commute f T) (hLe : Commute L e) (hLT : L * T = a • (T * L))
    (hek : e * k = a • (k * e)) :
    (L * k + f) * (R + T * e) - (R + T * e) * (L * k + f) =
      (L * R - R * L) * k + T * (f * e - e * f) := by
  have h1 : L * k * R = L * R * k := by rw [mul_assoc, hkR.eq, ← mul_assoc]
  have h3 : L * k * (T * e) = a • (T * L * k * e) := by
    rw [← mul_assoc, mul_assoc L k T, hkT.eq, ← mul_assoc, hLT, smul_mul_assoc, smul_mul_assoc]
  have h4 : T * e * (L * k) = a • (T * L * k * e) := by
    rw [mul_assoc T e, ← mul_assoc e L k, ← hLe.eq, mul_assoc L e k, hek, mul_smul_comm,
      mul_smul_comm, ← mul_assoc, ← mul_assoc]
  have h5 : f * (T * e) = T * (f * e) := by rw [← mul_assoc, hfT.eq, mul_assoc]
  simp only [add_mul, mul_add]
  rw [h1, hfR.eq, h3, h4, h5]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator `K_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, and the identity on
the other factors. -/
noncomputable def torusUpTo (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  PiTensorProduct.map fun m' => if (m' : ℕ) < r then opK C (lam m') i else 1

/-- The operator `K_i⁻¹` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, and the identity on
the other factors. -/
noncomputable def torusInvUpTo (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  PiTensorProduct.map fun m' => if (m' : ℕ) < r then opKInv C (lam m') i else 1

/-- The generator `E_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, through the iterated
coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, and the identity on the other factors. -/
noncomputable def raiseGen (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  ∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
    if m' < m then opK C (lam m') i else if m' = m then opE C (lam m') i else 1

/-- On no factor, `K_i` is the identity. -/
theorem torusUpTo_zero (i : I) : torusUpTo C lam 0 i = 1 := by
  rw [torusUpTo, ← PiTensorProduct.map_one]
  congr 1

/-- On no factor, `K_i⁻¹` is the identity. -/
theorem torusInvUpTo_zero (i : I) : torusInvUpTo C lam 0 i = 1 := by
  rw [torusInvUpTo, ← PiTensorProduct.map_one]
  congr 1

/-- `K_i` on the first `r + 1` factors is `K_i` on the first `r` factors and on the factor
`r`. -/
theorem torusUpTo_succ (i : I) {r : ℕ} (hr : r < l) :
    torusUpTo C lam (r + 1) i =
      torusUpTo C lam r i * factorEnd C lam ⟨r, hr⟩ (opK C (lam ⟨r, hr⟩) i) := by
  rw [torusUpTo, torusUpTo, map_mul_factorEnd]
  congr 1
  funext m'
  by_cases hm : m' = ⟨r, hr⟩
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), one_mul]
  · have hval : (m' : ℕ) ≠ r := fun h => hm (Fin.ext h)
    rw [Function.update_of_ne hm]
    by_cases h2 : (m' : ℕ) < r
    · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
    · rw [if_neg h2, if_neg (by omega)]

/-- `K_i⁻¹` on the first `r + 1` factors is `K_i⁻¹` on the first `r` factors and on the factor
`r`. -/
theorem torusInvUpTo_succ (i : I) {r : ℕ} (hr : r < l) :
    torusInvUpTo C lam (r + 1) i =
      torusInvUpTo C lam r i * factorEnd C lam ⟨r, hr⟩ (opKInv C (lam ⟨r, hr⟩) i) := by
  rw [torusInvUpTo, torusInvUpTo, map_mul_factorEnd]
  congr 1
  funext m'
  by_cases hm : m' = ⟨r, hr⟩
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), one_mul]
  · have hval : (m' : ℕ) ≠ r := fun h => hm (Fin.ext h)
    rw [Function.update_of_ne hm]
    by_cases h2 : (m' : ℕ) < r
    · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
    · rw [if_neg h2, if_neg (by omega)]

/-- On no factor, `E_i` is zero. -/
theorem raiseGen_zero (i : I) : raiseGen C lam 0 i = 0 := by
  rw [raiseGen]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  exact absurd hm.2 (Nat.not_lt_zero _)

/-- The recursion `Δ^(r+1) = (Δ^(r) ⊗ 1) ∘ Δ` read on `E_i`: on the first `r + 1` factors `E_i`
is `E_i` on the first `r` factors plus `K_i` on the first `r` factors times `E_i` on the factor
`r`. -/
theorem raiseGen_succ (i : I) {r : ℕ} (hr : r < l) :
    raiseGen C lam (r + 1) i =
      raiseGen C lam r i +
        torusUpTo C lam r i * factorEnd C lam ⟨r, hr⟩ (opE C (lam ⟨r, hr⟩) i) := by
  have hsplit : (Finset.univ.filter fun m : Fin l => m.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter fun m : Fin l => m.val < r) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hm : m = ⟨r, hr⟩
      · exact Or.inl hm
      · exact Or.inr (lt_of_le_of_ne (Nat.le_of_lt_succ h) fun h2 => hm (Fin.ext h2))
    · rintro (rfl | h)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
  have hnot : (⟨r, hr⟩ : Fin l) ∉ Finset.univ.filter fun m : Fin l => m.val < r := by
    simp
  rw [raiseGen, raiseGen, hsplit, Finset.sum_insert hnot, add_comm]
  congr 1
  rw [torusUpTo, map_mul_factorEnd]
  congr 1
  funext m'
  by_cases hm : m' = ⟨r, hr⟩
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), one_mul]
  · rw [Function.update_of_ne hm, if_neg hm]
    by_cases h2 : m' < ⟨r, hr⟩
    · rw [if_pos h2, if_pos (Fin.lt_def.mp h2)]
    · rw [if_neg h2, if_neg fun h3 => h2 (Fin.lt_def.mpr h3)]

/-- On all factors, `E_i` through the coproduct is the action of `E_i` on the tensor
product. -/
theorem raiseGen_eq_piTensorE {r : ℕ} (h : l ≤ r) (i : I) :
    raiseGen C lam r i = Carrier.piTensorE C lam i := by
  rw [raiseGen, piTensorE_eq_sum_ite, Finset.filter_true_of_mem fun m _ => lt_of_lt_of_le m.isLt h]

/-- `K_i` on the first `r` factors commutes with the operators on a later factor. -/
theorem torusUpTo_commute (r : ℕ) (i : I) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    Commute (torusUpTo C lam r i) (factorEnd C lam m g) := by
  refine commute_map_factorEnd C lam m g _ ?_
  show Commute (if (m : ℕ) < r then opK C (lam m) i else 1) g
  rw [if_neg (not_lt.mpr hm)]
  exact Commute.one_left g

/-- `K_i⁻¹` on the first `r` factors commutes with the operators on a later factor. -/
theorem torusInvUpTo_commute (r : ℕ) (i : I) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    Commute (torusInvUpTo C lam r i) (factorEnd C lam m g) := by
  refine commute_map_factorEnd C lam m g _ ?_
  show Commute (if (m : ℕ) < r then opKInv C (lam m) i else 1) g
  rw [if_neg (not_lt.mpr hm)]
  exact Commute.one_left g

/-- `E_i` on the first `r` factors commutes with the operators on a later factor. -/
theorem raiseGen_commute (r : ℕ) (i : I) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    Commute (raiseGen C lam r i) (factorEnd C lam m g) := by
  rw [raiseGen]
  refine Commute.sum_left _ _ _ fun m₀ hm₀ => ?_
  rw [Finset.mem_filter] at hm₀
  have hlt : m₀ < m := Fin.lt_def.mpr (lt_of_lt_of_le hm₀.2 hm)
  refine commute_map_factorEnd C lam m g _ ?_
  show Commute (if m < m₀ then opK C (lam m) i else if m = m₀ then opE C (lam m) i else 1) g
  rw [if_neg (not_lt.mpr hlt.le), if_neg hlt.ne']
  exact Commute.one_left g

/-- `K_i⁻¹ F_j = q^(i·j) F_j K_i⁻¹` on the first `r` factors. -/
theorem torusInvUpTo_mul_lowerGen (i j : I) (r : ℕ) :
    torusInvUpTo C lam r i * lowerGen C lam r j =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
        (lowerGen C lam r j * torusInvUpTo C lam r i) := by
  refine map_mul_lowerGen C lam _ _ j r (fun m' hm' => ?_) (fun m' hm' => ?_)
  · show (if (m' : ℕ) < r then opKInv C (lam m') i else 1) * opF C (lam m') j =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
        (opF C (lam m') j * if (m' : ℕ) < r then opKInv C (lam m') i else 1)
    rw [if_pos hm']
    exact LinearMap.ext fun x => opKInv_opF_pair C (lam m') i j x
  · show Commute (if (m' : ℕ) < r then opKInv C (lam m') i else 1) (opKInv C (lam m') j)
    rw [if_pos hm']
    exact LinearMap.ext fun x => opKInv_opKInv_comm C (lam m') i j x

/-- `F_j K_i = q^(i·j) K_i F_j` on the first `r` factors. -/
theorem lowerGen_mul_torusUpTo (i j : I) (r : ℕ) :
    lowerGen C lam r j * torusUpTo C lam r i =
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
        (torusUpTo C lam r i * lowerGen C lam r j) := by
  have h := map_mul_lowerGen C lam
    (fun m' : Fin l => if (m' : ℕ) < r then opK C (lam m') i else 1)
    ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) j r
    (fun m' hm' => by
      rw [if_pos hm']
      exact LinearMap.ext fun x => opK_opF_general C (lam m') i j x)
    (fun m' hm' => by
      rw [if_pos hm']
      exact LinearMap.ext fun x => opK_opKInv_comm C (lam m') i j x)
  rw [torusUpTo, h, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero,
    one_smul]

open Classical in
/-- `F_j E_i - E_i F_j = δ_ij (K_i⁻¹ - K_i) / (q_i - q_i⁻¹)` on the first `r` factors. -/
theorem lowerGen_mul_raiseGen_sub (i j : I) {r : ℕ} (hr : r ≤ l) :
    lowerGen C lam r j * raiseGen C lam r i - raiseGen C lam r i * lowerGen C lam r j =
      if j = i then
        ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
          (torusInvUpTo C lam r i - torusUpTo C lam r i)
      else 0 := by
  induction r with
  | zero =>
    rw [lowerGen_zero, raiseGen_zero, zero_mul, sub_self, torusUpTo_zero,
      torusInvUpTo_zero, sub_self, smul_zero, ite_self]
  | succ r ih =>
    have hr' : r < l := hr
    have hek : factorEnd C lam ⟨r, hr'⟩ (opE C (lam ⟨r, hr'⟩) i) *
        factorEnd C lam ⟨r, hr'⟩ (opKInv C (lam ⟨r, hr'⟩) j) =
        ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) •
          (factorEnd C lam ⟨r, hr'⟩ (opKInv C (lam ⟨r, hr'⟩) j) *
            factorEnd C lam ⟨r, hr'⟩ (opE C (lam ⟨r, hr'⟩) i)) := by
      have hji : C.pairing j i = C.pairing i j := C.symm j i
      rw [← factorEnd_mul, ← factorEnd_mul, opE_mul_opKInv, hji, map_smul]
    have hfe : factorEnd C lam ⟨r, hr'⟩ (opF C (lam ⟨r, hr'⟩) j) *
        factorEnd C lam ⟨r, hr'⟩ (opE C (lam ⟨r, hr'⟩) i) -
        factorEnd C lam ⟨r, hr'⟩ (opE C (lam ⟨r, hr'⟩) i) *
          factorEnd C lam ⟨r, hr'⟩ (opF C (lam ⟨r, hr'⟩) j) =
        if j = i then
          ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
            (factorEnd C lam ⟨r, hr'⟩ (opKInv C (lam ⟨r, hr'⟩) i) -
              factorEnd C lam ⟨r, hr'⟩ (opK C (lam ⟨r, hr'⟩) i))
        else 0 := by
      have h := opE_mul_opF_sub_pair C (lam ⟨r, hr'⟩) j i
      rw [← factorEnd_mul, ← factorEnd_mul, ← map_sub, ← neg_sub, h]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, if_pos rfl, ← smul_neg, neg_sub, map_smul, map_sub]
      · rw [if_neg hji, if_neg fun h2 => hji h2.symm, neg_zero, map_zero]
    rw [lowerGen_succ C lam j hr', raiseGen_succ C lam i hr',
      add_mul_add_sub_comm ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) _ _ _ _ _ _
        (raiseGen_commute C lam r i ⟨r, hr'⟩ le_rfl _).symm
        (raiseGen_commute C lam r i ⟨r, hr'⟩ le_rfl _).symm
        (torusUpTo_commute C lam r i ⟨r, hr'⟩ le_rfl _).symm
        (torusUpTo_commute C lam r i ⟨r, hr'⟩ le_rfl _).symm
        (lowerGen_commute C lam r j ⟨r, hr'⟩ le_rfl _)
        (lowerGen_mul_torusUpTo C lam i j r) hek,
      ih (le_of_lt hr'), hfe, torusInvUpTo_succ C lam i hr', torusUpTo_succ C lam i hr']
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, if_pos rfl, smul_mul_assoc, mul_smul_comm, ← smul_add]
      congr 1
      rw [sub_mul, mul_sub]
      abel
    · rw [if_neg hji, if_neg hji, if_neg hji, zero_mul, mul_zero, add_zero]

/-- For `a` in `f_ν`, acting on the first `r` factors through the `F_j`:
`K_i⁻¹ a⁻ = q^(i·ν) a⁻ K_i⁻¹`. -/
theorem torusInvUpTo_mul_lowerUpTo (i : I) (r : ℕ) {ν : I →₀ ℕ} {a : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) :
    torusInvUpTo C lam r i * lowerUpTo C lam r a =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (lowerUpTo C lam r a * torusInvUpTo C lam r i) := by
  refine Submodule.span_induction (p := fun a _ =>
    torusInvUpTo C lam r i * lowerUpTo C lam r a =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (lowerUpTo C lam r a * torusInvUpTo C lam r i)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, hw, rfl⟩
    rw [lowerUpTo_mk, LusztigFree.mul_lift_word C (fun j => lowerGen C lam r j) _ i
      (fun j => torusInvUpTo_mul_lowerGen C lam i j r), hw]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, mul_add, ha, hb, add_mul, smul_add]
  · intro c a _ ha
    rw [map_smul, mul_smul_comm, ha, smul_mul_assoc, smul_comm]

/-- For `a` in `f_ν`, acting on the first `r` factors through the `F_j`:
`a⁻ K_i = q^(i·ν) K_i a⁻`. -/
theorem lowerUpTo_mul_torusUpTo (i : I) (r : ℕ) {ν : I →₀ ℕ} {a : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) :
    lowerUpTo C lam r a * torusUpTo C lam r i =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (torusUpTo C lam r i * lowerUpTo C lam r a) := by
  refine Submodule.span_induction (p := fun a _ =>
    lowerUpTo C lam r a * torusUpTo C lam r i =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (torusUpTo C lam r i * lowerUpTo C lam r a)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, hw, rfl⟩
    rw [lowerUpTo_mk, LusztigFree.lift_word_mul C (fun j => lowerGen C lam r j) _ i
      (fun j => lowerGen_mul_torusUpTo C lam i j r), hw]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul, ha, hb, mul_add, smul_add]
  · intro c a _ ha
    rw [map_smul, smul_mul_assoc, ha, mul_smul_comm, smul_comm]

/-- The commutator of the action of `a` in `f_ν` on the first `r` factors, through the `F_j`,
with `E_i` on the first `r` factors:
`a⁻ E_i - E_i a⁻ = q^(i·ν - i·i) ((_i r a)⁻ K_i⁻¹ - K_i (r_i a)⁻) / (q_i - q_i⁻¹)`. -/
theorem lowerUpTo_mul_raiseGen_sub (i : I) {r : ℕ} (hr : r ≤ l) {ν : I →₀ ℕ}
    {a : LusztigAlgebraB C} (ha : a ∈ LusztigAlgebraB.weightSpace C ν) :
    lowerUpTo C lam r a * raiseGen C lam r i - raiseGen C lam r i * lowerUpTo C lam r a =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (lowerUpTo C lam r (LusztigAlgebraB.der C i a) * torusInvUpTo C lam r i -
          torusUpTo C lam r i * lowerUpTo C lam r (LusztigAlgebraB.derRight C i a)) := by
  classical
  refine Submodule.span_induction (p := fun a _ =>
    lowerUpTo C lam r a * raiseGen C lam r i - raiseGen C lam r i * lowerUpTo C lam r a =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (lowerUpTo C lam r (LusztigAlgebraB.der C i a) * torusInvUpTo C lam r i -
          torusUpTo C lam r i * lowerUpTo C lam r (LusztigAlgebraB.derRight C i a))) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, hw, rfl⟩
    rw [lowerUpTo_mk, LusztigFree.lift_mul_sub_mul_lift C (fun j => lowerGen C lam r j)
      (raiseGen C lam r i) (torusInvUpTo C lam r i) (torusUpTo C lam r i) i
      (fun j => lowerGen_mul_raiseGen_sub C lam i j hr)
      (fun j => torusInvUpTo_mul_lowerGen C lam i j r)
      (fun j => lowerGen_mul_torusUpTo C lam i j r),
      LusztigFree.derRightBar_word, LusztigFree.derBar_word, hw, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm, LusztigAlgebraB.der_mk, LusztigAlgebraB.derRight_mk,
      lowerUpTo_mk, lowerUpTo_mk, mul_smul]
    congr 1
    rw [smul_sub]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul, mul_add, add_sub_add_comm, ha, hb, ← smul_add]
    congr 1
    simp only [map_add, add_mul, mul_add]
    abel
  · intro c a _ ha
    have h2 := congrArg (c • ·) ha
    beta_reduce at h2
    rw [smul_sub, smul_comm, smul_sub] at h2
    rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm]
    exact h2

end IntegrableModule.RootForm

end QuantumGroup
