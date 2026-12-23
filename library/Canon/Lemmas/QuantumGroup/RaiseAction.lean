/-
The action of the negative part of a quantum group on its integrable modules through the raising
operators: lemmas.
-/
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.Lemmas.QuantumGroup.VermaRelations

/-!
# The raising action of `f` on the Verma module and on `V(λ)`

Lusztig's algebra `f = QuantumGroup.LusztigAlgebraB C` is also the positive part of the quantum
group: the operators `E_i` of the Verma module, and of the integrable highest weight module
`V(λ) = QuantumGroup.IntegrableModule.RootForm C n`, satisfy every relation of the generators `θ_i`
of `f`.

* `QuantumGroup.LusztigFree.derRightBar`, `derBar`: the conjugates of `r_i` and `_i r` by the bar
  involution of the free algebra `'f`; they preserve the radical of the form.
* `QuantumGroup.LusztigAlgebraB.raiseFree_theta_mul`: for `P` in the free algebra,
  `P(E) F_j - F_j P(E) = ((bar r_j bar P)(E) K_j - K_j⁻¹ (bar _j r bar P)(E)) / (q_j - q_j⁻¹)`
  on the Verma module.
* `QuantumGroup.LusztigAlgebraB.raiseFree_eq_zero`: the radical of the form acts by zero.
* `QuantumGroup.LusztigAlgebraB.vermaRaiseHom`, `QuantumGroup.IntegrableModule.RootForm.raiseHom`:
the
  algebra homomorphisms from `f` to the operators of the Verma module and of `V(λ)` with
  `θ_i ↦ E_i`.
-/

open FreeAlgebra

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

/-- The conjugate `bar ∘ r_i ∘ bar` of `r_i` by the bar involution, a linear map. -/
noncomputable def derRightBar (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I where
  toFun x := bar (derRight C i (bar x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    rw [bar_smul, map_smul, bar_smul, ratFuncBar_ratFuncBar, RingHom.id_apply]

/-- The conjugate `bar ∘ _i r ∘ bar` of `_i r` by the bar involution, a linear map. -/
noncomputable def derBar (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I where
  toFun x := bar (der C i (bar x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    rw [bar_smul, map_smul, bar_smul, ratFuncBar_ratFuncBar, RingHom.id_apply]

theorem derRightBar_apply (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derRightBar C i x = bar (derRight C i (bar x)) := rfl

theorem derBar_apply (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derBar C i x = bar (der C i (bar x)) := rfl

/-- `τ_i` multiplies a monomial `w` by `q ^ (-i·|w|)`. -/
theorem twist_word (i : I) (w : List I) :
    twist C i (word w) =
      ((RatFunc.X : RatFunc ℚ) ^ (-((weight w).sum fun j k => (k : ℤ) * C.pairing i j))) •
        word w := by
  induction w with
  | nil => simp [word_nil, weight_nil]
  | cons j w ih =>
    rw [LusztigAlgebraB.sum_weight_cons, word_cons, map_mul, ih, twist_ι, smul_mul_smul_comm,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add]

open Classical in
/-- The rule of `bar ∘ r_i ∘ bar` on a monomial:
`θ_j w ↦ δ_ij q ^ (i·|w|) w + θ_j (bar r_i bar) (w)`. -/
theorem derRightBar_word_cons (i j : I) (w : List I) :
    derRightBar C i (word (j :: w)) =
      (if j = i then
        ((RatFunc.X : RatFunc ℚ) ^ ((weight w).sum fun l k => (k : ℤ) * C.pairing i l)) • word w
        else 0) + ι (RatFunc ℚ) j * derRightBar C i (word w) := by
  rw [derRightBar_apply, derRightBar_apply, bar_word, bar_word, word_cons, derRight_ι_mul,
    map_add, map_mul, bar_ι]
  congr 1
  split_ifs
  · rw [twist_word, bar_smul, bar_word, ratFuncBar_X_zpow, neg_neg]
  · rw [map_zero]

open Classical in
/-- The rule of `bar ∘ _i r ∘ bar` on a monomial:
`θ_j w ↦ δ_ij w + q ^ (i·j) θ_j (bar _i r bar) (w)`. -/
theorem derBar_word_cons (i j : I) (w : List I) :
    derBar C i (word (j :: w)) =
      (if j = i then word w else 0) +
        ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • (ι (RatFunc ℚ) j * derBar C i (word w)) := by
  rw [derBar_apply, derBar_apply, bar_word, bar_word, word_cons, der_ι_mul, map_add, bar_smul,
    map_mul, bar_ι, ratFuncBar_X_zpow, neg_neg]
  congr 1
  split_ifs
  · rw [bar_word]
  · rw [map_zero]

/-- The radical of the form is stable under `bar ∘ r_i ∘ bar`. -/
theorem derRightBar_mem_radical (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ formRadical C) : derRightBar C i x ∈ formRadical C :=
  bar_mem_radical C (derRight_mem_radical C i (bar_mem_radical C hx))

/-- The radical of the form is stable under `bar ∘ _i r ∘ bar`. -/
theorem derBar_mem_radical (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ formRadical C) : derBar C i x ∈ formRadical C :=
  bar_mem_radical C (der_mem_radical C i (bar_mem_radical C hx))

end LusztigFree

end QuantumGroup

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The pairing of `α_j` with `ν + α_i` is that with `ν` plus `j·i`. -/
theorem sum_pairing_add_single' (i j : I) (ν : I →₀ ℕ) :
    ((ν + Finsupp.single i 1).sum fun l k => (k : ℤ) * C.pairing j l) =
      (ν.sum fun l k => (k : ℤ) * C.pairing j l) + C.pairing j i := by
  rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
    (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

/-- `K_j E_i = q ^ (j·i) E_i K_j` on the Verma module. -/
theorem vermaTorus_vermaRaise (i j : I) (z : LusztigAlgebraB C) :
    vermaTorus C n j (vermaRaise C n i z) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • vermaRaise C n i (vermaTorus C n j z) := by
  have hz : z ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    trivial
  refine Submodule.iSup_induction _ (motive := fun z => vermaTorus C n j (vermaRaise C n i z) =
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • vermaRaise C n i (vermaTorus C n j z))
    hz ?_ ?_ ?_
  · intro ν y hy
    by_cases hν : ν i = 0
    · rw [vermaRaise_eq_zero_of_mem_weightSpace C n i hy hν, map_zero,
        vermaTorus_of_mem_weightSpace C n j hy, map_smul,
        vermaRaise_eq_zero_of_mem_weightSpace C n i hy hν, smul_zero, smul_zero]
    · have hν' := eq_tsub_add_single (ν := ν) (j := i) hν
      have hy' : y ∈ weightSpace C ((ν - Finsupp.single i 1) + Finsupp.single i 1) := by
        rw [← hν']
        exact hy
      have hE := vermaRaise_mem_weightSpace C n i hy'
      rw [vermaTorus_of_mem_weightSpace C n j hE, vermaTorus_of_mem_weightSpace C n j hy',
        map_smul, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sum_pairing_add_single']
      congr 2
      ring
  · rw [map_zero, map_zero, map_zero, smul_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz, map_add, map_add, smul_add]

/-- `E_i K_j⁻¹ = q ^ (j·i) K_j⁻¹ E_i` on the Verma module. -/
theorem vermaRaise_vermaTorusInv (i j : I) (z : LusztigAlgebraB C) :
    vermaRaise C n i (vermaTorusInv C n j z) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • vermaTorusInv C n j (vermaRaise C n i z) := by
  have hz : z ∈ ⨆ ν : I →₀ ℕ, weightSpace C ν := by
    rw [iSup_weightSpace]
    trivial
  refine Submodule.iSup_induction _ (motive := fun z => vermaRaise C n i (vermaTorusInv C n j z) =
    ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j i)) • vermaTorusInv C n j (vermaRaise C n i z))
    hz ?_ ?_ ?_
  · intro ν y hy
    by_cases hν : ν i = 0
    · rw [vermaRaise_eq_zero_of_mem_weightSpace C n i hy hν, map_zero,
        vermaTorusInv_of_mem_weightSpace C n j hy, map_smul,
        vermaRaise_eq_zero_of_mem_weightSpace C n i hy hν, smul_zero, smul_zero]
    · have hν' := eq_tsub_add_single (ν := ν) (j := i) hν
      have hy' : y ∈ weightSpace C ((ν - Finsupp.single i 1) + Finsupp.single i 1) := by
        rw [← hν']
        exact hy
      have hE := vermaRaise_mem_weightSpace C n i hy'
      rw [vermaTorusInv_of_mem_weightSpace C n j hE, vermaTorusInv_of_mem_weightSpace C n j hy',
        map_smul, smul_smul, ← zpow_neg, ← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero,
        sum_pairing_add_single']
      congr 2
      ring
  · rw [map_zero, map_zero, map_zero, smul_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz, map_add, map_add, smul_add]

/-- The algebra homomorphism from the free algebra `'f` to the operators of the Verma module
that sends `θ_i` to the operator `E_i`. -/
noncomputable def raiseFree :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  FreeAlgebra.lift (RatFunc ℚ) fun i => vermaRaise C n i

@[simp] theorem raiseFree_ι (i : I) : raiseFree C n (ι (RatFunc ℚ) i) = vermaRaise C n i := by
  simp [raiseFree]

theorem raiseFree_word_cons (i : I) (u : List I) (y : LusztigAlgebraB C) :
    raiseFree C n (LusztigFree.word (i :: u)) y =
      vermaRaise C n i (raiseFree C n (LusztigFree.word u) y) := by
  rw [LusztigFree.word_cons, map_mul, raiseFree_ι, Module.End.mul_apply]

/-- `K_j` commutes with a monomial in the `E_i` up to `q ^ (j·|u|)`. -/
theorem vermaTorus_raiseFree_word (j : I) (u : List I) (y : LusztigAlgebraB C) :
    vermaTorus C n j (raiseFree C n (LusztigFree.word u) y) =
      ((RatFunc.X : RatFunc ℚ) ^ ((LusztigFree.weight u).sum fun l k => (k : ℤ) * C.pairing j l)) •
        raiseFree C n (LusztigFree.word u) (vermaTorus C n j y) := by
  induction u with
  | nil => simp [LusztigFree.word_nil, LusztigFree.weight_nil]
  | cons i u ih =>
    rw [raiseFree_word_cons, raiseFree_word_cons, vermaTorus_vermaRaise, ih, map_smul, smul_smul,
      sum_weight_cons, ← zpow_add₀ RatFunc.X_ne_zero]


open Classical in
/-- The commutation of a monomial in the `E_i` with `F_j` on the Verma module. -/
theorem raiseFree_word_theta_mul (u : List I) (j : I) (y : LusztigAlgebraB C) :
    raiseFree C n (LusztigFree.word u) (theta C j * y) =
      theta C j * raiseFree C n (LusztigFree.word u) y +
        ((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ •
          (raiseFree C n (LusztigFree.derRightBar C j (LusztigFree.word u)) (vermaTorus C n j y) -
            vermaTorusInv C n j
              (raiseFree C n (LusztigFree.derBar C j (LusztigFree.word u)) y)) := by
  induction u generalizing y with
  | nil =>
    simp [LusztigFree.word_nil, LusztigFree.derRightBar_apply, LusztigFree.derBar_apply]
  | cons i u ih =>
    rw [raiseFree_word_cons, ih, map_add, vermaRaise_theta_mul, map_smul, map_sub,
      LusztigFree.derRightBar_word_cons, LusztigFree.derBar_word_cons, raiseFree_word_cons,
      vermaRaise_vermaTorusInv]
    simp only [map_add, map_smul, map_mul, raiseFree_ι, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl, ← vermaTorusInv_apply, vermaTorus_raiseFree_word,
        map_smul]
      simp only [LinearMap.smul_apply, smul_add, smul_sub]
      abel
    · have h' : ¬ j = i := fun h2 => h h2.symm
      rw [if_neg h, if_neg h, if_neg h']
      simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]

/-- The commutation of a polynomial in the `E_i` with `F_j` on the Verma module: for `P` in the
free algebra, `P(E) F_j - F_j P(E) = ((bar r_j bar P)(E) K_j - K_j⁻¹ (bar _j r bar P)(E)) /
(q_j - q_j⁻¹)`. -/
theorem raiseFree_theta_mul (P : FreeAlgebra (RatFunc ℚ) I) (j : I) (y : LusztigAlgebraB C) :
    raiseFree C n P (theta C j * y) =
      theta C j * raiseFree C n P y +
        ((RatFunc.X : RatFunc ℚ) ^ C.d j - ((RatFunc.X : RatFunc ℚ) ^ C.d j)⁻¹)⁻¹ •
          (raiseFree C n (LusztigFree.derRightBar C j P) (vermaTorus C n j y) -
            vermaTorusInv C n j (raiseFree C n (LusztigFree.derBar C j P) y)) := by
  induction P using LusztigFree.induction_word with
  | hw w => exact raiseFree_word_theta_mul C n w j y
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, mul_add, smul_add, smul_sub]
    abel
  | hsmul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha, mul_smul_comm, smul_add, smul_sub,
      smul_comm c]

/-- A nonempty monomial in the `E_i` kills the highest weight vector of the Verma module. -/
theorem raiseFree_word_cons_one (i : I) (u : List I) :
    raiseFree C n (LusztigFree.word (i :: u)) 1 = 0 := by
  induction u generalizing i with
  | nil =>
    rw [raiseFree_word_cons, LusztigFree.word_nil, map_one (raiseFree C n), Module.End.one_apply]
    exact vermaRaise_one C n i
  | cons k u ih => rw [raiseFree_word_cons, ih, map_zero]

/-- A polynomial in the `E_i` sends the highest weight vector of the Verma module to its
constant term times that vector. -/
theorem raiseFree_apply_one (P : FreeAlgebra (RatFunc ℚ) I) :
    raiseFree C n P 1 = (FreeAlgebra.algebraMapInv P : RatFunc ℚ) • (1 : LusztigAlgebraB C) := by
  induction P using LusztigFree.induction_word with
  | hw w =>
    cases w with
    | nil => simp [LusztigFree.word_nil]
    | cons i u =>
      rw [raiseFree_word_cons_one, LusztigFree.word_cons, LusztigFree.algebraMapInv_ι_mul,
        zero_smul]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
  | hsmul c a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_smul, smul_eq_mul]

/-- An element of the radical of Lusztig's form acts by zero on every monomial of the Verma
module, through the operators `E_i`. -/
theorem raiseFree_mk_word_eq_zero (w : List I) {P : FreeAlgebra (RatFunc ℚ) I}
    (hP : P ∈ LusztigFree.formRadical C) : raiseFree C n P (mk C (LusztigFree.word w)) = 0 := by
  induction w generalizing P with
  | nil =>
    rw [LusztigFree.word_nil, map_one, raiseFree_apply_one, ← LusztigFree.form_apply_one C,
      LusztigFree.form_eq_zero_of_mem_radical C hP, zero_smul]
  | cons j w ih =>
    rw [LusztigFree.word_cons, map_mul, mk_ι, raiseFree_theta_mul, ih hP,
      ih (LusztigFree.derBar_mem_radical C j hP),
      vermaTorus_of_mem_weightSpace C n j (mk_word_mem_weightSpace C w), map_smul,
      ih (LusztigFree.derRightBar_mem_radical C j hP)]
    simp

/-- An element of the radical of Lusztig's form acts by zero on the Verma module, through the
operators `E_i`. -/
theorem raiseFree_eq_zero {P : FreeAlgebra (RatFunc ℚ) I} (hP : P ∈ LusztigFree.formRadical C) :
    raiseFree C n P = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨a, rfl⟩ := mk_surjective C y
  rw [LinearMap.zero_apply]
  induction a using LusztigFree.induction_word with
  | hw w => exact raiseFree_mk_word_eq_zero C n w hP
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | hsmul c a ha => rw [map_smul, map_smul, ha, smul_zero]

/-- The action of Lusztig's algebra `f` on the Verma module through the operators `E_i`: the
algebra homomorphism from `f` to the operators of the Verma module with `θ_i ↦ E_i`. -/
noncomputable def vermaRaiseHom :
    LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (LusztigAlgebraB C) :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) (raiseFree C n)
    fun _ hP => raiseFree_eq_zero C n hP

@[simp] theorem vermaRaiseHom_mk (P : FreeAlgebra (RatFunc ℚ) I) :
    vermaRaiseHom C n (mk C P) = raiseFree C n P :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

@[simp] theorem vermaRaiseHom_theta (i : I) :
    vermaRaiseHom C n (theta C i) = vermaRaise C n i := by
  rw [← mk_ι, vermaRaiseHom_mk, raiseFree_ι]

/-- The operators of `f` on the Verma module through the `E_i` preserve the left ideal that
presents `V(λ)`. -/
theorem vermaRaiseHom_mem (x : LusztigAlgebraB C) {y : LusztigAlgebraB C}
    (hy : y ∈ IntegrableModule.relations C n) :
    vermaRaiseHom C n x y ∈ IntegrableModule.relations C n := by
  obtain ⟨P, rfl⟩ := mk_surjective C x
  rw [vermaRaiseHom_mk]
  induction P using LusztigFree.induction_word generalizing y with
  | hw w =>
    induction w generalizing y with
    | nil => simpa [LusztigFree.word_nil] using hy
    | cons i w ih =>
      rw [raiseFree_word_cons]
      exact vermaRaise_mem C n i (ih hy)
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha hy) (hb hy)
  | hsmul c a ha =>
    rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul (LusztigAlgebraB C) c]
    exact Submodule.smul_mem _ _ (ha hy)

end LusztigAlgebraB

end QuantumGroup

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The action of Lusztig's algebra `f` on `V(λ)` through the operators `E_i`: the algebra
homomorphism from `f` to the operators of `V(λ)` with `θ_i ↦ E_i`. -/
noncomputable def raiseHom :
    LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Carrier C n) where
  toFun x := descend C n (LusztigAlgebraB.vermaRaiseHom C n x)
    fun _ hy => LusztigAlgebraB.vermaRaiseHom_mem C n x hy
  map_one' := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨P, rfl⟩ := exists_smul_vector C n y
    rw [descend_smul_vector]
    simp
  map_mul' x z := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨P, rfl⟩ := exists_smul_vector C n y
    rw [Module.End.mul_apply, descend_smul_vector, descend_smul_vector, descend_smul_vector]
    simp
  map_zero' := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨P, rfl⟩ := exists_smul_vector C n y
    rw [descend_smul_vector]
    simp
  map_add' x z := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨P, rfl⟩ := exists_smul_vector C n y
    rw [LinearMap.add_apply, descend_smul_vector, descend_smul_vector, descend_smul_vector]
    simp [add_smul]
  commutes' a := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨P, rfl⟩ := exists_smul_vector C n y
    rw [descend_smul_vector]
    simp [Algebra.algebraMap_eq_smul_one]

/-- `x(E) (P • v_λ) = (x(E) P) • v_λ`, with the action on the Verma module on the right. -/
theorem raiseHom_smul_vector (x P : LusztigAlgebraB C) :
    raiseHom C n x (P • vector C n) = LusztigAlgebraB.vermaRaiseHom C n x P • vector C n :=
  descend_smul_vector C n _ _ P

/-- The generator `θ_i` of `f` acts on `V(λ)` through the `E`s as `E_i`. -/
@[simp] theorem raiseHom_theta (i : I) :
    raiseHom C n (LusztigAlgebraB.theta C i) = opE C n i := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨P, rfl⟩ := exists_smul_vector C n y
  rw [raiseHom_smul_vector, opE_smul_vector, LusztigAlgebraB.vermaRaiseHom_theta]

end IntegrableModule.RootForm

end QuantumGroup
