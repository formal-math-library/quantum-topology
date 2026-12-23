/-
The invariant form on the weight lattice of a Cartan datum: symmetry, invariance under the
simple reflections, values on the simple roots.  The sum of the positive roots.
-/
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.PositiveRoots

/-!
# The invariant form on weights

Properties of `CartanDatum.weightForm`, the invariant form on the weight lattice normalised so
that the short roots have the square length `2`, and of its integer numerator
`CartanDatum.scaledWeightForm`.

## Main results

* `CartanDatum.weightForm_eq_div`: for a datum with a symmetrizer equal to `1`, the form is
  `scaledWeightForm x y / D`; `CartanDatum.IsSimple.index_mul_weightForm` for simple data.
* `CartanDatum.weightForm_comm`: the form is symmetric.
* `CartanDatum.weightForm_simpleReflection`: the form is invariant under the simple reflections.
* `CartanDatum.weightForm_simpleRoot_left`, `CartanDatum.weightForm_toWeight_left`: the form of
  an element of the root lattice with a weight.
* `CartanDatum.exists_weightForm_simpleRoot_eq_two`, `CartanDatum.two_le_weightForm_simpleRoot`:
  the shortest simple roots have the square length `2`.
* `CartanDatum.weightForm_apply_apply_of_mem_weylGroup`: the Weyl group acts by isometries.
* `CartanDatum.two_le_weightForm_of_mem_roots`, `CartanDatum.exists_mem_roots_weightForm_eq_two`:
  every root has the square length at least `2`, and some root has the square length `2`.
* `CartanDatum.twoRho_apply_of_positiveRoots_eq`, `CartanDatum.twoRho_eq_zero_of_infinite`: the
  coefficients of the sum `CartanDatum.twoRho` of the positive roots, and its default value.
* `CartanDatum.IsFiniteType.toWeight_twoRho`: in finite type the sum of the positive roots is
  twice the Weyl vector; `CartanDatum.IsFiniteType.form_twoRho_simpleRoot` and
  `CartanDatum.IsFiniteType.index_mul_twoRho` give its pairings with the simple roots and its
  coefficients.
-/

open Matrix

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### The least symmetrizer -/

omit [Fintype I] [DecidableEq I] in
/-- The least symmetrizer is at most every symmetrizer. -/
theorem iInf_d_le (i : I) : ⨅ j, C.d j ≤ C.d i :=
  ciInf_le (OrderBot.bddBelow _) i

omit [Fintype I] [DecidableEq I] in
/-- Some symmetrizer is the least one. -/
theorem exists_d_eq_iInf [Nonempty I] : ∃ i, C.d i = ⨅ j, C.d j :=
  Nat.sInf_mem (Set.range_nonempty C.d)

omit [Fintype I] [DecidableEq I] in
/-- The least symmetrizer is positive when there is an index. -/
theorem iInf_d_pos [Nonempty I] : 0 < ⨅ j, C.d j := by
  obtain ⟨i, hi⟩ := C.exists_d_eq_iInf
  exact hi ▸ C.d_pos i

omit [Fintype I] [DecidableEq I] in
/-- If some symmetrizer is `1`, the least symmetrizer is `1`. -/
theorem iInf_d_eq_one (h : ∃ i, C.d i = 1) : ⨅ j, C.d j = 1 := by
  obtain ⟨i, hi⟩ := h
  have : Nonempty I := ⟨i⟩
  exact le_antisymm (hi ▸ C.iInf_d_le i) (le_ciInf fun j => C.d_pos j)

/-! ### The integer numerator -/

/-- The matrix `diag d * adj`, with `adj` the adjugate of the Cartan matrix, is symmetric. -/
theorem d_mul_adjugate_comm (i j : I) :
    (C.d i : ℤ) * C.cartan.adjugate i j = (C.d j : ℤ) * C.cartan.adjugate j i := by
  set S : Matrix I I ℤ := Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan with hS
  have hSt : Sᵀ = S := by
    ext a b
    simp only [hS, Matrix.transpose_apply, Matrix.diagonal_mul]
    exact C.symm b a
  have hadj : S.adjugate =
      C.cartan.adjugate * Matrix.diagonal fun i => ∏ l ∈ Finset.univ.erase i, (C.d l : ℤ) := by
    rw [hS, Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal]
  have hsym : S.adjugateᵀ = S.adjugate := by rw [Matrix.adjugate_transpose, hSt]
  have h1 := congrFun (congrFun hsym i) j
  rw [hadj] at h1
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal] at h1
  have hP : ∀ k, (C.d k : ℤ) * ∏ l ∈ Finset.univ.erase k, (C.d l : ℤ) = ∏ l, (C.d l : ℤ) :=
    fun k => Finset.mul_prod_erase Finset.univ (fun l => (C.d l : ℤ)) (Finset.mem_univ k)
  have hP0 : (∏ l, (C.d l : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => by exact_mod_cast (C.d_pos l).ne'
  apply mul_left_cancel₀ hP0
  linear_combination (-(C.d i : ℤ) * C.cartan.adjugate i j) * hP j +
    ((C.d j : ℤ) * C.cartan.adjugate j i) * hP i - ((C.d i : ℤ) * C.d j) * h1

/-- The integer numerator of the form on weights is symmetric. -/
theorem scaledWeightForm_comm (x y : I → ℤ) :
    C.scaledWeightForm x y = C.scaledWeightForm y x := by
  rw [scaledWeightForm_eq_sum, scaledWeightForm_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  linear_combination (x i * y j) * C.d_mul_adjugate_comm i j

/-- The integer numerator of the form on weights changes sign with its second argument. -/
theorem scaledWeightForm_neg_right (x y : I → ℤ) :
    C.scaledWeightForm x (-y) = -C.scaledWeightForm x y := by
  rw [scaledWeightForm_comm, scaledWeightForm_neg_left, scaledWeightForm_comm]

/-- The integer numerator of the form on weights is homogeneous in its first argument. -/
theorem scaledWeightForm_smul_left (m : ℤ) (x y : I → ℤ) :
    C.scaledWeightForm (m • x) y = m * C.scaledWeightForm x y := by
  unfold scaledWeightForm
  rw [smul_dotProduct, smul_eq_mul]

/-- The integer numerator of the form on weights is homogeneous in its second argument. -/
theorem scaledWeightForm_smul_right (m : ℤ) (x y : I → ℤ) :
    C.scaledWeightForm x (m • y) = m * C.scaledWeightForm x y := by
  rw [scaledWeightForm_comm, scaledWeightForm_smul_left, scaledWeightForm_comm]

/-- The integer numerator of the form on weights is invariant under the simple reflections. -/
theorem scaledWeightForm_simpleReflection (i : I) (x y : I → ℤ) :
    C.scaledWeightForm (C.simpleReflection i x) (C.simpleReflection i y) =
      C.scaledWeightForm x y := by
  have h2 : C.simpleRoot i i = 2 := C.cartan_diag i
  have hx : C.simpleReflection i x = x + (-(x i)) • C.simpleRoot i := by
    rw [simpleReflection, sub_eq_add_neg, neg_smul]
  have hy : C.simpleReflection i y = y + (-(y i)) • C.simpleRoot i := by
    rw [simpleReflection, sub_eq_add_neg, neg_smul]
  rw [hx, hy]
  simp only [scaledWeightForm_add_left, scaledWeightForm_add_right, scaledWeightForm_smul_left,
    scaledWeightForm_smul_right, scaledWeightForm_simpleRoot_left,
    scaledWeightForm_simpleRoot_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
  ring

/-- The integer numerator of the form of an element `β` of the root lattice with a weight `x`
is `D (β, x)`, for the pairing `form` of the root lattice with the weight lattice. -/
theorem scaledWeightForm_toWeight_left (β x : I → ℤ) :
    C.scaledWeightForm (C.toWeight β) x = C.index * C.form β x := by
  have h : ∀ (s : Finset I) (f : I → I → ℤ),
      C.scaledWeightForm (∑ i ∈ s, f i) x = ∑ i ∈ s, C.scaledWeightForm (f i) x := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := C.scaledWeightForm_smul_left 0 0 x
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        scaledWeightForm_add_left, ih]
  rw [toWeight, h, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaledWeightForm_smul_left, scaledWeightForm_simpleRoot_left]
  ring

/-! ### The form -/

/-- For a datum with a symmetrizer equal to `1` the form on weights is its integer numerator
divided by the determinant `D` of the Cartan matrix. -/
theorem weightForm_eq_div (h : ∃ i, C.d i = 1) (x y : I → ℤ) :
    C.weightForm x y = C.scaledWeightForm x y / C.index := by
  rw [weightForm, C.iInf_d_eq_one h, Nat.cast_one, mul_one]

/-- For a simple datum, `D` times the form on weights is its integer numerator. -/
theorem IsSimple.index_mul_weightForm {C : CartanDatum I} (hC : C.IsSimple) (x y : I → ℤ) :
    (C.index : ℚ) * C.weightForm x y = C.scaledWeightForm x y := by
  have hD : (C.index : ℚ) ≠ 0 := by exact_mod_cast C.index_ne_zero hC.1
  rw [C.weightForm_eq_div hC.2.2, mul_div_cancel₀ _ hD]

/-- The form on weights is symmetric. -/
theorem weightForm_comm (x y : I → ℤ) : C.weightForm x y = C.weightForm y x := by
  rw [weightForm, weightForm, scaledWeightForm_comm]

/-- The form on weights is additive in its first argument. -/
theorem weightForm_add_left (x x' y : I → ℤ) :
    C.weightForm (x + x') y = C.weightForm x y + C.weightForm x' y := by
  rw [weightForm, weightForm, weightForm, scaledWeightForm_add_left, Int.cast_add, add_div]

/-- The form on weights is additive in its second argument. -/
theorem weightForm_add_right (x y y' : I → ℤ) :
    C.weightForm x (y + y') = C.weightForm x y + C.weightForm x y' := by
  rw [weightForm, weightForm, weightForm, scaledWeightForm_add_right, Int.cast_add, add_div]

/-- The form on weights is homogeneous in its first argument. -/
theorem weightForm_smul_left (m : ℤ) (x y : I → ℤ) :
    C.weightForm (m • x) y = m * C.weightForm x y := by
  rw [weightForm, weightForm, scaledWeightForm_smul_left, Int.cast_mul, mul_div_assoc]

/-- The form on weights is homogeneous in its second argument. -/
theorem weightForm_smul_right (m : ℤ) (x y : I → ℤ) :
    C.weightForm x (m • y) = m * C.weightForm x y := by
  rw [weightForm, weightForm, scaledWeightForm_smul_right, Int.cast_mul, mul_div_assoc]

/-- The form on weights is invariant under the simple reflections, which generate the Weyl
group. -/
theorem weightForm_simpleReflection (i : I) (x y : I → ℤ) :
    C.weightForm (C.simpleReflection i x) (C.simpleReflection i y) = C.weightForm x y := by
  rw [weightForm, weightForm, scaledWeightForm_simpleReflection]

/-- The form of an element `β` of the root lattice with a weight `x`, when the Cartan matrix is
not singular: the pairing `form β x = ∑ i, β i * d i * x i` divided by the least symmetrizer. -/
theorem weightForm_toWeight_left (hD : C.index ≠ 0) (β x : I → ℤ) :
    C.weightForm (C.toWeight β) x = C.form β x / (⨅ j, C.d j : ℕ) := by
  have hD' : (C.index : ℚ) ≠ 0 := by exact_mod_cast hD
  rw [weightForm, scaledWeightForm_toWeight_left, Int.cast_mul, mul_div_mul_left _ _ hD']

/-- The form of the simple root `α_i` with a weight `x`, when the Cartan matrix is not
singular: `d i * x i` divided by the least symmetrizer. -/
theorem weightForm_simpleRoot_left (hD : C.index ≠ 0) (i : I) (x : I → ℤ) :
    C.weightForm (C.simpleRoot i) x = (C.d i * x i : ℤ) / (⨅ j, C.d j : ℕ) := by
  have hD' : (C.index : ℚ) ≠ 0 := by exact_mod_cast hD
  rw [weightForm, scaledWeightForm_simpleRoot_left, Int.cast_mul, mul_div_mul_left _ _ hD']

/-- The square length of the simple root `α_i`, when the Cartan matrix is not singular: twice
the quotient of `d i` by the least symmetrizer. -/
theorem weightForm_simpleRoot_self (hD : C.index ≠ 0) (i : I) :
    C.weightForm (C.simpleRoot i) (C.simpleRoot i) = 2 * (C.d i : ℚ) / (⨅ j, C.d j : ℕ) := by
  have h2 : C.simpleRoot i i = 2 := C.cartan_diag i
  rw [weightForm_simpleRoot_left C hD, h2]
  push_cast
  ring

/-- Some simple root has the square length `2`, when the Cartan matrix is not singular. -/
theorem exists_weightForm_simpleRoot_eq_two [Nonempty I] (hD : C.index ≠ 0) :
    ∃ i, C.weightForm (C.simpleRoot i) (C.simpleRoot i) = 2 := by
  obtain ⟨i, hi⟩ := C.exists_d_eq_iInf
  refine ⟨i, ?_⟩
  have hpos : ((⨅ j, C.d j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast C.iInf_d_pos.ne'
  rw [weightForm_simpleRoot_self C hD, hi, mul_div_assoc, div_self hpos, mul_one]

/-- Every simple root has the square length at least `2`, when the Cartan matrix is not
singular. -/
theorem two_le_weightForm_simpleRoot (hD : C.index ≠ 0) (i : I) :
    2 ≤ C.weightForm (C.simpleRoot i) (C.simpleRoot i) := by
  have : Nonempty I := ⟨i⟩
  have hpos : (0 : ℚ) < (⨅ j, C.d j : ℕ) := by exact_mod_cast C.iInf_d_pos
  have hle : ((⨅ j, C.d j : ℕ) : ℚ) ≤ C.d i := by exact_mod_cast C.iInf_d_le i
  rw [weightForm_simpleRoot_self C hD, le_div_iff₀ hpos]
  linarith

/-- The Weyl group acts on the weights by isometries of the form. -/
theorem weightForm_apply_apply_of_mem_weylGroup {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ C.weylGroup) (x y : I → ℤ) : C.weightForm (w x) (w y) = C.weightForm x y := by
  have hs : ∀ w ∈ C.weylGroup, ∀ x y : I → ℤ, C.weightForm (w x) (w y) = C.weightForm x y := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨i, hi⟩ := hs
      intro x y
      rw [hi, hi, C.weightForm_simpleReflection]
    | one => intro x y; rfl
    | mul a b _ _ ha hb =>
      intro x y
      rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
    | inv a _ ha =>
      intro x y
      rw [← ha (a⁻¹ x) (a⁻¹ y)]
      simp
  exact hs w hw x y

/-- Every root has the square length at least `2`, when the Cartan matrix is not singular. -/
theorem two_le_weightForm_of_mem_roots (hD : C.index ≠ 0) {β : I → ℤ} (hβ : β ∈ C.roots) :
    2 ≤ C.weightForm (C.toWeight β) (C.toWeight β) := by
  obtain ⟨w, hw, i, hi⟩ := C.exists_weylGroup_of_mem_roots hβ
  rw [hi, C.weightForm_apply_apply_of_mem_weylGroup hw]
  exact C.two_le_weightForm_simpleRoot hD i

/-- Some root has the square length `2`, when the Cartan matrix is not singular: with
`two_le_weightForm_of_mem_roots`, the short roots are the roots of square length `2`. -/
theorem exists_mem_roots_weightForm_eq_two [Nonempty I] (hD : C.index ≠ 0) :
    ∃ β ∈ C.roots, C.weightForm (C.toWeight β) (C.toWeight β) = 2 := by
  obtain ⟨i, hi⟩ := C.exists_weightForm_simpleRoot_eq_two hD
  exact ⟨Pi.single i 1, C.single_mem_roots i, by rw [C.toWeight_single, hi]⟩

/-! ### The sum of the positive roots -/

omit [DecidableEq I] in
/-- The coefficients of the sum of the positive roots, when these are the elements of a finite
set `s`. -/
theorem twoRho_apply_of_positiveRoots_eq {s : Finset (I → ℤ)} (h : C.positiveRoots = ↑s)
    (i : I) : C.twoRho i = ∑ β ∈ s, β i := by
  rw [twoRho, Finsupp.coe_equivFunOnFinite_symm, h, finsum_mem_coe_finset, Finset.sum_apply]

omit [DecidableEq I] in
/-- The sum of the positive roots is a sum over a finite set, when there are finitely many. -/
theorem twoRho_apply_of_finite (h : C.positiveRoots.Finite) (i : I) :
    C.twoRho i = ∑ β ∈ h.toFinset, β i :=
  C.twoRho_apply_of_positiveRoots_eq h.coe_toFinset.symm i

omit [DecidableEq I] in
/-- For a datum with infinitely many positive roots, `twoRho` has its default value `0`. -/
theorem twoRho_eq_zero_of_infinite (h : C.positiveRoots.Infinite) : C.twoRho = 0 := by
  have h0 : ∑ᶠ β ∈ C.positiveRoots, β = 0 := by
    refine finsum_mem_eq_zero_of_infinite ?_
    have hs : C.positiveRoots ∩ Function.support (fun β : I → ℤ => β) = C.positiveRoots \ {0} := by
      ext β
      simp
    rw [hs]
    exact h.sdiff (Set.finite_singleton 0)
  refine Finsupp.ext fun i => ?_
  rw [twoRho, Finsupp.coe_equivFunOnFinite_symm, h0]
  rfl

omit [DecidableEq I] in
/-- The sum of the positive roots of a Cartan datum of finite type is twice the Weyl vector:
its image in the weight lattice is `2ρ`, where `ρ` is the sum of the fundamental weights. -/
theorem IsFiniteType.toWeight_twoRho {C : CartanDatum I} (hC : C.IsFiniteType) :
    C.toWeight C.twoRho = 2 • C.rho := by
  classical
  rw [twoRho, Finsupp.coe_equivFunOnFinite_symm]
  exact hC.toWeight_finsum_positiveRoots

omit [DecidableEq I] in
/-- In finite type `⟨2ρ, α_i^∨⟩ = 2` for every simple coroot. -/
theorem IsFiniteType.toWeight_twoRho_apply {C : CartanDatum I} (hC : C.IsFiniteType) (i : I) :
    C.toWeight C.twoRho i = 2 := by
  rw [hC.toWeight_twoRho]
  rfl

/-- In finite type `(2ρ, α_i) = 2 d i = (α_i, α_i)` for every simple root. -/
theorem IsFiniteType.form_twoRho_simpleRoot {C : CartanDatum I} (hC : C.IsFiniteType) (i : I) :
    C.form C.twoRho (C.simpleRoot i) = 2 * C.d i := by
  rw [← toWeight_single, form_toWeight_comm, form_single_left, hC.toWeight_twoRho_apply]
  ring

/-- In finite type the coefficient of the sum of the positive roots on the simple root `α_i` is
`2 * (∑ j, adj i j) / D`, where `adj` is the adjugate of the Cartan matrix and `D` its
determinant: `2ρ` is twice the sum of the fundamental weights, and the `i`-th coefficient of
the fundamental weight `ϖ_j` on the simple roots is `adj i j / D`. -/
theorem IsFiniteType.index_mul_twoRho {C : CartanDatum I} (hC : C.IsFiniteType) (i : I) :
    C.index * C.twoRho i = 2 * ∑ j, C.cartan.adjugate i j := by
  have h := congrArg (fun x => C.cartan.adjugate.mulVec x i) hC.toWeight_twoRho
  simp only [toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h
  rw [index, h, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rho, mul_comm]

omit [DecidableEq I] in
/-- In finite type every simple root occurs in the sum of the positive roots. -/
theorem IsFiniteType.one_le_twoRho {C : CartanDatum I} (hC : C.IsFiniteType) (i : I) :
    1 ≤ C.twoRho i := by
  classical
  have hfin := hC.finite_positiveRoots
  have hi : Pi.single i 1 ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨C.single_mem_roots i, fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]⟩
  rw [C.twoRho_apply_of_finite hfin]
  calc (1 : ℤ) = (Pi.single i 1 : I → ℤ) i := by simp
    _ ≤ ∑ β ∈ hfin.toFinset, β i :=
      Finset.single_le_sum (f := fun β : I → ℤ => β i)
        (fun β hβ => (hfin.mem_toFinset.1 hβ).2 i) hi

end CartanDatum

end QuantumGroup
