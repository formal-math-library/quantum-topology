import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TensorPower

/-!
# The double braiding on highest weight vectors

The double braiding of a module with an irreducible one is natural in the module, and on a highest
weight vector of weight `μ` in the product of the modules of highest weights `λ` and `l` it is the
scalar `A ^ (μ (μ + 2) - λ (λ + 2) - l (l + 2))`.

## Main results

* `Canon.QHolonomicity.WeightModule.doubleBraiding_mul_tensorHom`
* `Canon.QHolonomicity.WeightModule.doubleBraiding_irreducible_highest`
* `Canon.QHolonomicity.WeightModule.exists_lift_of_mem_highest_tensor`
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The R-matrix carries the coproduct of the raising operator to the opposite one. -/
theorem rMatrixMap_mul_raise (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι)
    {N : WeightModule K κ} (hN : N.HasCommutatorRelation A) :
    rMatrixMap A M N * (M.tensor A N).raise =
      (N.tensor A M).raise.submatrix Prod.swap Prod.swap * rMatrixMap A M N := by
  have h := rMatrixMap_mul_lower hA hN.flip M.flip
  have hr : rMatrixMap A N.flip M.flip =
      (rMatrixMap A M N).submatrix (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) := by
    ext x y
    simp [rMatrixMap, rMatrix_flip]
  have hl : (M.flip.tensor A N.flip).lower.submatrix Prod.swap Prod.swap =
      ((N.tensor A M).raise.submatrix Prod.swap Prod.swap).submatrix (Equiv.prodComm κ ι)
        (Equiv.prodComm κ ι) := by
    rw [lower_flip_tensor]; rfl
  rw [hl, hr, lower_flip_tensor] at h
  rw [show (M.tensor A N).raise.submatrix Prod.swap Prod.swap =
    (M.tensor A N).raise.submatrix (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) from rfl,
    submatrix_mul_equiv, submatrix_mul_equiv] at h
  exact Matrix.ext fun x y => by simpa using congrFun₂ h (x.2, x.1) (y.2, y.1)

variable (A) in
/-- The double braiding `R₂₁ R` on a tensor product, the left factor first above and then below. -/
def doubleBraiding (M : WeightModule K ι) (N : WeightModule K κ) :
    Matrix (ι × κ) (ι × κ) K :=
  (rMatrixMap A N M).submatrix Prod.swap Prod.swap * rMatrixMap A M N

/-- The double braiding commutes with the raising operator. -/
theorem commute_doubleBraiding_raise (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} {N : WeightModule K κ} (hM : M.HasCommutatorRelation A)
    (hN : N.HasCommutatorRelation A) :
    Commute (doubleBraiding A M N) (M.tensor A N).raise := by
  rw [Commute, SemiconjBy, doubleBraiding, Matrix.mul_assoc, rMatrixMap_mul_raise hA M hN,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  have h := congrArg (fun Z : Matrix (κ × ι) (κ × ι) K =>
    Z.submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ)) (rMatrixMap_mul_raise hA N hM)
  simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm ι κ) _] at h
  simp [submatrix_submatrix, Function.comp_def] at h
  exact h

/-- The double braiding keeps the weight. -/
theorem preservesWeight_doubleBraiding (A : Kˣ) (M : WeightModule K ι) (N : WeightModule K κ) :
    PreservesWeight (M.tensor A N).wt (doubleBraiding A M N) := by
  refine PreservesWeight.mul (fun {x y} h => ?_) fun {x y} h => ?_
  · have := wt_eq_of_rMatrix_ne_zero h
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    simp only [tensor]
    omega
  · exact wt_eq_of_rMatrix_ne_zero h

/-- A map of the left factor gives a map of tensor products. -/
theorem IsHom.tensorRight {μ : Type*} [Fintype μ] [DecidableEq μ] {M : WeightModule K ι}
    {M' : WeightModule K κ} {g : Matrix κ ι K} (hg : IsHom M M' g) (N : WeightModule K μ) :
    IsHom (M.tensor A N) (M'.tensor A N) (g ⊗ₖ (1 : Matrix μ μ K)) := by
  have hw : ∀ k, g * M.weightPow A k = M'.weightPow A k * g := fun k => by
    ext i j
    rw [weightPow, weightPow, mul_diagonal, diagonal_mul]
    by_cases h : g i j = 0
    · simp [h]
    · rw [hg.1 i j h, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    rw [kroneckerMap_apply] at h
    obtain rfl : i = j := by_contra fun hij => right_ne_zero_of_mul h (one_apply_ne hij)
    simp [tensor, hg.1 a b (left_ne_zero_of_mul h)]
  · simp [tensor, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, hg.2.1, hw]
  · simp [tensor, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, hg.2.2]

/-- The double braiding is natural in the left factor. -/
theorem doubleBraiding_mul_tensorHom {μ : Type*} [Fintype μ] [DecidableEq μ]
    {M : WeightModule K ι} {M' : WeightModule K κ} {g : Matrix κ ι K} (hg : IsHom M M' g)
    (N : WeightModule K μ) :
    doubleBraiding A M' N * (g ⊗ₖ (1 : Matrix μ μ K)) =
      (g ⊗ₖ (1 : Matrix μ μ K)) * doubleBraiding A M N := by
  have h1 : rMatrixMap A M' N * (g ⊗ₖ (1 : Matrix μ μ K)) =
      (g ⊗ₖ (1 : Matrix μ μ K)) * rMatrixMap A M N := by
    refine Matrix.ext fun ⟨v, l'⟩ ⟨u, l⟩ => ?_
    have h := sum_rMatrix_upper A hg N u l l' v
    simpa [Matrix.mul_apply, rMatrixMap, Fintype.sum_prod_type, one_apply, mul_comm] using h
  have h2 : (rMatrixMap A N M').submatrix Prod.swap Prod.swap * (g ⊗ₖ (1 : Matrix μ μ K)) =
      (g ⊗ₖ (1 : Matrix μ μ K)) * (rMatrixMap A N M).submatrix Prod.swap Prod.swap := by
    refine Matrix.ext fun ⟨v, u'⟩ ⟨l, u⟩ => ?_
    have h := sum_rMatrix_lower A hg N u u' l v
    simpa [Matrix.mul_apply, rMatrixMap, Fintype.sum_prod_type, one_apply, mul_comm] using h
  rw [doubleBraiding, doubleBraiding, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2,
    Matrix.mul_assoc]

section Irreducible

variable {N : ℕ}

/-- The raising coefficient of the `j`-th basis vector of the module of dimension `N`. -/
abbrev raiseCoeff (A : Kˣ) (N j : ℕ) : K := qNat (A ^ 2) j * qNat (A ^ 2) (N - j)

omit [DecidableEq ι] in
theorem raise_irreducible_mulVec (F : ℕ → K) (j : Fin N) :
    ((irreducible A N).raise *ᵥ fun y : Fin N => F y) j =
      if (j : ℕ) + 1 < N then raiseCoeff A N (j + 1) * F (j + 1) else 0 :=
  sum_raise_irreducible_mul A F j

theorem raiseCoeff_ne_zero (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {j : ℕ} (h0 : j ≠ 0)
    (hj : j < N) : raiseCoeff A N j ≠ 0 :=
  mul_ne_zero (qNat_sq_ne_zero hA h0) (qNat_sq_ne_zero hA (by omega))

/-- The raising operator of a tensor product with an irreducible module, in coordinates. -/
theorem raise_tensor_irreducible_mulVec (M : WeightModule K ι) (v : ι × Fin N → K) (x : ι)
    (j : Fin N) :
    ((M.tensor A (irreducible A N)).raise *ᵥ v) (x, j) =
      (M.raise *ᵥ fun y => v (y, j)) x + ((A ^ (-2 * M.wt x) : Kˣ) : K) *
        (if h : (j : ℕ) + 1 < N then raiseCoeff A N (j + 1) * v (x, ⟨j + 1, h⟩) else 0) := by
  have h := raise_irreducible_mulVec (A := A) (fun t => if h : t < N then v (x, ⟨t, h⟩) else 0) j
  simp only [Fin.is_lt, dite_true, Fin.eta] at h
  have h' : (∑ b, (irreducible A N).raise j b * v (x, b)) =
      if h : (j : ℕ) + 1 < N then raiseCoeff A N (j + 1) * v (x, ⟨j + 1, h⟩) else 0 := by
    refine h.trans ?_
    split_ifs <;> rfl
  rw [← h', Finset.mul_sum]
  simp [Matrix.mulVec, dotProduct, tensor, weightPow, Fintype.sum_prod_type, add_mul,
    Finset.sum_add_distrib, one_apply, diagonal_apply, mul_assoc]

variable (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {M : WeightModule K ι} {μ : ℤ}
  {v : ι × Fin (N + 1) → K} (hv : v ∈ (M.tensor A (irreducible A (N + 1))).highest μ)

include hv in
/-- The step from one component of a highest weight vector to the next. -/
theorem raise_component_of_mem_highest (x : ι) (j : Fin (N + 1)) :
    (M.raise *ᵥ fun y => v (y, j)) x + ((A ^ (-2 * M.wt x) : Kˣ) : K) *
      (if h : (j : ℕ) + 1 < N + 1 then raiseCoeff A (N + 1) (j + 1) * v (x, ⟨j + 1, h⟩)
        else 0) = 0 := by
  rw [← raise_tensor_irreducible_mulVec, ((mem_highest _).1 hv).2]
  rfl

include hA hv in
/-- A highest weight vector of such a product is determined by its top component. -/
theorem eq_zero_of_top_component_eq_zero (h0 : ∀ x, v (x, 0) = 0) : v = 0 := by
  suffices ∀ (j : ℕ) (hj : j < N + 1) (x : ι), v (x, ⟨j, hj⟩) = 0 from
    funext fun y => this y.2 y.2.isLt y.1
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj x
    have h := raise_component_of_mem_highest hv x ⟨j, by omega⟩
    simp only [ih, dif_pos hj, ← Pi.zero_def, mulVec_zero,
      Pi.zero_apply, zero_add, mul_eq_zero, Units.ne_zero, false_or,
      raiseCoeff_ne_zero hA (Nat.succ_ne_zero j) hj] at h
    exact h

include hv in
/-- The top component of a highest weight vector is killed by `E ^ (N + 1)`. -/
theorem raise_pow_top_component_eq_zero :
    (M.raise ^ (N + 1)) *ᵥ (fun x => v (x, 0)) = 0 := by
  have hstep : ∀ (j : ℕ) (hj : j < N + 1), ∃ c : K,
      (M.raise ^ j) *ᵥ (fun x => v (x, 0)) = c • fun x => v (x, ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨1, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ := ih (by omega)
      refine ⟨c * -(((A ^ (-2 * (μ - ((irreducible A (N + 1)).wt ⟨j + 1, hj⟩))) : Kˣ) : K) *
        raiseCoeff A (N + 1) (j + 1)), ?_⟩
      rw [pow_succ', ← mulVec_mulVec, hc, mulVec_smul, mul_smul]
      congr 1
      funext x
      have h := raise_component_of_mem_highest hv x ⟨j, by omega⟩
      rw [dif_pos (show j + 1 < N + 1 from hj)] at h
      by_cases hx : v (x, ⟨j + 1, hj⟩) = 0
      · simp only [hx, mul_zero, add_zero] at h
        simp [hx, h]
      have hwt : M.wt x = μ - (irreducible A (N + 1)).wt ⟨j + 1, hj⟩ := by
        have := not_imp_comm.1 (hv.1 (x, ⟨j + 1, hj⟩)) hx
        simp only [tensor] at this
        omega
      rw [Pi.smul_apply, smul_eq_mul, ← hwt]
      linear_combination h
  obtain ⟨c, hc⟩ := hstep N (by omega)
  rw [pow_succ', ← mulVec_mulVec, hc, mulVec_smul]
  funext x
  have h := raise_component_of_mem_highest hv x ⟨N, by omega⟩
  rw [dif_neg (show ¬ N + 1 < N + 1 by omega), mul_zero, add_zero] at h
  simp [h]

end Irreducible

section TwoIrreducibles

variable {a b i : ℕ} (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {v : Fin (a + 1) × Fin (b + 1) → K}

/-- In a product of irreducible modules the two extreme components of a highest weight vector
differ by a sign, a power of `A` and the raising coefficients. -/
theorem highest_tensor_extreme {μ : ℤ}
    (hv : v ∈ ((irreducible A (a + 1)).tensor A (irreducible A (b + 1))).highest μ)
    (hia : i ≤ a) (hib : i ≤ b) :
    v (0, ⟨i, by omega⟩) * ∏ t ∈ range i, raiseCoeff A (b + 1) (t + 1) =
      (-1) ^ i * ((A ^ (2 * (i : ℤ) * ((a : ℤ) + 1 - i)) : Kˣ) : K) *
        (∏ t ∈ range i, raiseCoeff A (a + 1) (t + 1)) * v (⟨i, by omega⟩, 0) := by
  suffices ∀ (j r : ℕ) (hj : j + r = i),
      v (⟨r, by omega⟩, ⟨j, by omega⟩) * ∏ t ∈ range j, raiseCoeff A (b + 1) (t + 1) =
        (-1) ^ j * ((A ^ (2 * (j : ℤ) * ((a : ℤ) + 1 - 2 * i + j)) : Kˣ) : K) *
          (∏ t ∈ range j, raiseCoeff A (a + 1) (i - t)) * v (⟨i, by omega⟩, 0) by
    have h := this i 0 (add_zero i)
    rw [← prod_range_reflect (fun t => raiseCoeff A (a + 1) (i - t)) i] at h
    rw [show (a : ℤ) + 1 - 2 * i + i = (a : ℤ) + 1 - i by ring] at h
    have hrefl : ∏ t ∈ range i, raiseCoeff A (a + 1) (i - (i - 1 - t)) =
        ∏ t ∈ range i, raiseCoeff A (a + 1) (t + 1) :=
      prod_congr rfl fun t ht => congrArg _ (by have := mem_range.1 ht; omega)
    rw [hrefl] at h
    exact h
  intro j
  induction j with
  | zero =>
    intro r hj
    obtain rfl : r = i := by omega
    simp
  | succ j ih =>
    intro r hj
    have h := raise_component_of_mem_highest hv ⟨r, by omega⟩ ⟨j, by omega⟩
    have hm := raise_irreducible_mulVec (A := A)
      (fun t => if h : t < a + 1 then v (⟨t, h⟩, ⟨j, by omega⟩) else 0)
      (⟨r, by omega⟩ : Fin (a + 1))
    simp only [Fin.is_lt, dite_true, Fin.eta] at hm
    rw [hm, if_pos (show r + 1 < a + 1 by omega), dif_pos (show r + 1 < a + 1 by omega),
      dif_pos (show j + 1 < b + 1 by omega)] at h
    have hih := ih (r + 1) (by omega)
    rw [prod_range_succ, prod_range_succ, show i - j = r + 1 by omega]
    have hexp : ((A ^ (2 * ((j + 1 : ℕ) : ℤ) * ((a : ℤ) + 1 - 2 * i + (j + 1 : ℕ))) : Kˣ) : K) =
        ((A ^ (2 * (irreducible A (a + 1)).wt ⟨r, by omega⟩) : Kˣ) : K) *
          ((A ^ (2 * (j : ℤ) * ((a : ℤ) + 1 - 2 * i + j)) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      simp only [irreducible]
      rw [← hj]
      push_cast
      ring
    have hinv : ((A ^ (2 * (irreducible A (a + 1)).wt ⟨r, by omega⟩) : Kˣ) : K) *
        ((A ^ (-2 * (irreducible A (a + 1)).wt ⟨r, by omega⟩) : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_mul, add_neg_cancel, zpow_zero, Units.val_one]
    rw [hexp, pow_succ]
    set W := ((A ^ (2 * (irreducible A (a + 1)).wt ⟨r, by omega⟩) : Kˣ) : K)
    set W' := ((A ^ (-2 * (irreducible A (a + 1)).wt ⟨r, by omega⟩) : Kˣ) : K)
    linear_combination (W * ∏ t ∈ range j, raiseCoeff A (b + 1) (t + 1)) * h
      - (v (⟨r, by omega⟩, ⟨j + 1, by omega⟩) * raiseCoeff A (b + 1) (j + 1) *
          ∏ t ∈ range j, raiseCoeff A (b + 1) (t + 1)) * hinv
      - (W * raiseCoeff A (a + 1) (r + 1)) * hih

include hA

/-- A highest weight vector of a product of irreducible modules with top component a basis
vector. -/
theorem exists_mem_highest_tensor (hia : i ≤ a) (hib : i ≤ b) :
    ∃ z ∈ ((irreducible A (a + 1)).tensor A (irreducible A (b + 1))).highest
        ((a : ℤ) + b - 2 * i),
      ∀ y : Fin (a + 1), z (y, 0) = if (y : ℕ) = i then 1 else 0 := by
  let c : ℕ → K := fun j => (-1) ^ j *
    ((A ^ (2 * (j : ℤ) * ((a : ℤ) + 1 - 2 * i + j)) : Kˣ) : K) *
    (∏ t ∈ range j, raiseCoeff A (a + 1) (i - t)) *
      (∏ t ∈ range j, raiseCoeff A (b + 1) (t + 1))⁻¹
  let z : Fin (a + 1) × Fin (b + 1) → K := fun y =>
    if (y.1 : ℕ) + y.2 = i then c y.2 else 0
  refine ⟨z, (mem_highest _).2 ⟨fun y hy => ?_, ?_⟩, fun y => by simp [z, c]⟩
  · refine if_neg fun h => hy ?_
    simp only [tensor, irreducible]
    push_cast
    omega
  funext ⟨r, j⟩
  have hm : ((irreducible A (a + 1)).raise *ᵥ fun y : Fin (a + 1) => z (y, j)) r = _ :=
    raise_irreducible_mulVec (fun t : ℕ => if t + (j : ℕ) = i then c j else 0) r
  rw [raise_tensor_irreducible_mulVec, hm]
  simp only [z, Pi.zero_apply]
  have hr := r.isLt
  have hjl := j.isLt
  by_cases hrj : (r : ℕ) + j + 1 = i
  swap
  · rw [if_neg (show ¬ (r : ℕ) + 1 + j = i by omega), mul_zero, ite_self, zero_add]
    split_ifs with h h'
    · omega
    all_goals simp
  rw [if_pos (show (r : ℕ) + 1 < a + 1 by omega), if_pos (show (r : ℕ) + 1 + j = i by omega),
    dif_pos (show (j : ℕ) + 1 < b + 1 by omega),
    if_pos (show (r : ℕ) + ((j : ℕ) + 1) = i by omega)]
  have hne : raiseCoeff A (b + 1) ((j : ℕ) + 1) ≠ 0 :=
    raiseCoeff_ne_zero hA (Nat.succ_ne_zero _) (by omega)
  have hexp : ((A ^ (2 * (((j : ℕ) + 1 : ℕ) : ℤ) *
      ((a : ℤ) + 1 - 2 * i + ((j : ℕ) + 1 : ℕ))) : Kˣ) : K) =
      ((A ^ (-2 * (irreducible A (a + 1)).wt r) : Kˣ) : K)⁻¹ *
        ((A ^ (2 * ((j : ℕ) : ℤ) * ((a : ℤ) + 1 - 2 * i + (j : ℕ))) : Kˣ) : K) := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg, ← zpow_add]
    congr 2
    simp only [irreducible, ← hrj]
    push_cast
    ring
  simp only [c, prod_range_succ, pow_succ, hexp, show i - (j : ℕ) = (r : ℕ) + 1 by omega]
  generalize raiseCoeff A (b + 1) ((j : ℕ) + 1) = rb at hne ⊢
  simp only [mul_inv]
  field_simp
  ring

/-- The double braiding is scalar on the highest weight vectors of a product of two irreducible
modules. -/
theorem doubleBraiding_irreducible_highest {μ : ℤ} (hμ : μ = (a : ℤ) + b - 2 * i)
    (hia : i ≤ a) (hib : i ≤ b) {z : Fin (a + 1) × Fin (b + 1) → K}
    (hz : z ∈ ((irreducible A (a + 1)).tensor A (irreducible A (b + 1))).highest μ) :
    doubleBraiding A (irreducible A (a + 1)) (irreducible A (b + 1)) *ᵥ z =
      ((A ^ (μ * (μ + 2) - a * ((a : ℤ) + 2) - b * ((b : ℤ) + 2)) : Kˣ) : K) • z := by
  set L := irreducible A (a + 1)
  set V := irreducible A (b + 1)
  set E := μ * (μ + 2) - (a : ℤ) * ((a : ℤ) + 2) - b * ((b : ℤ) + 2)
  have hL : L.HasCommutatorRelation A := hasCommutatorRelation_irreducible A (a + 1)
  have hV : V.HasCommutatorRelation A := hasCommutatorRelation_irreducible A (b + 1)
  obtain ⟨hzw, hze⟩ := (mem_highest _).1 hz
  have hd : doubleBraiding A L V *ᵥ z ∈ (L.tensor A V).highest μ := by
    refine (mem_highest _).2 ⟨fun y hy => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h : doubleBraiding A L V y x = 0
      · simp [h]
      · simp [hzw x (preservesWeight_doubleBraiding A L V h ▸ hy)]
    · rw [mulVec_mulVec, ← (commute_doubleBraiding_raise hA hL hV).eq, ← mulVec_mulVec, hze,
        mulVec_zero]
  set z' : Fin (b + 1) × Fin (a + 1) → K := fun y => (rMatrixMap A L V *ᵥ z) y.swap with hz'
  have hz'h : z' ∈ (V.tensor A L).highest μ := by
    refine (mem_highest _).2 ⟨fun y hy => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h : rMatrixMap A L V y.swap x = 0
      · simp [h]
      · refine mul_eq_zero_of_right _ (hzw x fun hx => hy ?_)
        have := wt_eq_of_rMatrix_ne_zero h
        simp only [tensor, Prod.fst_swap, Prod.snd_swap] at this hx ⊢
        omega
    · have h := congrArg (· *ᵥ z) (rMatrixMap_mul_raise hA L hV)
      simp only [← mulVec_mulVec, hze, mulVec_zero] at h
      funext y
      have h' := congrFun h.symm y.swap
      simp only [Matrix.mulVec, dotProduct, submatrix_apply, Prod.swap_swap, Pi.zero_apply] at h'
      simp only [Matrix.mulVec, dotProduct, hz', Pi.zero_apply]
      rw [← h']
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => by simp
  -- the pure components of the two braidings
  have hpure : ∀ (M : WeightModule K (Fin (a + 1))) (N : WeightModule K (Fin (b + 1)))
      (y : Fin (a + 1)) (x : Fin (a + 1) × Fin (b + 1)),
      N = irreducible A (b + 1) → rMatrix A M N x.1 x.2 y 0 =
        if x = (y, 0) then ((A ^ (M.wt y * N.wt 0) : Kˣ) : K) else 0 := by
    rintro M _ y x rfl
    rw [rMatrix_eq_lower A M _ x.1 y x.2 0 (k := 0) (by
      simp only [irreducible, Fin.val_zero]; omega), pow_zero, pow_zero, braidingCoeff_zero]
    split_ifs with h
    · subst h; simp
    · rcases ne_or_eq y x.1 with h1 | h1
      · simp [one_apply_ne h1]
      · have h2 : (0 : Fin (b + 1)) ≠ x.2 := fun h2 => h (by rw [h1, h2])
        simp [one_apply_ne h2]
  have hfirst : z' (0, ⟨i, by omega⟩) =
      ((A ^ ((μ - b) * b) : Kˣ) : K) * z (⟨i, by omega⟩, 0) := by
    simp only [hz', Prod.swap_prod_mk, Matrix.mulVec, dotProduct, rMatrixMap, of_apply,
      hpure L V _ _ rfl, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
    congr 3
    simp only [L, V, irreducible, Fin.val_zero, hμ]
    push_cast
    ring
  have hsecond : (doubleBraiding A L V *ᵥ z) (0, ⟨i, by omega⟩) =
      ((A ^ ((μ - a) * a) : Kˣ) : K) * z' (⟨i, by omega⟩, 0) := by
    rw [doubleBraiding, ← mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, submatrix_apply, Prod.swap_prod_mk]
    rw [Finset.sum_eq_single ((0 : Fin (a + 1)), (⟨i, by omega⟩ : Fin (b + 1))) ?_ (by simp)]
    · simp only [rMatrixMap, of_apply, Prod.swap_prod_mk]
      rw [rMatrix_eq_lower A V L _ _ 0 0 (k := 0) (by omega), pow_zero, pow_zero,
        braidingCoeff_zero, one_apply_eq, one_apply_eq, one_mul, one_mul]
      congr 3
      simp only [L, V, irreducible, Fin.val_zero, hμ]
      push_cast
      ring_nf
    · rintro ⟨u', l'⟩ _ hne
      simp only [rMatrixMap, of_apply, Prod.swap_prod_mk]
      rw [rMatrix_eq_lower A V L _ _ u' 0 (k := 0) (by
        simp only [L, irreducible, Fin.val_zero]; omega), pow_zero, pow_zero, braidingCoeff_zero]
      rcases ne_or_eq (0 : Fin (a + 1)) u' with h | h
      · simp [one_apply_ne h]
      · have h2 : (⟨i, by omega⟩ : Fin (b + 1)) ≠ l' := fun h2 => hne (by rw [← h, ← h2])
        simp [one_apply_ne h2]
  have r1 := highest_tensor_extreme hz hia hib
  have r2 := highest_tensor_extreme hz'h hib hia
  set Qa := ∏ t ∈ range i, raiseCoeff A (a + 1) (t + 1)
  set Qb := ∏ t ∈ range i, raiseCoeff A (b + 1) (t + 1)
  have hQb : Qb ≠ 0 := prod_ne_zero_iff.2 fun t ht =>
    raiseCoeff_ne_zero hA (Nat.succ_ne_zero t) (by have := mem_range.1 ht; omega)
  have hQa : Qa ≠ 0 := prod_ne_zero_iff.2 fun t ht =>
    raiseCoeff_ne_zero hA (Nat.succ_ne_zero t) (by have := mem_range.1 ht; omega)
  have hkey : (doubleBraiding A L V *ᵥ z - ((A ^ E : Kˣ) : K) • z) (0, ⟨i, by omega⟩) = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsecond, sub_eq_zero]
    have hexp : ((A ^ E : Kˣ) : K) *
        (((A ^ (2 * (i : ℤ) * ((b : ℤ) + 1 - i)) : Kˣ) : K) *
          ((A ^ (2 * (i : ℤ) * ((a : ℤ) + 1 - i)) : Kˣ) : K)) =
        ((A ^ ((μ - a) * a) : Kˣ) : K) * ((A ^ ((μ - b) * b) : Kˣ) : K) := by
      simp only [← Units.val_mul, ← zpow_add, E, hμ]
      congr 2
      ring
    rw [hfirst] at r2
    refine mul_left_cancel₀ (mul_ne_zero hQb (pow_ne_zero i (neg_ne_zero.2 (one_ne_zero (α := K)))))
      (mul_left_cancel₀ (Units.ne_zero (A ^ (2 * (i : ℤ) * ((b : ℤ) + 1 - i)))) ?_)
    have hs : ((-1 : K) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((A ^ ((μ - a) * a) : Kˣ) : K)) * r2
      - (((A ^ E : Kˣ) : K) * ((A ^ (2 * (i : ℤ) * ((b : ℤ) + 1 - i)) : Kˣ) : K) * (-1) ^ i) * r1
      - (Qa * z (⟨i, by omega⟩, 0)) * hexp
      - (((A ^ E : Kˣ) : K) * ((A ^ (2 * (i : ℤ) * ((b : ℤ) + 1 - i)) : Kˣ) : K) *
          ((A ^ (2 * (i : ℤ) * ((a : ℤ) + 1 - i)) : Kˣ) : K) * Qa * z (⟨i, by omega⟩, 0)) * hs
  have hdiff := sub_mem hd (Submodule.smul_mem _ ((A ^ E : Kˣ) : K) hz)
  have r3 := highest_tensor_extreme hdiff hia hib
  rw [hkey, zero_mul, eq_comm, mul_eq_zero] at r3
  have hne : (-1 : K) ^ i * ((A ^ (2 * (i : ℤ) * ((a : ℤ) + 1 - i)) : Kˣ) : K) * Qa ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Units.ne_zero _)) hQa
  refine sub_eq_zero.1 (eq_zero_of_top_component_eq_zero hA hdiff fun x => ?_)
  by_cases hx : (x : ℕ) = i
  · rw [show x = (⟨i, by omega⟩ : Fin (a + 1)) from Fin.ext hx]
    exact r3.resolve_left hne
  · refine hdiff.1 (x, 0) fun hw => hx ?_
    simp only [L, V, tensor, irreducible, Fin.val_zero, hμ] at hw
    push_cast at hw
    omega

/-- Every highest weight vector of `M ⊗ V` comes from products of irreducible modules with `V`. -/
theorem exists_lift_of_mem_highest_tensor {M : WeightModule K ι}
    (hM : M.HasCommutatorRelation A) {μ : ℤ} {v : ι × Fin (b + 1) → K}
    (hv : v ∈ (M.tensor A (irreducible A (b + 1))).highest μ) :
    v ∈ Submodule.span K {w | ∃ (m i : ℕ) (h : ι → K) (g : Matrix ι (Fin (m + 1)) K)
      (z : Fin (m + 1) × Fin (b + 1) → K), h ∈ M.highest m ∧ i ≤ m ∧ i ≤ b ∧
      (m : ℤ) + b - 2 * i = μ ∧ IsHom (irreducible A (m + 1)) M g ∧
      (∀ j : Fin (m + 1), (fun x => g x j) = (M.lower ^ (j : ℕ)) *ᵥ h) ∧
      z ∈ ((irreducible A (m + 1)).tensor A (irreducible A (b + 1))).highest μ ∧
      w = (g ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) *ᵥ z} := by
  set S := Submodule.span K {w : ι × Fin (b + 1) → K | ∃ (m i : ℕ) (h : ι → K)
    (g : Matrix ι (Fin (m + 1)) K) (z : Fin (m + 1) × Fin (b + 1) → K), h ∈ M.highest m ∧ i ≤ m ∧
      i ≤ b ∧ (m : ℤ) + b - 2 * i = μ ∧ IsHom (irreducible A (m + 1)) M g ∧
      (∀ j : Fin (m + 1), (fun x => g x j) = (M.lower ^ (j : ℕ)) *ᵥ h) ∧
      z ∈ ((irreducible A (m + 1)).tensor A (irreducible A (b + 1))).highest μ ∧
      w = (g ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) *ᵥ z}
  have hS : S ≤ (M.tensor A (irreducible A (b + 1))).highest μ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, i, h, g, z, -, -, -, -, hg, -, hz, rfl⟩
    refine (mem_highest _).2 ⟨fun y hy => ?_, ?_⟩
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hgx : (g ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) y x = 0
      · exact mul_eq_zero_of_left hgx _
      · simp [hz.1 x ((hg.tensorRight (irreducible A (b + 1))).1 y x hgx ▸ hy)]
    · rw [mulVec_mulVec, ← (hg.tensorRight (irreducible A (b + 1))).2.1, ← mulVec_mulVec,
        ((mem_highest _).1 hz).2, mulVec_zero]
  let P : (ι × Fin (b + 1) → K) →ₗ[K] (ι → K) :=
    LinearMap.funLeft K K fun x : ι => (x, (0 : Fin (b + 1)))
  have htop : (fun x => v (x, 0)) ∈ S.map P := by
    have hx : (fun x => v (x, 0)) ∈ M.weightVectors (μ - b) := fun x hx => hv.1 (x, 0) fun h =>
        hx (by
      simp only [tensor, irreducible, Fin.val_zero] at h
      push_cast at h
      omega)
    refine (iSup_le fun j => ?_ : M.loweredBelow (μ - b) (b + 1) ≤ _)
      (mem_loweredBelow_of_raise_pow_eq_zero hA hM hx (raise_pow_top_component_eq_zero hv))
    rintro _ ⟨h, hh, rfl⟩
    rw [mulVecLin_apply]
    rcases lt_or_ge (μ - b + 2 * ((j : ℕ) : ℤ)) ((j : ℕ) : ℤ) with hlt | hge
    · rw [lower_pow_highest_eq_zero hA hM hh hlt]
      exact zero_mem _
    obtain ⟨m, hm⟩ : ∃ m : ℕ, μ - b + 2 * ((j : ℕ) : ℤ) = m := ⟨_, (Int.toNat_of_nonneg (by
        omega)).symm⟩
    rw [hm] at hh hge
    obtain ⟨g, hg, hgc⟩ := exists_isHom_irreducible hA hM hh
    have hjb : (j : ℕ) ≤ b := by omega
    obtain ⟨z, hz, hz0⟩ := exists_mem_highest_tensor hA (a := m) (b := b) (i := j)
      (by omega) hjb
    rw [show (m : ℤ) + b - 2 * ((j : ℕ) : ℤ) = μ by omega] at hz
    refine ⟨_, Submodule.subset_span ⟨m, j, h, g, z, hh, by omega, hjb, by omega, hg, hgc, hz,
      rfl⟩, ?_⟩
    funext x
    have hsum : ((g ⊗ₖ (1 : Matrix (Fin (b + 1)) (Fin (b + 1)) K)) *ᵥ z) (x, 0) =
        ∑ y : Fin (m + 1), g x y * z (y, 0) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
    simp only [P, LinearMap.funLeft_apply]
    rw [hsum, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (m + 1)) (fun y _ hy => by
      rw [hz0, if_neg fun h => hy (Fin.ext h), mul_zero]) (by simp), hz0, if_pos rfl, mul_one]
    exact congrFun (hgc ⟨j, by omega⟩) x
  obtain ⟨s, hs, hsv⟩ := htop
  have : v = s := sub_eq_zero.1 <|
    eq_zero_of_top_component_eq_zero hA (sub_mem hv (hS hs)) fun x => by
      rw [Pi.sub_apply, sub_eq_zero]
      exact (congrFun hsv x).symm
  rw [this]
  exact hs

end TwoIrreducibles

end Canon.QHolonomicity.WeightModule

end
