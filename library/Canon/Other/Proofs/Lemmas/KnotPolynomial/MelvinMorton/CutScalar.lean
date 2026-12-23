import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Intertwining

/-!
# A braid cut at one strand acts by a scalar

On the tensor power of a weight module a two-site map that commutes with the lowering operator of
the square commutes, at every pair of neighbouring sites, with that of the power. Closing all
positions but the first with the weights `(-A²) ^ (-wt)` turns a map that commutes with the lowering
operator of the power into one that commutes with the lowering operator of a factor: for an
irreducible module the weighted trace is the quantum dimension times any entry of the cut.

## Main results

* `Canon.QHolonomicity.WeightModule.commute_localMatrix`
* `Canon.QHolonomicity.WeightModule.sum_eq_circleTrace_mul_cutEntry`
-/

open Matrix
open scoped Kronecker

namespace Canon.QHolonomicity

variable {K : Type*} [Field K] {ι κ ρ : Type*}

/-- A matrix that joins only basis vectors of equal weight. -/
def PreservesWeight (wt : ι → ℤ) (X : Matrix ι ι K) : Prop :=
  ∀ ⦃i j⦄, X i j ≠ 0 → wt i = wt j

/-- The identity keeps the weight. -/
theorem PreservesWeight.one [DecidableEq ι] (wt : ι → ℤ) :
    PreservesWeight (K := K) wt (1 : Matrix ι ι K) := fun _ _ h =>
  congrArg wt (by_contra fun hij => h (one_apply_ne hij))

/-- A product of maps that keep the weight keeps it. -/
theorem PreservesWeight.mul [Fintype ι] {wt : ι → ℤ} {X Y : Matrix ι ι K}
    (hX : PreservesWeight wt X) (hY : PreservesWeight wt Y) : PreservesWeight wt (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hX (left_ne_zero_of_mul hl)).trans (hY (right_ne_zero_of_mul hl))

/-- The trace over the second factor with weights. -/
def partialTrace [Fintype ρ] (w : ρ → K) (X : Matrix (ι × ρ) (ι × ρ) K) : Matrix ι ι K :=
  of fun a b => ∑ r, w r * X (a, r) (b, r)

/-- A map that commutes with a twisted coproduct has a partial trace that commutes with its first
term. -/
theorem commute_partialTrace [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    {F : Matrix ι ι K} {G : Matrix ρ ρ K} {k : ι → K} {c : ρ → K}
    {X : Matrix (ι × ρ) (ι × ρ) K} (hX : Commute X (F ⊗ₖ 1 + diagonal k ⊗ₖ G))
    (hc : ∀ a b r s, G r s ≠ 0 → X (a, s) (b, r) ≠ 0 → c s * k b = c r * k a) :
    Commute (partialTrace c X) F := by
  refine Matrix.ext fun a b => ?_
  let T₁ : Matrix (ι × ρ) (ι × ρ) K := F ⊗ₖ (1 : Matrix ρ ρ K)
  let T₂ : Matrix (ι × ρ) (ι × ρ) K := diagonal k ⊗ₖ G
  have h : ∀ r, (X * T₁) (a, r) (b, r) + (X * T₂) (a, r) (b, r) =
      (T₁ * X) (a, r) (b, r) + (T₂ * X) (a, r) (b, r) := fun r => by
    rw [← Matrix.add_apply, ← Matrix.add_apply, ← mul_add, ← add_mul, hX.eq]
  have hG : ∑ r, c r * (X * T₂) (a, r) (b, r) = ∑ r, c r * (T₂ * X) (a, r) (b, r) := by
    simp only [T₂, Matrix.mul_apply, kroneckerMap_apply, diagonal_apply, Fintype.sum_prod_type,
      ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun r _ => congrArg (c r * ·) Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : G r s = 0
    · simp [hrs]
    by_cases hXrs : X (a, s) (b, r) = 0
    · simp [hXrs, mul_comm]
    have hc' := hc a b r s hrs hXrs
    linear_combination G r s * X (a, s) (b, r) * hc'
  have hl : ∑ r, c r * (X * T₁) (a, r) (b, r) =
      (partialTrace c X * F) a b := by
    simp only [T₁, partialTrace, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply,
      one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
  have hr : ∑ r, c r * (T₁ * X) (a, r) (b, r) =
      (F * partialTrace c X) a b := by
    simp only [T₁, partialTrace, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply,
      one_apply, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
  have key := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) => congrArg (c r * ·) (h r)
  simp only [mul_add, Finset.sum_add_distrib] at key
  rw [hl, hr, hG] at key
  exact add_right_cancel key

namespace WeightModule

variable (A : Kˣ)

/-- The trivial module on one point. -/
def unit : WeightModule K (Fin 0 → ι) := ⟨0, 0, 0, by simp, by simp⟩

/-- The tensor powers of a module, on the labels of the positions: the first position is the right
factor, as for downward strands counted from the left of the page. -/
def power [DecidableEq ι] (M : WeightModule K ι) : (n : ℕ) → WeightModule K (Fin n → ι)
  | 0 => unit
  | n + 1 => ((power M n).tensor A M).reindex
      ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ι))

variable [Fintype ι] [DecidableEq ι] (M : WeightModule K ι)

omit [Fintype ι] in
/-- The weight on a power is the sum of the weights. -/
theorem wt_power : ∀ {n : ℕ} (w : Fin n → ι), (M.power A n).wt w = ∑ i, M.wt (w i)
  | 0, w => by simp [power, unit]
  | n + 1, w => by
    show (M.power A n).wt (Fin.tail w) + M.wt (w 0) = _
    rw [wt_power, Fin.sum_univ_succ, add_comm]
    rfl

omit [Fintype ι] in
/-- The lowering operator of a power, with the first position split off. -/
theorem lower_power_succ (n : ℕ) : (M.power A (n + 1)).lower =
    (M.lower ⊗ₖ 1 + M.weightPow A 2 ⊗ₖ (M.power A n).lower).submatrix
      (Fin.consEquiv fun _ => ι).symm (Fin.consEquiv fun _ => ι).symm := by
  ext w' w
  obtain ⟨⟨a', x'⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w'
  obtain ⟨⟨a, x⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w
  simp [power, reindex, tensor, add_comm, mul_comm]

/-- The first two positions and the others. -/
def consTwo (n : ℕ) : (ι × ι) × (Fin n → ι) ≃ (Fin (n + 2) → ι) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl ι).prodCongr (Fin.consEquiv fun _ => ι)).trans (Fin.consEquiv fun _ => ι))

omit [Fintype ι] in
/-- The lowering operator of a power, with the first two positions split off. -/
theorem lower_power_two (n : ℕ) : (M.power A (n + 2)).lower =
    ((M.pairModule A).lower ⊗ₖ 1 + (M.pairModule A).weightPow A 2 ⊗ₖ
      (M.power A n).lower).submatrix (consTwo n).symm (consTwo n).symm := by
  ext w' w
  obtain ⟨⟨⟨a', b'⟩, x'⟩, rfl⟩ := (consTwo n).surjective w'
  obtain ⟨⟨⟨a, b⟩, x⟩, rfl⟩ := (consTwo n).surjective w
  rw [lower_power_succ, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  simp only [consTwo, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Matrix.add_apply, kroneckerMap_apply,
    lower_power_succ A M n, Matrix.submatrix_apply, weightPow, diagonal_apply, one_apply,
    Equiv.apply_eq_iff_eq]
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hx : x' = x <;>
    simp [ha, hb, hx, pairModule, reindex, tensor, weightPow, mul_add, zpow_add] <;> ring

variable {A M}

/-- A two-site map at the sites `i` and `i + 1`. -/
def localMatrix (B : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (i : Fin n) :
    Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K :=
  of fun w' w => if ∀ j, j ≠ i.castSucc → j ≠ i.succ → w' j = w j then
    B (w' i.castSucc, w' i.succ) (w i.castSucc, w i.succ) else 0

omit [Fintype ι] in
/-- A two-site map at the first two sites is a Kronecker product. -/
theorem localMatrix_zero (B : Matrix (ι × ι) (ι × ι) K) (n : ℕ) :
    localMatrix B (0 : Fin (n + 1)) =
      (B ⊗ₖ 1).submatrix (consTwo n).symm (consTwo n).symm := by
  ext w' w
  obtain ⟨⟨⟨a', b'⟩, x'⟩, rfl⟩ := (consTwo n).surjective w'
  obtain ⟨⟨⟨a, b⟩, x⟩, rfl⟩ := (consTwo n).surjective w
  simp [localMatrix, consTwo, one_apply, Fin.forall_fin_succ, funext_iff, Fin.succ_succ_ne_one]

omit [Fintype ι] in
/-- A two-site map further along is one on the remaining sites. -/
theorem localMatrix_succ (B : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (i : Fin n) :
    localMatrix B i.succ = ((1 : Matrix ι ι K) ⊗ₖ localMatrix B i).submatrix
      (Fin.consEquiv fun _ => ι).symm (Fin.consEquiv fun _ => ι).symm := by
  ext w' w
  obtain ⟨⟨a', x'⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w'
  obtain ⟨⟨a, x⟩, rfl⟩ := (Fin.consEquiv fun _ => ι).surjective w
  by_cases ha : a' = a <;>
    simp [localMatrix, one_apply, Fin.forall_fin_succ, ha, (Fin.succ_ne_zero _).symm]

omit [Fintype ι] in
/-- A two-site map that keeps the weight of the square keeps that of the power. -/
theorem preservesWeight_localMatrix {B : Matrix (ι × ι) (ι × ι) K}
    (hB : PreservesWeight (M.pairModule A).wt B) {n : ℕ} (i : Fin n) :
    PreservesWeight (M.power A (n + 1)).wt (localMatrix B i) := by
  intro w' w h
  simp only [localMatrix, Matrix.of_apply] at h
  split_ifs at h with hw
  · have h2 := hB h
    simp only [pairModule, reindex, tensor, Function.comp_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h2
    rw [wt_power, wt_power, ← Finset.sum_erase_add _ _ (Finset.mem_univ i.castSucc),
      ← Finset.sum_erase_add _ (fun j => M.wt (w j)) (Finset.mem_univ i.castSucc),
      ← Finset.sum_erase_add (Finset.univ.erase i.castSucc) _
        (Finset.mem_erase.2 ⟨(Fin.castSucc_lt_succ (i := i)).ne', Finset.mem_univ _⟩),
      ← Finset.sum_erase_add (Finset.univ.erase i.castSucc) (fun j => M.wt (w j))
        (Finset.mem_erase.2 ⟨(Fin.castSucc_lt_succ (i := i)).ne', Finset.mem_univ _⟩)]
    have hs : ∀ j ∈ (Finset.univ.erase i.castSucc).erase i.succ, M.wt (w' j) = M.wt (w j) := by
      intro j hj
      simp only [Finset.mem_erase] at hj
      rw [hw j hj.2.1 hj.1]
    rw [Finset.sum_congr rfl hs]
    linarith
  · exact absurd rfl h

/-- A map that keeps the weight commutes with the powers of the weight operator. -/
theorem commute_weightPow {N : WeightModule K κ} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ K}
    (hX : PreservesWeight N.wt X) (k : ℤ) : Commute X (N.weightPow A k) := by
  refine Matrix.ext fun i j => ?_
  rw [weightPow, mul_diagonal, diagonal_mul]
  by_cases h : X i j = 0
  · simp [h]
  · rw [hX h, mul_comm]

/-- A two-site map that commutes with the lowering operator of the square commutes, at each pair
of neighbouring sites, with that of the power. -/
theorem commute_localMatrix {B : Matrix (ι × ι) (ι × ι) K}
    (hw : PreservesWeight (M.pairModule A).wt B) (hB : Commute B (M.pairModule A).lower) :
    ∀ {n : ℕ} (i : Fin n), Commute (localMatrix B i) (M.power A (n + 1)).lower
  | 0, i => i.elim0
  | n + 1, i => by
    cases i using Fin.cases with
    | zero =>
      rw [localMatrix_zero, lower_power_two, Commute, SemiconjBy, submatrix_mul_equiv,
        submatrix_mul_equiv]
      congr 1
      rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, (commute_weightPow hw 2).eq]
      simp only [hB.eq, one_mul, mul_one]
    | succ i =>
      rw [localMatrix_succ, lower_power_succ, Commute, SemiconjBy, submatrix_mul_equiv,
        submatrix_mul_equiv]
      congr 1
      rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, (commute_localMatrix hw hB i).eq]
      simp only [one_mul, mul_one]

variable (A M) in
/-- The entry at `a` of a map of the power with all positions but the first closed up to the
left of the strands. -/
def cutEntry {n : ℕ} (X : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K) (a : ι) : K :=
  ∑ w : Fin n → ι,
    (((-A ^ 2) ^ (-(M.power A n).wt w) : Kˣ) : K) * X (Fin.cons a w) (Fin.cons a w)

/-- The weighted trace is the sum of the cut entries. -/
theorem sum_eq_sum_cutEntry {n : ℕ} (X : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K) :
    ∑ w, (((-A ^ 2) ^ (-(M.power A (n + 1)).wt w) : Kˣ) : K) * X w w =
      ∑ a, (((-A ^ 2) ^ (-M.wt a) : Kˣ) : K) * M.cutEntry A X a := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cutEntry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, ← neg_add, wt_power, wt_power,
    show (∑ i, M.wt ((Fin.consEquiv fun _ => ι) (a, w) i)) = M.wt a + ∑ i, M.wt (w i) by
      simp [Fin.sum_univ_succ]]
  rfl

/-- A map that keeps the weight and commutes with the lowering operator has equal cut entries at
the two ends of a step of the lowering operator, when the weight tells apart the basis vectors
that it joins at the first position. -/
theorem cutEntry_eq_of_lower_ne_zero {n : ℕ}
    {X : Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K}
    (hM : ∀ x y r, X (Fin.cons x r) (Fin.cons y r) ≠ 0 → M.wt x = M.wt y → x = y)
    (hw : PreservesWeight (M.power A (n + 1)).wt X) (hX : Commute X (M.power A (n + 1)).lower)
    {a b : ι} (hab : M.lower a b ≠ 0) : M.cutEntry A X a = M.cutEntry A X b := by
  set e := (Fin.consEquiv fun _ : Fin (n + 1) => ι)
  set Y := X.submatrix e e
  set N := M.power A n
  have hY : Commute Y
      (M.lower ⊗ₖ 1 + diagonal (fun x => ((A ^ (2 * M.wt x) : Kˣ) : K)) ⊗ₖ N.lower) := by
    have := congrArg (fun Z => Z.submatrix e e) hX.eq
    rw [lower_power_succ, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e] at this
    simp only [Matrix.submatrix_submatrix] at this
    simp only [e, Equiv.symm_comp_self, Matrix.submatrix_id_id] at this
    exact this
  have hwt : ∀ x y r s, Y (x, r) (y, s) ≠ 0 → M.wt x + N.wt r = M.wt y + N.wt s := by
    intro x y r s h
    have h' := hw h
    simp only [e, wt_power, Fin.sum_univ_succ, N] at h' ⊢
    simpa using h'
  have hc : ∀ x y r s, N.lower r s ≠ 0 → Y (x, s) (y, r) ≠ 0 →
      (((-A ^ 2) ^ (-N.wt s) : Kˣ) : K) * ((A ^ (2 * M.wt y) : Kˣ) : K) =
        (((-A ^ 2) ^ (-N.wt r) : Kˣ) : K) * ((A ^ (2 * M.wt x) : Kˣ) : K) := by
    intro x y r s hrs h
    have hr := N.wt_lower r s hrs
    have hy := hwt x y s r h
    rw [show M.wt y = M.wt x + 2 by omega, hr, neg_sub, mul_add, zpow_add, zpow_sub, zpow_neg]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      Units.val_neg, Units.val_pow_eq_pow_val, zpow_ofNat]
    field_simp [A.ne_zero]
    norm_num
  set P := partialTrace (fun r => (((-A ^ 2) ^ (-N.wt r) : Kˣ) : K)) Y
  have hdiag : ∀ x y, x ≠ y → P x y = 0 := by
    intro x y hxy
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra h
    exact hxy (hM x y r (right_ne_zero_of_mul h)
      (add_right_cancel (hwt x y r r (right_ne_zero_of_mul h))))
  have hP : ∀ x, P x x = M.cutEntry A X x := fun x => rfl
  have h := congrFun₂ (commute_partialTrace hY hc).eq a b
  change (P * M.lower) a b = (M.lower * P) a b at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun x _ hx => by
    rw [hdiag a x (Ne.symm hx), zero_mul]) (by simp), Finset.sum_eq_single b (fun x _ hx => by
    rw [hdiag x b hx, mul_zero]) (by simp), hP, hP, mul_comm] at h
  exact mul_left_cancel₀ hab h

omit [Fintype ι] [DecidableEq ι] in
/-- The weight tells the basis vectors of an irreducible module apart. -/
theorem injective_wt_irreducible (A : Kˣ) (N : ℕ) : Function.Injective (irreducible A N).wt :=
  fun a b h => Fin.ext (by simp only [irreducible] at h; omega)

/-- On an irreducible module the cut is a scalar. -/
theorem cutEntry_irreducible {N n : ℕ}
    {X : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) K}
    (hw : PreservesWeight ((irreducible A N).power A (n + 1)).wt X)
    (hX : Commute X ((irreducible A N).power A (n + 1)).lower) (a b : Fin N) :
    (irreducible A N).cutEntry A X a = (irreducible A N).cutEntry A X b := by
  have key : ∀ a : Fin N, (irreducible A N).cutEntry A X a =
      (irreducible A N).cutEntry A X ⟨0, Fin.pos a⟩ := by
    rintro ⟨a, ha⟩
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [cutEntry_eq_of_lower_ne_zero (b := ⟨a, by omega⟩)
          (fun _ _ _ _ h => injective_wt_irreducible A N h) hw hX
        (by simp [irreducible])]
      exact ih _
  rw [key a, key b]

/-- The weighted trace on a power of an irreducible module is the quantum dimension times any
entry of the cut. -/
theorem sum_eq_circleTrace_mul_cutEntry {N n : ℕ}
    {X : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) K}
    (hw : PreservesWeight ((irreducible A N).power A (n + 1)).wt X)
    (hX : Commute X ((irreducible A N).power A (n + 1)).lower) (a₀ : Fin N) :
    ∑ w, (((-A ^ 2) ^ (-((irreducible A N).power A (n + 1)).wt w) : Kˣ) : K) * X w w =
      (irreducible A N).circleTrace A * (irreducible A N).cutEntry A X a₀ := by
  rw [sum_eq_sum_cutEntry, circleTrace, Finset.sum_mul]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
  rw [cutEntry_irreducible hw hX a a₀,
    show (irreducible A N).wt (Fin.revPerm a) = -(irreducible A N).wt a by
      simp only [irreducible, Fin.revPerm_apply, Fin.val_rev]; omega]

/-- A crossing matrix keeps the weight of the square. -/
theorem preservesWeight_crossingMatrix (A : Kˣ) (pos : Bool) (M : WeightModule K ι) :
    PreservesWeight (M.pairModule A).wt (crossingMatrix A pos M) :=
  fun _ _ h => wt_eq_of_crossingMatrix_ne_zero h

/-- A crossing at any two neighbouring strands of one irreducible colour commutes with the lowering
operator of the power. -/
theorem commute_localMatrix_crossingMatrix (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    (N : ℕ) {n : ℕ} (i : Fin n) :
    Commute (localMatrix (crossingMatrix A pos (irreducible A N)) i)
      ((irreducible A N).power A (n + 1)).lower :=
  commute_localMatrix (preservesWeight_crossingMatrix A pos _)
    (commute_crossingMatrix_lower hA pos (hasCommutatorRelation_irreducible A N)) i

end WeightModule

end Canon.QHolonomicity
