/-
The quantum determinants of quantum matrices and of reflection matrices.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Units
import Canon.Lemmas.QuantumMatrix.Basic

/-!
# The two quantum determinants

A matrix `A` with `R₂₁ A₁ R A₂ = A₂ R₂₁ A₁ R` has the quantum determinant `reflectionQDet`, and a
matrix `Y` with `R Y₂ Y₁ = Y₁ Y₂ R` the quantum determinant `qdet`.  If `R (A Y)₂ Y₁ = Y₁ (A Y)₂ R`
also holds, then the product of the two is `qdet (A Y)`.

## Main definitions

* `SharedLemmasB.QuantumDeterminants.IsExchanged q X Y`: the relation `R X₂ Y₁ = Y₁ X₂ R`.
* `SharedLemmasB.QuantumDeterminants.legProduct Y p`: the product of the copies of `Y` on the first
  `p` factors.

## Main results

* `SharedLemmasB.QuantumDeterminants.isExchanged_self_iff`: the relation of a quantum matrix.
* `SharedLemmasB.QuantumDeterminants.reflectionQDet_mul_qdet`: the product of the two determinants.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.BraidedCopies QuantumGroup.QuiverFrobenius

namespace SharedLemmasB.QuantumDeterminants

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N m : ℕ}

/-- The relation `R X₂ Y₁ = Y₁ X₂ R`. -/
def IsExchanged (q : kˣ) (X Y : Matrix (Fin N) (Fin N) B) : Prop :=
  rMat q N * legTwo N X * legOne Y N = legOne Y N * legTwo N X * rMat q N

/-- The relation in the entries. -/
theorem isExchanged_iff (X Y : Matrix (Fin N) (Fin N) B) : IsExchanged q X Y ↔ ∀ a b c d,
    (if a = b then (q : k) else 1) • (X b c * Y a d) +
        (if b < a then (q : k) - ↑q⁻¹ else 0) • (X a c * Y b d) =
      (if c = d then (q : k) else 1) • (Y a d * X b c) +
        (if d < c then (q : k) - ↑q⁻¹ else 0) • (Y a c * X b d) := by
  have h1 : ∀ x y : Fin N × Fin N, glRMatrix q N x y =
      (if y = x then if x.1 = x.2 then (q : k) else 1 else 0) +
        if y = x.swap then if x.2 < x.1 then (q : k) - ↑q⁻¹ else 0 else 0 := fun x y => by
    rw [glRMatrix, Matrix.of_apply, ← ite_and]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Prod.ext h2.symm h3, h2 ▸ h1⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, rfl, rfl⟩
  have hl : ∀ (M : Matrix (Fin N × Fin N) (Fin N × Fin N) B) x y,
      ((rMat q N : Matrix _ _ B) * M) x y = (if x.1 = x.2 then (q : k) else 1) • M x y +
        (if x.2 < x.1 then (q : k) - ↑q⁻¹ else 0) • M x.swap y := fun M x y => by
    simp only [Matrix.mul_apply, Matrix.map_apply, h1, ← Algebra.smul_def, add_smul,
      Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : ∀ (M : Matrix (Fin N × Fin N) (Fin N × Fin N) B) x y,
      (M * (rMat q N : Matrix _ _ B)) x y = (if y.1 = y.2 then (q : k) else 1) • M x y +
        (if y.1 < y.2 then (q : k) - ↑q⁻¹ else 0) • M x y.swap := fun M x y => by
    have hs : ∀ z : Fin N × Fin N, y = z.swap ↔ z = y.swap := fun z =>
      ⟨fun h => h ▸ rfl, fun h => h ▸ rfl⟩
    simp only [Matrix.mul_apply, Matrix.map_apply, h1, ← Algebra.commutes, ← Algebra.smul_def,
      add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, hs, @eq_comm _ y, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl
  have key : ∀ a b c d, ((rMat q N : Matrix _ _ B) * legTwo N X * legOne Y N) (a, b) (d, c) =
      (legOne Y N * legTwo N X * (rMat q N : Matrix _ _ B)) (a, b) (d, c) ↔
        (if a = b then (q : k) else 1) • (X b c * Y a d) +
            (if b < a then (q : k) - ↑q⁻¹ else 0) • (X a c * Y b d) =
          (if c = d then (q : k) else 1) • (Y a d * X b c) +
            (if d < c then (q : k) - ↑q⁻¹ else 0) • (Y a c * X b d) := fun a b c d => by
    rw [Matrix.mul_assoc, hl, hr]
    simp only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, Prod.fst_swap, Prod.snd_swap,
      @eq_comm _ d c]
  exact ⟨fun h a b c d => (key a b c d).1 (congrFun (congrFun h _) _),
    fun h => Matrix.ext fun x y => (key x.1 x.2 y.2 y.1).2 (h _ _ _ _)⟩

/-- With `X = Y` the relation is that of a quantum matrix. -/
theorem isExchanged_self_iff (Y : Matrix (Fin N) (Fin N) B) :
    IsExchanged q Y Y ↔ IsQMatrix q Y := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  rw [isExchanged_iff]
  constructor
  · intro h
    refine ⟨fun i c d hcd => ?_, fun i j c hij => ?_, fun i j c d hij hcd => ?_,
      fun i j c d hij hcd => ?_⟩
    · simpa [hcd.ne, hcd.not_gt] using (h i i c d).symm
    · simpa [hij.ne, hij.not_gt] using h i j c c
    · simpa [hij.ne, hij.not_gt, hcd.ne, hcd.not_gt] using (h i j c d).symm
    · have h' := h i j d c
      simp only [hij.ne, hij.not_gt, hcd.ne', hcd, if_true, if_false, one_smul, zero_smul,
        add_zero] at h'
      rw [h']
      module
  · intro h a b c d
    rcases lt_trichotomy a b with hab | rfl | hab <;> rcases lt_trichotomy c d with hcd | rfl | hcd
    · simp [hab.ne, hab.not_gt, hcd.ne, hcd.not_gt, h.anti hab hcd]
    · simp [hab.ne, hab.not_gt, h.col hab c]
    · simp only [hab.ne, hab.not_gt, hcd.ne', hcd, if_true, if_false, one_smul, zero_smul, add_zero]
      rw [h.diag hab hcd]
      module
    · simp [hcd.ne, hcd.not_gt, h.row a hcd]
    · simp
    · simp only [hcd.ne', hcd, lt_irrefl, if_true, if_false, one_smul, zero_smul, add_zero]
      rw [h.row a hcd]
      match_scalars
      linear_combination hq
    · simp only [hab.ne', hab, hcd.ne, hcd.not_gt, if_true, if_false, one_smul, zero_smul, add_zero]
      rw [h.diag hab hcd, h.anti hab hcd]
      module
    · simp only [hab.ne', hab, lt_irrefl, if_true, if_false, one_smul, zero_smul, add_zero]
      rw [h.col hab c]
      match_scalars
      linear_combination -hq
    · simp only [hab.ne', hab, hcd.ne', hcd, if_true, if_false, one_smul]
      rw [h.anti hab hcd]

/-- A matrix in the second of two factors is the matrix on that factor. -/
theorem onLegPair_legTwo {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin N) (Fin N) B) :
    onLegPair i j (legTwo N A) = onLeg j A := by
  rw [← onLegPair_first hij.symm]
  ext r s
  simp only [onLegPair, Matrix.of_apply, legTwo, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  exact if_congr ⟨fun h l h1 h2 => h l h2 h1, fun h l h1 h2 => h l h2 h1⟩ rfl rfl

/-- A matrix in the first of two factors is the matrix on that factor. -/
theorem onLegPair_legOne {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin N) (Fin N) B) :
    onLegPair i j (legOne A N) = onLeg i A := by
  rw [← onLegPair_first hij]
  congr 1
  ext x y
  simp [legOne, kroneckerMap_apply, Matrix.one_apply]

/-- The relation read with the braiding of two factors. -/
theorem IsExchanged.braiding_mul {X Y : Matrix (Fin N) (Fin N) B} (h : IsExchanged q X Y)
    {i j : Fin m} (hij : i ≠ j) :
    braiding q i j * (onLeg i X * onLeg j Y) = onLeg i Y * onLeg j X * braiding q i j := by
  have hsw : Function.Bijective (Prod.swap : Fin N × Fin N → Fin N × Fin N) :=
    (Equiv.prodComm _ _).bijective
  have h1 : ∀ A : Matrix (Fin N) (Fin N) B,
      (legTwo N A).submatrix Prod.swap Prod.swap = legOne A N := fun A => by
    ext x y
    simp [legOne, legTwo, kroneckerMap_apply, Matrix.one_apply]
  have h2 : ∀ A : Matrix (Fin N) (Fin N) B,
      (legOne A N).submatrix Prod.swap Prod.swap = legTwo N A := fun A => by
    ext x y
    simp [legOne, legTwo, kroneckerMap_apply, Matrix.one_apply]
  have key : (rMat q N * legTwo N X * legOne Y N).submatrix id Prod.swap =
      (legOne Y N * legTwo N X * rMat q N).submatrix id Prod.swap :=
    congrArg (fun Z => Z.submatrix id Prod.swap) h
  rw [Matrix.submatrix_mul _ _ id Prod.swap Prod.swap hsw, h2,
    Matrix.submatrix_mul _ _ id Prod.swap Prod.swap hsw, h1,
    Matrix.submatrix_mul _ _ id id Prod.swap Function.bijective_id, submatrix_id_id] at key
  have hb : (braiding q i j : Matrix _ _ B) = onLegPair i j ((rMat q N).submatrix id Prod.swap) :=
    rfl
  rw [hb, ← onLegPair_legOne hij, ← onLegPair_legTwo hij, ← onLegPair_legOne hij,
    ← onLegPair_legTwo hij, onLegPair_mul hij, onLegPair_mul hij, onLegPair_mul hij,
    onLegPair_mul hij, ← Matrix.mul_assoc, key]

/-- The product of the copies of a matrix on the first `p` factors. -/
def legProduct (Y : Matrix (Fin N) (Fin N) B) :
    (p : ℕ) → p ≤ N → Matrix (Fin N → Fin N) (Fin N → Fin N) B
  | 0, _ => 1
  | p + 1, h => legProduct Y p (by omega) * onLeg ⟨p, h⟩ Y

/-- The entries of the product of the copies. -/
theorem legProduct_apply (Y : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p ≤ N) (r s : Fin N → Fin N) :
    legProduct Y p hp r s = if ∀ l : Fin N, p ≤ l → r l = s l then
      (List.ofFn fun l : Fin p => Y (r (l.castLE hp)) (s (l.castLE hp))).prod else 0 := by
  induction p generalizing s with
  | zero => simp [legProduct, Matrix.one_apply, funext_iff]
  | succ p ih =>
    set P : Fin N := ⟨p, hp⟩ with hP
    have hne : ∀ l : Fin p, l.castLE (by omega) ≠ P := fun l => by
      simp [hP, Fin.ext_iff, l.isLt.ne]
    have hcond : ∀ a, (∀ l : Fin N, p ≤ l → r l = Function.update s P a l) ↔
        a = r P ∧ ∀ l : Fin N, p + 1 ≤ l → r l = s l := fun a => by
      constructor
      · intro h
        refine ⟨by simpa using (h P le_rfl).symm, fun l hl => ?_⟩
        have := h l (by omega)
        rwa [Function.update_of_ne (by simp [hP, Fin.ext_iff]; omega)] at this
      · rintro ⟨rfl, h⟩ l hl
        rcases eq_or_ne l P with rfl | hl'
        · simp
        · rw [Function.update_of_ne hl']
          exact h l (lt_of_le_of_ne hl fun e => hl' (Fin.ext e.symm))
    rw [legProduct, mul_onLeg_apply, ← hP]
    simp only [ih, hcond, Function.update_of_ne (hne _), ite_mul, zero_mul, ite_and]
    rw [Finset.sum_ite_eq' Finset.univ (r P), if_pos (Finset.mem_univ _), List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton]
    rfl

/-- The antisymmetric row against the product of all copies, at the identity. -/
theorem signRow_mul_legProduct (Y : Matrix (Fin N) (Fin N) B) :
    (signRow q B N * legProduct Y N le_rfl) () id = qdet q Y := by
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (sum_qSign_smul (q := q) fun x => (List.ofFn fun i => Y (x i) i).prod)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [legProduct_apply, if_pos fun l hl => absurd l.isLt hl.not_gt, signRow, Matrix.of_apply,
    ← Algebra.smul_def]
  rfl

/-- A braiding commutes with the copies on the factors before it. -/
theorem commute_legProduct (Y : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p + 1 < N) (l : ℕ)
    (hl : l ≤ p) : Commute (adjBraiding q B N N p hp).val (legProduct Y l (by omega)) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ l ih =>
    exact (ih (by omega)).mul_right (braiding_onLeg_comm q (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) Y)

variable {A Y : Matrix (Fin N) (Fin N) B} (hY : IsQMatrix q Y) (hAY : IsExchanged q (A * Y) Y)

include hY hAY in
/-- A braided copy of `A` takes the last copy of `Y` to one of `A Y`. -/
theorem braidedCopy_mul_legProduct (p : ℕ) (hp : p < N) :
    braidedCopy q A p hp * legProduct Y (p + 1) hp =
      legProduct Y p hp.le * onLeg ⟨p, hp⟩ (A * Y) := by
  induction p with
  | zero => simp only [braidedCopy, legProduct, one_mul, onLeg_mul]
  | succ p ih =>
    set β := adjBraiding q B N N p hp with hβ
    have hij : (⟨p, by omega⟩ : Fin N) ≠ ⟨p + 1, hp⟩ := by simp [Fin.ext_iff]
    have h1 : Commute β.val (legProduct Y p (by omega)) := commute_legProduct Y p hp p le_rfl
    have h2 : Commute β.val (onLeg ⟨p, by omega⟩ Y * onLeg ⟨p + 1, hp⟩ Y) :=
      ((isExchanged_self_iff Y).2 hY).braiding_mul hij
    have h3 : β.val * (onLeg ⟨p, by omega⟩ (A * Y) * onLeg ⟨p + 1, hp⟩ Y) =
      onLeg ⟨p, by omega⟩ Y * onLeg ⟨p + 1, hp⟩ (A * Y) * β.val := hAY.braiding_mul hij
    have h4 := ih (by omega)
    rw [legProduct] at h4
    rw [braidedCopy_succ, legProduct, legProduct, ← hβ]
    calc _ = β.val * braidedCopy q A p (by omega) * (β⁻¹.val * (legProduct Y p (by omega) *
          (onLeg ⟨p, by omega⟩ Y * onLeg ⟨p + 1, hp⟩ Y))) := by simp only [mul_assoc]
      _ = β.val * (braidedCopy q A p (by omega) * (legProduct Y p (by omega) *
          onLeg ⟨p, by omega⟩ Y)) * onLeg ⟨p + 1, hp⟩ Y * β⁻¹.val := by
        rw [(h1.mul_right h2).units_inv_left.eq]
        simp only [mul_assoc]
      _ = β.val * legProduct Y p (by omega) * (onLeg ⟨p, by omega⟩ (A * Y) *
          onLeg ⟨p + 1, hp⟩ Y) * β⁻¹.val := by
        rw [h4]
        simp only [mul_assoc]
      _ = legProduct Y p (by omega) * (β.val * (onLeg ⟨p, by omega⟩ (A * Y) *
          onLeg ⟨p + 1, hp⟩ Y)) * β⁻¹.val := by
        rw [h1.eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [h3]
        simp only [mul_assoc, Units.mul_inv, mul_one]

include hY hAY in
/-- The braided copies of `A` take the copies of `Y` to those of `A Y`. -/
theorem partialProduct_mul_legProduct (p : ℕ) (hp : p ≤ N) :
    partialProduct q A p hp * legProduct Y p hp = legProduct (A * Y) p hp := by
  induction p with
  | zero => exact one_mul 1
  | succ p ih =>
    rw [partialProduct, mul_assoc, braidedCopy_mul_legProduct hY hAY p hp, ← mul_assoc,
      ih (by omega), legProduct]

include hY hAY in
/-- **The two quantum determinants**: that of a reflection matrix `A` times that of a quantum matrix
`Y` is the determinant of `A Y`, if `R (A Y)₂ Y₁ = Y₁ (A Y)₂ R`. -/
theorem reflectionQDet_mul_qdet (hA : IsReflection q A) :
    reflectionQDet q A * qdet q Y = qdet q (A * Y) := by
  rw [← signRow_mul_legProduct, ← signRow_mul_legProduct,
    ← partialProduct_mul_legProduct hY hAY N le_rfl, ← braidedProduct_eq, ← Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [signRow_mul_braidedProduct hA, signRow, Matrix.of_apply, ← mul_assoc, ← Algebra.commutes,
    Algebra.smul_def]

end SharedLemmasB.QuantumDeterminants
