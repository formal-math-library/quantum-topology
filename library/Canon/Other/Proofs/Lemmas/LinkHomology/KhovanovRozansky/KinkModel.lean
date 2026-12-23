import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkFactor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap

/-!
# The two resolutions of a curl

A curl has the loop variable `z` and the external variables `a` (out) and `b` (in). Its smoothed
resolution is the arc beside the row `(π(z, z), 0)`, and its wide edge is, after a change of basis,
the arc beside the row `(u₂, 0)`; both top coefficients in `z` are non-zero rationals. In these
terms `χ₀` is `± 1` and `χ₁` is multiplication by `c - z`, with `c = b` for a loop on the left and
`c = a` for one on the right.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {σ : Type} {n k : ℕ}

lemma coeff_X_add_C_mul {R : Type*} [CommRing R] (c : R) (p : Polynomial R) (j : ℕ) :
    ((Polynomial.C c + Polynomial.X) * p).coeff (j + 1) = c * p.coeff (j + 1) + p.coeff j := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]

lemma coeff_X_mul_C_mul {R : Type*} [CommRing R] (c : R) (p : Polynomial R) (j : ℕ) :
    (Polynomial.X * Polynomial.C c * p).coeff (j + 1) = c * p.coeff j := by
  rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

/-- The top coefficient in `z` of the power sum of `b + z` and `z a`. -/
lemma coeff_powerSum_kink {R : Type*} [CommRing R] (a b : R) : ∀ m j : ℕ,
    (powerSum (Polynomial.C b + Polynomial.X) (Polynomial.X * Polynomial.C a) m).coeff (m + j) =
      if j = 0 then (if m = 0 then 2 else 1) else 0
  | 0, j => by
    cases j with
    | zero => simp [powerSum]
    | succ j =>
      simp [powerSum, show (2 : Polynomial R) = Polynomial.C 2 from rfl]
  | 1, j => by
    rcases j with _ | j <;> simp [powerSum, Polynomial.coeff_X, add_comm 1]
  | m + 2, j => by
    have h1 := coeff_powerSum_kink a b (m + 1)
    have h0 := coeff_powerSum_kink a b m
    rw [powerSum, Polynomial.coeff_sub, show m + 2 + j = (m + 1 + j) + 1 by omega,
      coeff_X_add_C_mul, coeff_X_mul_C_mul, show m + 1 + j + 1 = m + 1 + (j + 1) by omega, h1, h1,
      show m + 1 + j = m + (j + 1) by omega, h0]
    simp

/-- The top coefficient in `z` of `u₂` at a curl. -/
lemma coeff_powerSumDiffProd_kink {R : Type*} [CommRing R] (a b : R) : ∀ m j : ℕ,
    (powerSumDiffProd (Polynomial.C b + Polynomial.X) (Polynomial.X * Polynomial.C a)
        (Polynomial.C b * Polynomial.X) (m + 2)).coeff (m + j) =
      if j = 0 then -((m : R) + 2) else 0
  | 0, j => by
    rcases j with _ | j <;>
      simp [powerSumDiffProd, powerSum, show (2 : Polynomial R) = Polynomial.C 2 from rfl]
  | 1, j => by
    have h := coeff_powerSumDiffProd_kink a b 0
    rw [powerSumDiffProd, show powerSumDiffProd (Polynomial.C b + Polynomial.X)
      (Polynomial.X * Polynomial.C a) (Polynomial.C b * Polynomial.X) 1 = 0 from rfl, mul_zero,
      sub_zero, Polynomial.coeff_sub, show 1 + j = (0 + j) + 1 by omega, coeff_X_add_C_mul,
      show 0 + j + 1 = 0 + (j + 1) by omega, h, h, show 0 + (j + 1) = 1 + j by omega,
      coeff_powerSum_kink a b 1 j]
    rcases j with _ | j <;> simp
    ring
  | m + 2, j => by
    have h1 := coeff_powerSumDiffProd_kink a b (m + 1)
    have h0 := coeff_powerSumDiffProd_kink a b m
    rw [powerSumDiffProd, Polynomial.coeff_sub, Polynomial.coeff_sub,
      show m + 2 + j = (m + 1 + j) + 1 by omega, coeff_X_add_C_mul,
      show Polynomial.C b * Polynomial.X = Polynomial.X * Polynomial.C b from mul_comm _ _,
      coeff_X_mul_C_mul, show m + 1 + j + 1 = m + 1 + (j + 1) by omega,
      ← show Polynomial.C b * Polynomial.X = Polynomial.X * Polynomial.C b from mul_comm _ _, h1,
      h1, show m + 1 + j = m + (j + 1) by omega, h0,
      show m + 1 + (j + 1) = m + 2 + j by omega, coeff_powerSum_kink a b (m + 2) j]
    rcases j with _ | j <;> simp
    ring

/-- The data of a curl: its two external variables, which are linear and different. -/
structure CurlData (σ : Type) where
  /-- The variable where the strand runs out. -/
  out : MvPolynomial σ ℚ
  /-- The variable where the strand runs in. -/
  inc : MvPolynomial σ ℚ
  out_degree : HasDegree out 2
  inc_degree : HasDegree inc 2
  out_ne_inc : out ≠ inc

namespace CurlData

variable (K : CurlData σ)

/-- The loop variable. -/
abbrev loop : OneMarkRing σ := X PUnit.unit

/-- The arc of a curl, for a potential written as `w`. -/
def arc {w : MvPolynomial σ ℚ} (hw : K.out ^ (n + 1) - K.inc ^ (n + 1) = w) : ArcData n w where
  first := arcPolynomial n K.out K.inc
  second := K.out - K.inc
  first_degree := hasDegree_arcPolynomial K.out_degree K.inc_degree n
  second_degree := K.out_degree.sub K.inc_degree
  first_mul_second := by rw [mul_comm, sub_mul_arcPolynomial, hw]

/-- `u₁` of the wide edge of a curl. -/
def wideFirst (n : ℕ) : OneMarkRing σ := wideEdgeFirst n loop (C K.out) (C K.inc) loop

/-- `u₂` of the wide edge of a curl. -/
def wideSecond (n : ℕ) : OneMarkRing σ := wideEdgeSecond n loop (C K.out) (C K.inc) loop

/-- On the other side the wide edge has the same `u₁`. -/
lemma wideEdgeFirst_right :
    wideEdgeFirst n (C K.out) loop loop (C K.inc) = K.wideFirst n := by
  rw [wideFirst, wideEdgeFirst, wideEdgeFirst, add_comm (C K.out : OneMarkRing σ),
    add_comm loop (C K.inc), mul_comm (C K.out : OneMarkRing σ)]

/-- On the other side the wide edge has the same `u₂`. -/
lemma wideEdgeSecond_right :
    wideEdgeSecond n (C K.out) loop loop (C K.inc) = K.wideSecond n := by
  rw [wideSecond, wideEdgeSecond, wideEdgeSecond, add_comm loop (C K.inc),
    mul_comm (C K.out : OneMarkRing σ), mul_comm loop (C K.inc)]

lemma wide_relation :
    K.wideFirst n + loop * K.wideSecond n = C (arcPolynomial n K.out K.inc) := by
  have h := wideEdge_potential n (loop : OneMarkRing σ) (C K.out) (C K.inc) loop
  have hne : (C (K.out - K.inc) : OneMarkRing σ) ≠ 0 := fun h0 =>
    K.out_ne_inc (sub_eq_zero.1 (C_injective _ _ (h0.trans C_0.symm)))
  refine mul_left_cancel₀ hne ?_
  rw [← map_mul, sub_mul_arcPolynomial, map_sub, map_sub, map_pow, map_pow, wideFirst, wideSecond]
  linear_combination h

/-- The degree of the corner variables of a curl. -/
lemma hasTotalDegree_corners :
    ∀ i : Fin 4, HasTotalDegree (![loop, C K.out, C K.inc, loop] i : OneMarkRing σ) 2 := by
  intro i
  fin_cases i
  · exact hasTotalDegree_X _
  · exact hasTotalDegree_C_of_forall K.out_degree
  · exact hasTotalDegree_C_of_forall K.inc_degree
  · exact hasTotalDegree_X _

/-- The divisor of the smoothed resolution: `π(z, z) = (n + 1) zⁿ`. -/
def smoothDivisor (n : ℕ) : Divisor σ n where
  poly := arcPolynomial n loop loop
  scalar := ((n : ℚ) + 1)⁻¹
  scalar_ne_zero := inv_ne_zero (by positivity)
  monic := by
    rw [arcPolynomial_self, map_mul, map_mul, map_pow, toUnivariate_X, toUnivariate_C, ← mul_assoc,
      show toUnivariate ((n : OneMarkRing σ) + 1) = Polynomial.C (C ((n : ℚ) + 1)) by simp,
      ← map_mul, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, map_one, one_mul]
    exact Polynomial.monic_X_pow n
  natDegree_eq := by
    rw [arcPolynomial_self, map_mul, map_mul, map_pow, toUnivariate_X, toUnivariate_C, ← mul_assoc,
      show toUnivariate ((n : OneMarkRing σ) + 1) = Polynomial.C (C ((n : ℚ) + 1)) by simp,
      ← map_mul, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, map_one, one_mul]
    exact Polynomial.natDegree_X_pow n
  hasTotalDegree :=
    hasTotalDegree_arcPolynomial (x := fun _ : Fin 4 => (loop : OneMarkRing σ))
      (fun _ => hasTotalDegree_X _) n 0 0

lemma coeff_toUnivariate_wideSecond (j : ℕ) :
    (toUnivariate (K.wideSecond (k + 1))).coeff (k + j) =
      if j = 0 then -((k : MvPolynomial σ ℚ) + 2) else 0 := by
  rw [wideSecond, wideEdgeSecond, map_powerSumDiffProd, map_add, map_mul, map_mul, toUnivariate_C,
    toUnivariate_C, toUnivariate_X]
  exact coeff_powerSumDiffProd_kink K.out K.inc k j

lemma coeff_scaled_wideSecond (j : ℕ) :
    (toUnivariate (C (C (-((k : ℚ) + 2)⁻¹)) * K.wideSecond (k + 1))).coeff (k + j) =
      if j = 0 then 1 else 0 := by
  rw [map_mul, toUnivariate_C, Polynomial.coeff_C_mul, coeff_toUnivariate_wideSecond]
  split
  · rw [show -((k : MvPolynomial σ ℚ) + 2) = C (-((k : ℚ) + 2)) by simp [map_ofNat], ← map_mul,
      neg_mul_neg, inv_mul_cancel₀ (by positivity), map_one]
  · simp

lemma natDegree_scaled_wideSecond_le :
    (toUnivariate (C (C (-((k : ℚ) + 2)⁻¹)) * K.wideSecond (k + 1))).natDegree ≤ k :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    obtain ⟨j, rfl⟩ : ∃ j, N = k + (j + 1) := ⟨N - k - 1, by omega⟩
    rw [coeff_scaled_wideSecond, if_neg (Nat.succ_ne_zero j)]

/-- The divisor of the wide edge: `u₂`, of degree `n - 1` in `z`. -/
def wideDivisor (k : ℕ) : Divisor σ k where
  poly := K.wideSecond (k + 1)
  scalar := -((k : ℚ) + 2)⁻¹
  scalar_ne_zero := neg_ne_zero.2 (inv_ne_zero (by positivity))
  monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one k K.natDegree_scaled_wideSecond_le
    (by simpa using K.coeff_scaled_wideSecond (k := k) 0)
  natDegree_eq := le_antisymm K.natDegree_scaled_wideSecond_le
    (Polynomial.le_natDegree_of_ne_zero (by
      have h := K.coeff_scaled_wideSecond (k := k) 0
      simp only [add_zero, if_pos] at h
      rw [h]
      exact one_ne_zero))
  hasTotalDegree :=
    (hasTotalDegree_wideEdgeSecond K.hasTotalDegree_corners (k + 1)).congr (by push_cast; ring)

/-- The first column of the wide edge of a curl. -/
def wideColumn (n : ℕ) : Fin 2 → OneMarkRing σ := ![K.wideFirst n, K.wideSecond n]

/-- The second column of the wide edge of a curl. -/
def wideBottom : Fin 2 → OneMarkRing σ := ![C (K.out - K.inc), loop * C (K.out - K.inc)]

variable {w : MvPolynomial σ ℚ} (hw : K.out ^ (n + 1) - K.inc ^ (n + 1) = w)

include hw in
lemma wideColumn_mul_wideBottom : ∑ i, K.wideColumn n i * K.wideBottom i = C w := by
  have h := K.wide_relation (n := n)
  simp only [Fin.sum_univ_two, wideColumn, wideBottom, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← hw, ← sub_mul_arcPolynomial, map_mul]
  linear_combination (C (K.out - K.inc) : OneMarkRing σ) * h

/-- The factorization of the wide edge of a curl. -/
def wideFactorization (o : ℤ) : MatrixFactorization n w :=
  koszulFactorization (ι := PUnit) (K.wideColumn n) K.wideBottom
    ![1 - (n : ℤ), 3 - (n : ℤ)] o (K.wideColumn_mul_wideBottom hw)
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_wideEdgeFirst K.hasTotalDegree_corners n).congr (by simp; ring)
      · exact (hasTotalDegree_wideEdgeSecond K.hasTotalDegree_corners n).congr (by simp; ring))
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_C_of_forall (K.out_degree.sub K.inc_degree)).congr (by simp; ring)
      · exact ((hasTotalDegree_X _).mul
          (hasTotalDegree_C_of_forall (K.out_degree.sub K.inc_degree))).congr (by simp; ring))

end CurlData

/-- The change of basis by `t`: the value at the second row times `t` is added at the first. -/
def shear {S : Type*} [CommRing S] (t : S) :
    (Finset (Fin 2) → S) →ₗ[S] (Finset (Fin 2) → S) where
  toFun f T := f T + if T = {0} then t * f {1} else 0
  map_add' f g := funext fun T => by
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c f := funext fun T => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

lemma shear_apply {S : Type*} [CommRing S] (t : S) (f : Finset (Fin 2) → S) (T : Finset (Fin 2)) :
    shear t f T = f T + if T = {0} then t * f {1} else 0 := rfl

lemma shear_shear {S : Type*} [CommRing S] (t u : S) (f : Finset (Fin 2) → S) :
    shear t (shear u f) = shear (u + t) f := funext fun T => by
  simp only [shear_apply, show ({1} : Finset (Fin 2)) ≠ {0} by decide, if_false, add_zero]
  split <;> ring

lemma shear_zero {S : Type*} [CommRing S] (f : Finset (Fin 2) → S) : shear 0 f = f :=
  funext fun T => by simp [shear_apply]

/-- A shear by a quantity of degree `2` keeps a grading in which the second row weighs two more
than the first. -/
lemma isHomogeneousMap_shear (o s : ℤ) {s' s'' : ℤ} (hs : s' = s + 2) (hs' : s'' = s + 2)
    {t : OneMarkRing σ} (ht : HasTotalDegree t 2) :
    IsHomogeneousMap (M := koszulModule PUnit σ fun S => o + ∑ i ∈ S, ![s, s'] i)
      (N := koszulModule PUnit σ fun S => o + ∑ i ∈ S, ![s, s''] i)
      ((shear t).restrictScalars (MvPolynomial σ ℚ)) 0 0 := by
  subst hs hs'
  refine isHomogeneousMap_restrictScalars _ (fun S T h => ?_) fun S T => ?_
  · rw [shear_apply, add_zero] at *
    by_cases hST : T = S
    · rw [hST]
    · rw [Pi.single_eq_of_ne hST, zero_add] at h
      split at h
      · next hT =>
        have hS : S = {1} := by
          by_contra hS
          exact h (by rw [Pi.single_eq_of_ne (Ne.symm hS), mul_zero])
        subst hT hS
        rfl
      · exact absurd rfl h
  · rw [shear_apply]
    by_cases hST : T = S
    · subst hST
      rw [Pi.single_eq_same]
      by_cases hT : T = {0}
      · rw [if_pos hT, hT, Pi.single_eq_of_ne (show ({1} : Finset (Fin 2)) ≠ {0} by decide),
          mul_zero, add_zero]
        exact hasTotalDegree_one.congr (by ring)
      · rw [if_neg hT, add_zero]
        exact hasTotalDegree_one.congr (by ring)
    · rw [Pi.single_eq_of_ne hST, zero_add]
      split
      · next hT =>
        by_cases hS : S = {1}
        · subst hS hT
          rw [Pi.single_eq_same, mul_one]
          exact ht.congr (by simp)
        · rw [Pi.single_eq_of_ne (Ne.symm hS), mul_zero]
          exact hasTotalDegree_zero _
      · exact hasTotalDegree_zero _

namespace CurlData

variable (K : CurlData σ) {w : MvPolynomial σ ℚ}
  (hw : K.out ^ (k + 1 + 1) - K.inc ^ (k + 1 + 1) = w)

lemma wide_differential (f : Finset (Fin 2) → OneMarkRing σ) :
    let D := koszulDifferential (K.wideColumn (k + 1)) K.wideBottom f
    D ∅ = C (K.out - K.inc) * f {0} + loop * C (K.out - K.inc) * f {1} ∧
      D {0} = K.wideFirst (k + 1) * f ∅ + loop * C (K.out - K.inc) * f {0, 1} ∧
      D {1} = -(C (K.out - K.inc) * f {0, 1}) + K.wideSecond (k + 1) * f ∅ ∧
      D {0, 1} = -(K.wideFirst (k + 1) * f {1}) + K.wideSecond (k + 1) * f {0} := by
  have h0 : symmDiff (∅ : Finset (Fin 2)) {0} = {0} := by decide
  have h2 : symmDiff ({1} : Finset (Fin 2)) {0} = {0, 1} := by decide
  have h3 : symmDiff ({0, 1} : Finset (Fin 2)) {0} = {1} := by decide
  have h4 : symmDiff (∅ : Finset (Fin 2)) {1} = {1} := by decide
  have h6 : symmDiff ({0, 1} : Finset (Fin 2)) {1} = {0} := by decide
  have h7 : symmDiff ({0} : Finset (Fin 2)) {1} = {0, 1} := by decide
  simp +decide [koszulDifferential_eq_sum, Fin.sum_univ_two, koszulTerm, koszulSign, wideColumn,
    wideBottom, Finset.filter_insert, Finset.filter_singleton, h0, h2, h3, h4, h6, h7]
  exact ⟨by ring, by ring⟩

lemma shear_differential (f : Finset (Fin 2) → OneMarkRing σ) :
    koszulDifferential (![C (arcPolynomial (k + 1) K.out K.inc), K.wideSecond (k + 1)] :
        Fin 2 → OneMarkRing σ) ![C (K.out - K.inc), 0] (shear loop f) =
      shear loop (koszulDifferential (K.wideColumn (k + 1)) K.wideBottom f) := by
  have h := K.wide_relation (n := k + 1)
  obtain ⟨d₀, d₁, d₂, d₃⟩ := (K.arc (n := k + 1) rfl).withDivisor_differential (K.wideDivisor k)
    (shear loop f)
  obtain ⟨e₀, e₁, e₂, e₃⟩ := K.wide_differential (k := k) f
  funext T
  rcases ArcData.finset_fin_two T with rfl | rfl | rfl | rfl
  · refine d₀.trans ?_
    simp +decide only [shear_apply, e₀, arc, if_true, if_false, add_zero]
    ring
  · refine d₁.trans ?_
    simp +decide only [shear_apply, e₁, e₂, arc, if_true, if_false, add_zero]
    linear_combination -(f ∅) * h
  · refine d₂.trans ?_
    simp +decide only [shear_apply, e₂, arc, wideDivisor, if_false, add_zero]
  · refine d₃.trans ?_
    simp +decide only [shear_apply, e₃, arc, wideDivisor, if_true, if_false, add_zero]
    linear_combination (f {1}) * h

/-- After the change of basis the wide edge is the arc beside the row `(u₂, 0)`. -/
def wideIso (o : ℤ) :
    K.wideFactorization hw o ≅ (K.arc hw).withDivisor (K.wideDivisor k) o where
  hom := ⟨LinearMap.restrictScalars (M := Finset (Fin 2) → OneMarkRing σ)
      (M₂ := Finset (Fin 2) → OneMarkRing σ) (MvPolynomial σ ℚ) (shear loop),
    isHomogeneousMap_shear o (1 - ((k + 1 : ℕ) : ℤ)) (s' := 3 - ((k + 1 : ℕ) : ℤ))
      (s'' := ((k + 1 : ℕ) : ℤ) + 1 - 2 * (k : ℤ)) (by ring) (by push_cast; ring)
      (hasTotalDegree_X _),
    LinearMap.ext fun (v : Finset (Fin 2) → OneMarkRing σ) => K.shear_differential (k := k) v⟩
  inv := ⟨LinearMap.restrictScalars (M := Finset (Fin 2) → OneMarkRing σ)
      (M₂ := Finset (Fin 2) → OneMarkRing σ) (MvPolynomial σ ℚ) (shear (-loop)),
    isHomogeneousMap_shear o (1 - ((k + 1 : ℕ) : ℤ)) (s' := ((k + 1 : ℕ) : ℤ) + 1 - 2 * (k : ℤ))
      (s'' := 3 - ((k + 1 : ℕ) : ℤ)) (by push_cast; ring) (by ring) (hasTotalDegree_X _).neg,
    LinearMap.ext fun (v : Finset (Fin 2) → OneMarkRing σ) => by
      have hv := K.shear_differential (k := k) (shear (-loop) v)
      rw [shear_shear, neg_add_cancel, shear_zero] at hv
      refine Eq.trans ?_ (congrArg (shear (-loop)) hv).symm
      rw [shear_shear, add_neg_cancel, shear_zero]
      rfl⟩
  hom_inv_id := by
    refine MatrixFactorization.hom_ext
      (M := K.wideFactorization hw o) (N := K.wideFactorization hw o) ?_
    have h : (shear (-loop : OneMarkRing σ)).restrictScalars (MvPolynomial σ ℚ) ∘ₗ
        (shear (loop : OneMarkRing σ)).restrictScalars (MvPolynomial σ ℚ) = LinearMap.id :=
      LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, shear_shear,
          add_neg_cancel, shear_zero, LinearMap.id_apply]
    exact h
  inv_hom_id := by
    refine MatrixFactorization.hom_ext
      (M := (K.arc hw).withDivisor (K.wideDivisor k) o)
      (N := (K.arc hw).withDivisor (K.wideDivisor k) o) ?_
    have h : (shear (loop : OneMarkRing σ)).restrictScalars (MvPolynomial σ ℚ) ∘ₗ
        (shear (-loop : OneMarkRing σ)).restrictScalars (MvPolynomial σ ℚ) = LinearMap.id :=
      LinearMap.ext fun v => by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, shear_shear,
          neg_add_cancel, shear_zero, LinearMap.id_apply]
    exact h

end CurlData

/-- Evaluation of the map at the only pair of rows. -/
lemma pairMap_apply_single_pair {S : Type*} [CommRing S] (U : Fin 2 → Matrix (Fin 2) (Fin 2) S)
    (v : Finset (Fin 2) → S) (T : Finset (Fin 2)) :
    PairMap.map (N := 1) (K := 0) 0 U v T = ∑ T', localEntry U T T' * v T' := by
  have h₁ : ∀ T : Finset (Fin 2), PairMap.localSet (N := 1) (K := 0) 0 T = T := by
    unfold PairMap.localSet PairMap.row
    decide
  have h₂ : ∀ T T' : Finset (Fin 2), PairMap.replaceSet (N := 1) (K := 0) 0 T T' = T' := by
    unfold PairMap.replaceSet PairMap.row
    decide
  show ∑ T', localEntry U (PairMap.localSet (N := 1) (K := 0) 0 T) T' *
    v (PairMap.replaceSet (N := 1) (K := 0) 0 T T') = _
  exact Finset.sum_congr rfl fun T' _ => by rw [h₁, h₂]

/-- The sum over the sets of two rows. -/
lemma sum_finset_fin_two {S : Type*} [AddCommMonoid S] (g : Finset (Fin 2) → S) :
    ∑ T, g T = g ∅ + (g {0} + (g {1} + g {0, 1})) := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- The exchange of the two rows on vectors, with the sign of the exchange. -/
def exchange {S : Type*} [CommRing S] :
    (Finset (Fin 2) → S) →ₗ[S] (Finset (Fin 2) → S) where
  toFun f T := (if T = {0, 1} then -1 else 1) * f (T.map (Equiv.swap 0 1).toEmbedding)
  map_add' f g := funext fun T => mul_add _ _ _
  map_smul' c f := funext fun T => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma exchange_apply {S : Type*} [CommRing S] (f : Finset (Fin 2) → S) :
    exchange f ∅ = f ∅ ∧ exchange f {0} = f {1} ∧ exchange f {1} = f {0} ∧
      exchange f {0, 1} = -f {0, 1} := by
  have h : ({0, 1} : Finset (Fin 2)).map (Equiv.swap 0 1).toEmbedding = {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide [exchange, h]

namespace CurlData

variable (K : CurlData σ) {w : MvPolynomial σ ℚ}

/-- `χ₀` at a loop on the left, between the two normal forms, is `-1` on the copies of the arc. -/
lemma chiZero_left (v : Finset (Fin 2) → OneMarkRing σ) (h₀ : v ∅ = 0) (h₁ : v {0} = 0)
    (S : Finset (Fin 1)) :
    shear loop (PairMap.map (N := 1) (K := 0) 0
      (chiZero (k + 1) loop (C K.out) (C K.inc) loop) (exchange v)) (upperSet S) =
      -1 * v (upperSet S) := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := exchange_apply v
  rcases ArcData.finset_fin_one S with rfl | rfl
  · simp +decide [shear_apply, show upperSet ∅ = {1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiZero, e₁, e₂, h₁]
  · simp +decide [shear_apply, show upperSet {0} = {0, 1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiZero, e₀, e₃, h₀, neg_one_mul (v {0, 1})]

/-- `χ₁` at a loop on the left, between the two normal forms, is multiplication by `b - z`. -/
lemma chiOne_left (v : Finset (Fin 2) → OneMarkRing σ) (h₀ : v ∅ = 0) (h₁ : v {0} = 0)
    (S : Finset (Fin 1)) :
    exchange (PairMap.map (N := 1) (K := 0) 0
      (chiOne (k + 1) loop (C K.out) (C K.inc) loop) (shear (-loop) v)) (upperSet S) =
      (C K.inc - loop) * v (upperSet S) := by
  rcases ArcData.finset_fin_one S with rfl | rfl
  · rw [show upperSet ∅ = {1} by decide, (exchange_apply _).2.2.1]
    simp +decide [shear_apply, pairMap_apply_single_pair, sum_finset_fin_two, localEntry,
      localIndex, chiOne, h₁]
    ring
  · rw [show upperSet {0} = {0, 1} by decide, (exchange_apply _).2.2.2]
    simp +decide [shear_apply, pairMap_apply_single_pair, sum_finset_fin_two, localEntry,
      localIndex, chiOne, h₀]
    ring

/-- `χ₀` at a loop on the right, between the two normal forms, is `1`. -/
lemma chiZero_right (v : Finset (Fin 2) → OneMarkRing σ) (h₀ : v ∅ = 0) (h₁ : v {0} = 0)
    (S : Finset (Fin 1)) :
    shear loop (PairMap.map (N := 1) (K := 0) 0
      (chiZero (k + 1) (C K.out) loop loop (C K.inc)) v) (upperSet S) =
      1 * v (upperSet S) := by
  rcases ArcData.finset_fin_one S with rfl | rfl
  · simp +decide [shear_apply, show upperSet ∅ = {1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiZero, h₁]
  · simp +decide [shear_apply, show upperSet {0} = {0, 1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiZero, h₀]

/-- `χ₁` at a loop on the right, between the two normal forms, is multiplication by `a - z`. -/
lemma chiOne_right (v : Finset (Fin 2) → OneMarkRing σ) (h₀ : v ∅ = 0) (h₁ : v {0} = 0)
    (S : Finset (Fin 1)) :
    PairMap.map (N := 1) (K := 0) 0
      (chiOne (k + 1) (C K.out) loop loop (C K.inc)) (shear (-loop) v) (upperSet S) =
      (C K.out - loop) * v (upperSet S) := by
  rcases ArcData.finset_fin_one S with rfl | rfl
  · simp +decide [shear_apply, show upperSet ∅ = {1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiOne, h₁]
    ring
  · simp +decide [shear_apply, show upperSet {0} = {0, 1} by decide, pairMap_apply_single_pair,
      sum_finset_fin_two, localEntry, localIndex, chiOne, h₀]

end CurlData

end Canon.LinkHomology.KhovanovRozansky
