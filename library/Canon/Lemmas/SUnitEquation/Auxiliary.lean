import Canon.Lemmas.SUnitEquation.BalancedCount
import Canon.Lemmas.SUnitEquation.CoeffSum
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The index theorem: the auxiliary polynomial

For finitely many systems of linear forms with integer coefficients and non-zero determinants,
and for many blocks of variables, there is a non-zero multihomogeneous polynomial with small
integer coefficients all of whose monomials, in the coordinates of each system, are balanced.
The polynomial is found by Siegel's lemma: its coefficients are the unknowns, and the equations
say that the coefficients of the unbalanced monomials vanish in the coordinates of each system.

## Main statements

* `SUnitEquation.isMultiHomogeneous_iff`: multihomogeneity is weighted homogeneity for the
  weight `SUnitEquation.blockWeight` with values in `Fin m → ℕ`.
* `SUnitEquation.inForms_eq`: on polynomials all of whose monomials have total degree `D`, the
  change of coordinates `inForms L` is the substitution of the rows of the adjugate of `L`,
  divided by `det L ^ D`.
* `SUnitEquation.exists_auxiliary_of_fintype`: the index theorem for a finite family of systems
  of forms.
* `SUnitEquation.exists_auxiliary`: the index theorem for the systems of forms indexed by the
  places of a number field that are infinite or in `S`.
-/

open MvPolynomial

namespace SUnitEquation

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-! ### Multihomogeneous polynomials as weighted homogeneous polynomials -/

/-- The weight of the variable `X (h, j)`: the unit vector of the block `h`. -/
def blockWeight (m : ℕ) (ι : Type*) : Fin m × ι → Fin m → ℕ := fun p => Pi.single p.1 1

/-- The weight of an exponent, at the block `h`, is its degree in the variables of that
block. -/
theorem weight_blockWeight_apply (γ : Fin m × ι →₀ ℕ) (h : Fin m) :
    Finsupp.weight (blockWeight m ι) γ h = ∑ j, γ (h, j) := by
  classical
  rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_prod_type]
  simp only [blockWeight, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh'
    simp [Ne.symm hh']
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- The sum of all entries of an exponent of multidegree `d` is the sum of the `d h`. -/
theorem sum_eq_of_forall_sum_eq {γ : Fin m × ι →₀ ℕ} {d : Fin m → ℕ}
    (hγ : ∀ h, ∑ j, γ (h, j) = d h) : (γ.sum fun _ k => k) = ∑ h, d h := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ => hγ h

/-- A polynomial in blocks of variables is multihomogeneous of multidegree `d` exactly when it
is weighted homogeneous of degree `d` for the weights `blockWeight`. -/
theorem isMultiHomogeneous_iff {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin m × ι) R)
    (d : Fin m → ℕ) :
    IsMultiHomogeneous P d ↔ IsWeightedHomogeneous (blockWeight m ι) P d := by
  constructor
  · intro h γ hγ
    funext k
    rw [weight_blockWeight_apply]
    exact h γ (mem_support_iff.mpr hγ) k
  · intro h γ hγ k
    rw [← weight_blockWeight_apply]
    exact congrFun (h (mem_support_iff.mp hγ)) k

/-! ### Substituting the rows of an integer matrix -/

/-- The substitution of the rows of an integer matrix, block by block: the variable `X (h, j)`
is replaced by the linear form `∑ i, M j i * X (h, i)`. -/
noncomputable def substRows (M : Matrix ι ι ℤ) :
    MvPolynomial (Fin m × ι) ℤ →ₐ[ℤ] MvPolynomial (Fin m × ι) ℤ :=
  aeval fun p : Fin m × ι => ∑ i, C (M p.2 i) * X (p.1, i)

theorem isWeightedHomogeneous_rowForm (M : Matrix ι ι ℤ) (p : Fin m × ι) :
    IsWeightedHomogeneous (blockWeight m ι)
      (∑ i, C (M p.2 i) * X (p.1, i) : MvPolynomial (Fin m × ι) ℤ) (blockWeight m ι p) :=
  IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_X ℤ (blockWeight m ι) (p.1, i)).C_mul _

theorem isWeightedHomogeneous_substRows_monomial (M : Matrix ι ι ℤ) (β : Fin m × ι →₀ ℕ)
    (c : ℤ) :
    IsWeightedHomogeneous (blockWeight m ι) (substRows M (monomial β c))
      (Finsupp.weight (blockWeight m ι) β) := by
  rw [substRows, aeval_monomial, Finsupp.weight_apply, algebraMap_eq]
  refine IsWeightedHomogeneous.C_mul ?_ c
  exact IsWeightedHomogeneous.prod _ _ _ fun p _ => (isWeightedHomogeneous_rowForm M p).pow _

/-- The substitution of the rows of a matrix preserves multihomogeneity. -/
theorem isWeightedHomogeneous_substRows {P : MvPolynomial (Fin m × ι) ℤ} {d : Fin m → ℕ}
    (hP : IsWeightedHomogeneous (blockWeight m ι) P d) (M : Matrix ι ι ℤ) :
    IsWeightedHomogeneous (blockWeight m ι) (substRows M P) d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun β hβ => ?_
  have h := isWeightedHomogeneous_substRows_monomial M β (P.coeff β)
  rwa [hP (mem_support_iff.mp hβ)] at h

/-- The coefficients of the image of a monomial under the substitution of the rows of a matrix
with entries bounded by `a`. -/
theorem coeffSum_substRows_monomial_le (M : Matrix ι ι ℤ) (a : ℕ)
    (ha : ∀ i j, (M i j).natAbs ≤ a) (β : Fin m × ι →₀ ℕ) :
    coeffSum (substRows M (monomial β 1)) ≤ (Fintype.card ι * a) ^ (β.sum fun _ k => k) := by
  rw [substRows, aeval_monomial, map_one, one_mul]
  refine (coeffSum_prod_le _ _).trans ?_
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun p _ => ?_
  refine (coeffSum_pow_le _ _).trans (Nat.pow_le_pow_left ?_ _)
  refine (coeffSum_sum_le _ _).trans ?_
  calc ∑ i, coeffSum (C (M p.2 i) * X (p.1, i) : MvPolynomial (Fin m × ι) ℤ)
      ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => by
        rw [coeffSum_C_mul_X]
        exact ha _ _
    _ = Fintype.card ι * a := by simp

/-! ### The change of coordinates `inForms` through the adjugate -/

variable [DecidableEq ι]

/-- The entries of the inverse of an integer matrix, over the rationals: the entries of the
adjugate divided by the determinant. -/
theorem inv_map_intCast_apply (L : Matrix ι ι ℤ) (i j : ι) :
    (L.map (Int.cast : ℤ → ℚ))⁻¹ i j = (L.det : ℚ)⁻¹ * (L.adjugate i j : ℚ) := by
  have h1 : (L.map (Int.cast : ℤ → ℚ)).det = (L.det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) L).symm
  have h2 : (L.map (Int.cast : ℤ → ℚ)).adjugate = L.adjugate.map (Int.cast : ℤ → ℚ) :=
    (RingHom.map_adjugate (Int.castRingHom ℚ) L).symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, h1, h2,
    Matrix.map_apply]

theorem inForms_monomial (L : Matrix ι ι ℤ) (β : Fin m × ι →₀ ℕ) (c : ℤ) :
    inForms L (monomial β c) =
      C ((L.det : ℚ)⁻¹ ^ (β.sum fun _ k => k)) *
        map (Int.castRingHom ℚ) (substRows L.adjugate (monomial β c)) := by
  have hlin : ∀ p : Fin m × ι,
      (∑ i, C ((L.map (Int.cast : ℤ → ℚ))⁻¹ p.2 i) * X (p.1, i) :
        MvPolynomial (Fin m × ι) ℚ) =
      C ((L.det : ℚ)⁻¹) *
        map (Int.castRingHom ℚ) (∑ i, C (L.adjugate p.2 i) * X (p.1, i)) := by
    intro p
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_map_intCast_apply, C_mul, mul_assoc]
    congr 1
    rw [map_mul, map_C, map_X]
    rfl
  have hc : (algebraMap ℤ (MvPolynomial (Fin m × ι) ℚ)) c =
      map (Int.castRingHom ℚ) (algebraMap ℤ (MvPolynomial (Fin m × ι) ℤ) c) := by
    rw [algebraMap_eq, map_C]
    simp
  rw [inForms, substRows, aeval_monomial, aeval_monomial, map_mul, Finsupp.prod, Finsupp.prod,
    map_prod]
  simp only [hlin, mul_pow, Finset.prod_mul_distrib, map_pow]
  rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum, hc]
  ring

/-- On polynomials all of whose monomials have total degree `D`, the change of coordinates
`inForms L` is the substitution of the rows of the adjugate of `L`, divided by `det L ^ D`. -/
theorem inForms_eq (L : Matrix ι ι ℤ) (P : MvPolynomial (Fin m × ι) ℤ) (D : ℕ)
    (hD : ∀ β ∈ P.support, (β.sum fun _ k => k) = D) :
    inForms L P =
      C ((L.det : ℚ)⁻¹ ^ D) * map (Int.castRingHom ℚ) (substRows L.adjugate P) := by
  have h1 : inForms L P = ∑ β ∈ P.support, inForms L (monomial β (P.coeff β)) := by
    conv_lhs => rw [P.as_sum]
    simp only [inForms, map_sum]
  have h2 : substRows L.adjugate P =
      ∑ β ∈ P.support, substRows L.adjugate (monomial β (P.coeff β)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [h1, h2, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β hβ => by rw [inForms_monomial, hD β hβ]

theorem coeff_inForms (L : Matrix ι ι ℤ) (P : MvPolynomial (Fin m × ι) ℤ) (D : ℕ)
    (hD : ∀ β ∈ P.support, (β.sum fun _ k => k) = D) (γ : Fin m × ι →₀ ℕ) :
    coeff γ (inForms L P) =
      (L.det : ℚ)⁻¹ ^ D * ((coeff γ (substRows L.adjugate P) : ℤ) : ℚ) := by
  rw [inForms_eq L P D hD, coeff_C_mul, coeff_map]
  rfl

/-! ### The index theorem -/

attribute [local instance] Matrix.seminormedAddCommGroup

open Classical in
/-- **The index theorem for a finite family of systems of forms.**  Let `L v` be finitely many
square integer matrices and `ε > 0`.  For `m` large there is, for every multidegree `d`, a
non-zero multihomogeneous integer polynomial in `m` blocks of variables, with coefficients at
most `C ^ ∑ h, d h`, all of whose monomials, in the coordinates of every `L v`, are balanced up
to `ε`.  Its coefficients solve, by Siegel's lemma, the linear equations that say that the
coefficients of the unbalanced monomials vanish after the substitution of the rows of the
adjugate of each `L v`; the unbalanced exponents are few by the Chebyshev count. -/
theorem exists_auxiliary_of_fintype {V : Type*} [Fintype V] [Nonempty ι] (L : V → Matrix ι ι ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
      ∃ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 ∧ IsMultiHomogeneous P d ∧
        (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) ∧
        ∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ := by
  set n := Fintype.card ι with hn
  have hn0 : 0 < n := Fintype.card_pos
  set s := Fintype.card V with hs
  set a : ℕ := (∑ v, ∑ i, ∑ j, ((L v).adjugate i j).natAbs) + 1 with ha
  have ha_le : ∀ v i j, ((L v).adjugate i j).natAbs ≤ a := by
    intro v i j
    refine Nat.le_succ_of_le ?_
    exact (Finset.single_le_sum (f := fun j => ((L v).adjugate i j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, ((L v).adjugate i j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun v => ∑ i, ∑ j, ((L v).adjugate i j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)))
  have hC1 : (1 : ℝ) ≤ ((2 ^ (n + 1) * (n * a) : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ (n + 1) * (n * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  refine ⟨⌈2 * s * n / ε ^ 2⌉₊ + 1, ((2 ^ (n + 1) * (n * a) : ℕ) : ℝ), hC1, ?_⟩
  intro m hm d hd
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
  have hmD : m ≤ ∑ h, d h := by
    calc m = ∑ _h : Fin m, 1 := by simp
      _ ≤ ∑ h, d h := Finset.sum_le_sum fun h _ => hd h
  set T := multiExponents (ι := ι) d with hT
  set U := T.filter fun γ => ¬ IsBalanced ε d γ with hU
  set D := ∑ h, d h with hD
  have hdeg : ∀ β ∈ T, (β.sum fun _ k => k) = D := fun β hβ =>
    sum_eq_of_forall_sum_eq (mem_multiExponents.mp hβ)
  -- a multihomogeneous polynomial that satisfies the equations is balanced in every system
  have key : ∀ P : MvPolynomial (Fin m × ι) ℤ, IsMultiHomogeneous P d →
      (∀ v, ∀ γ ∈ U, coeff γ (substRows (L v).adjugate P) = 0) →
      ∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ := by
    intro P hP heq v γ hγ
    by_contra hbal
    have hPdeg : ∀ β ∈ P.support, (β.sum fun _ k => k) = D := fun β hβ =>
      sum_eq_of_forall_sum_eq (hP β hβ)
    have hP' := isWeightedHomogeneous_substRows ((isMultiHomogeneous_iff P d).mp hP)
      (L v).adjugate
    have hne : coeff γ (substRows (L v).adjugate P) ≠ 0 := by
      intro h0
      apply mem_support_iff.mp hγ
      rw [coeff_inForms (L v) P D hPdeg, h0, Int.cast_zero, mul_zero]
    have hγT : γ ∈ T := mem_multiExponents.mpr fun h => by
      rw [← weight_blockWeight_apply]
      exact congrFun (hP' hne) h
    exact hne (heq v γ (Finset.mem_filter.mpr ⟨hγT, hbal⟩))
  obtain ⟨γ₀, hγ₀⟩ := multiExponents_nonempty (ι := ι) d
  by_cases hcard : Fintype.card (V × U) = 0
  · -- there is no equation: a monomial will do
    have hmono : IsMultiHomogeneous (monomial γ₀ (1 : ℤ)) d := by
      intro γ hγ h
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hγ
      rw [hγ]
      exact mem_multiExponents.mp hγ₀ h
    refine ⟨monomial γ₀ 1, ?_, hmono, ?_, ?_⟩
    · exact fun h => one_ne_zero (monomial_eq_zero.mp h)
    · intro γ
      rw [coeff_monomial]
      split_ifs
      · rw [Int.cast_one, abs_one]
        exact one_le_pow₀ hC1
      · rw [Int.cast_zero, abs_zero]
        positivity
    · refine key _ hmono ?_
      intro v γ hγ
      exact ((Fintype.card_eq_zero_iff.mp hcard).false (v, ⟨γ, hγ⟩)).elim
  · -- Siegel's lemma for the coefficients
    have hpos : 0 < Fintype.card (V × U) := Nat.pos_of_ne_zero hcard
    let A : Matrix (V × U) T ℤ := fun e β =>
      coeff e.2.1 (substRows (L e.1).adjugate (monomial β.1 1))
    have hcardE : Fintype.card (V × U) = s * U.card := by
      rw [Fintype.card_prod, Fintype.card_coe]
    have hcardT : Fintype.card T = T.card := Fintype.card_coe T
    have h8 : 8 * (s * U.card) ≤ T.card := by
      have hm0 : (0 : ℝ) < 4 * ε ^ 2 * m := by
        have : (0 : ℝ) < m := by exact_mod_cast hm1
        positivity
      have h1 : (U.card : ℝ) * (4 * ε ^ 2 * m) ≤ n * T.card := by
        have h := card_filter_not_isBalanced_le (ι := ι) hε d hd
        rw [div_mul_eq_mul_div, le_div_iff₀ hm0] at h
        exact h
      have h2 : (2 * s * n : ℝ) ≤ ε ^ 2 * m := by
        have h := (Nat.le_ceil (2 * s * n / ε ^ 2 : ℝ)).trans
          (show ((⌈2 * s * n / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ m by
            exact_mod_cast le_trans (Nat.le_add_right _ 1) hm)
        rw [div_le_iff₀ (by positivity)] at h
        linarith
      have h3 : (8 * (s * U.card) : ℝ) * n ≤ T.card * n := by
        calc (8 * (s * U.card) : ℝ) * n = U.card * (4 * (2 * s * n)) := by ring
          _ ≤ U.card * (4 * (ε ^ 2 * m)) := by gcongr
          _ = U.card * (4 * ε ^ 2 * m) := by ring
          _ ≤ n * T.card := h1
          _ = T.card * n := by ring
      have h4 : (8 * (s * U.card) : ℝ) ≤ T.card :=
        le_of_mul_le_mul_right h3 (by exact_mod_cast hn0)
      exact_mod_cast h4
    have hlt : Fintype.card (V × U) < Fintype.card T := by
      rw [hcardE] at hpos ⊢
      rw [hcardT]
      omega
    obtain ⟨t, ht0, hAt, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hpos
    have hA : ‖A‖ ≤ ((n * a : ℕ) : ℝ) ^ D := by
      refine (Matrix.norm_le_iff (by positivity)).mpr fun e β => ?_
      have h1 := natAbs_coeff_le_coeffSum (substRows (L e.1).adjugate (monomial β.1 1)) e.2.1
      have h2 := coeffSum_substRows_monomial_le (m := m) (L e.1).adjugate a (ha_le e.1) β.1
      rw [hdeg β.1 β.2] at h2
      have h3 : (A e β).natAbs ≤ (n * a) ^ D := h1.trans h2
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h3
    have hT1 : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast hpos.trans hlt
    have hbase : (1 : ℝ) ≤ Fintype.card T * max 1 ‖A‖ :=
      one_le_mul_of_one_le_of_one_le hT1 (le_max_left _ _)
    have hexp : (Fintype.card (V × U) : ℝ) / (Fintype.card T - Fintype.card (V × U)) ≤ 1 := by
      have h2 : 2 * Fintype.card (V × U) ≤ Fintype.card T := by
        rw [hcardE, hcardT]
        omega
      have h2' : (2 * Fintype.card (V × U) : ℝ) ≤ Fintype.card T := by exact_mod_cast h2
      have h3 : (0 : ℝ) < Fintype.card (V × U) := by exact_mod_cast hpos
      rw [div_le_one (by linarith)]
      linarith
    have htle : ‖t‖ ≤ ((2 ^ (n + 1) * (n * a) : ℕ) : ℝ) ^ D := by
      calc ‖t‖ ≤ (Fintype.card T * max 1 ‖A‖) ^
            ((Fintype.card (V × U) : ℝ) / (Fintype.card T - Fintype.card (V × U))) := htn
        _ ≤ (Fintype.card T * max 1 ‖A‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hexp
        _ = Fintype.card T * max 1 ‖A‖ := Real.rpow_one _
        _ ≤ ((2 ^ (n + 1) : ℕ) : ℝ) ^ D * ((n * a : ℕ) : ℝ) ^ D := by
            refine mul_le_mul ?_ (max_le ?_ hA) (by positivity) (by positivity)
            · rw [hcardT]
              have h1 : T.card ≤ (2 ^ (n + 1)) ^ D := by
                refine (card_multiExponents_le (ι := ι) d).trans ?_
                rw [← pow_mul]
                refine Nat.pow_le_pow_right (by norm_num) ?_
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
                calc m * n + D ≤ D * n + D := by gcongr
                  _ = (n + 1) * D := by ring
              exact_mod_cast h1
            · refine one_le_pow₀ ?_
              have : 1 ≤ n * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
              exact_mod_cast this
        _ = ((2 ^ (n + 1) * (n * a) : ℕ) : ℝ) ^ D := by
            rw [← mul_pow]
            push_cast
            ring
    -- the polynomial with the coefficients `t`
    let P : MvPolynomial (Fin m × ι) ℤ := ∑ β : T, monomial β.1 (t β)
    have hcoeff : ∀ β : T, coeff β.1 P = t β := by
      intro β
      simp only [P, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single β]
      · simp
      · intro β' _ hne
        exact if_neg fun h => hne (Subtype.ext h)
      · intro h
        exact absurd (Finset.mem_univ β) h
    have hsupp : ∀ γ, coeff γ P ≠ 0 → γ ∈ T := by
      intro γ hγ
      by_contra hγT
      apply hγ
      simp only [P, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun β _ => if_neg fun (h : β.1 = γ) => hγT (h ▸ β.2)
    have hPhom : IsMultiHomogeneous P d := fun γ hγ h =>
      mem_multiExponents.mp (hsupp γ (mem_support_iff.mp hγ)) h
    refine ⟨P, ?_, hPhom, ?_, ?_⟩
    · obtain ⟨β, hβ⟩ : ∃ β, t β ≠ 0 := Function.ne_iff.mp ht0
      intro hP0
      apply hβ
      rw [← hcoeff β, hP0, coeff_zero]
    · intro γ
      by_cases hγ : γ ∈ T
      · have h := norm_le_pi_norm t ⟨γ, hγ⟩
        rw [Int.norm_eq_abs] at h
        rw [show coeff γ P = t ⟨γ, hγ⟩ from hcoeff ⟨γ, hγ⟩]
        exact h.trans htle
      · have h0 : coeff γ P = 0 := by
          by_contra h
          exact hγ (hsupp γ h)
        rw [h0, Int.cast_zero, abs_zero]
        positivity
    · refine key P hPhom ?_
      intro v γ hγ
      have h1 : coeff γ (substRows (L v).adjugate P) = (A.mulVec t) (v, ⟨γ, hγ⟩) := by
        simp only [P, map_sum, coeff_sum, Matrix.mulVec, dotProduct, A]
        refine Finset.sum_congr rfl fun β _ => ?_
        have h2 : (monomial β.1 (t β) : MvPolynomial (Fin m × ι) ℤ) = t β • monomial β.1 1 := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [h2, map_smul, coeff_smul, smul_eq_mul, mul_comm]
      rw [h1, hAt]
      rfl

/-- **Index theorem.** For `ε > 0` and `m` large there is, for every multidegree `d`, a non-zero
multihomogeneous integer polynomial with coefficients at most `C ^ ∑ h, d h` all of whose
monomials, in the coordinates of the forms of every place, are balanced up to `ε`. -/
theorem exists_auxiliary {K : Type*} [Field K] [NumberField K]
    {S : Finset (NumberField.FinitePlace K)} [Nonempty ι] (L : Place K S → Matrix ι ι ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
      ∃ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 ∧ IsMultiHomogeneous P d ∧
        (∀ γ, |((P.coeff γ : ℤ) : ℝ)| ≤ C ^ ∑ h, d h) ∧
        ∀ v, ∀ γ ∈ (inForms (L v) P).support, IsBalanced ε d γ :=
  exists_auxiliary_of_fintype L hε

end SUnitEquation
