import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedDiagram
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Division in one internal variable

A polynomial in one internal variable over the external polynomials whose top coefficient is a
non-zero rational divides with remainder. Quotient and remainder are linear over the external
polynomials and keep the total degree, so the quotient ring by such a polynomial is free on the
small powers of the variable, as a graded module.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {σ : Type}

/-- The polynomials in one internal variable. -/
abbrev OneMarkRing (σ : Type) : Type := MvPolynomial PUnit (MvPolynomial σ ℚ)

/-- A polynomial in the internal variable as one in a single variable. -/
def toUnivariate : OneMarkRing σ ≃ₐ[MvPolynomial σ ℚ] Polynomial (MvPolynomial σ ℚ) :=
  uniqueAlgEquiv _ PUnit

lemma coeff_toUnivariate (v : OneMarkRing σ) (i : ℕ) :
    (toUnivariate v).coeff i = v.coeff (Finsupp.single default i) :=
  coeff_uniqueAlgEquiv _ v i

lemma toUnivariate_X : toUnivariate (X PUnit.unit : OneMarkRing σ) = Polynomial.X := by
  simp [toUnivariate]

lemma toUnivariate_C (r : MvPolynomial σ ℚ) : toUnivariate (C r) = Polynomial.C r := by
  simp [toUnivariate]

/-- Every coefficient has the degree that makes the whole of degree `D`, the variable having
degree `2`. -/
def HasUnivariateDegree (u : Polynomial (MvPolynomial σ ℚ)) (D : ℤ) : Prop :=
  ∀ i : ℕ, HasDegree (u.coeff i) (D - 2 * i)

lemma hasTotalDegree_iff_toUnivariate {v : OneMarkRing σ} {D : ℤ} :
    HasTotalDegree v D ↔ HasUnivariateDegree (toUnivariate v) D := by
  constructor
  · intro h i m hm
    rw [coeff_toUnivariate] at hm
    have := h _ _ hm
    rw [Finsupp.degree_single] at this
    omega
  · intro h a m hm
    rw [Finsupp.unique_single a] at hm ⊢
    have := h (a default) m (by rwa [coeff_toUnivariate])
    rw [Finsupp.degree_single]
    omega

variable {q : Polynomial (MvPolynomial σ ℚ)} {d : ℕ}

lemma exists_homogeneous_division_X_pow (hq : q.Monic) (hd : q.natDegree = d)
    (hdeg : HasUnivariateDegree q (2 * d)) (m : ℕ) :
    ∃ r k : Polynomial (MvPolynomial σ ℚ), HasUnivariateDegree r (2 * m) ∧
      HasUnivariateDegree k (2 * m - 2 * d) ∧ r.degree < d ∧ r + q * k = Polynomial.X ^ m := by
  induction m with
  | zero =>
    by_cases h0 : d = 0
    · subst h0
      refine ⟨0, 1, fun i => by simpa using HasDegree.zero _, fun i => ?_, ?_, ?_⟩
      · by_cases hi : i = 0
        · subst hi
          simpa using HasDegree.one
        · rw [Polynomial.coeff_one, if_neg hi]
          exact HasDegree.zero _
      · exact WithBot.bot_lt_coe _
      · rw [hq.natDegree_eq_zero.1 hd]
        simp
    · refine ⟨1, 0, fun i => ?_, fun i => by simpa using HasDegree.zero _, ?_, by simp⟩
      · by_cases hi : i = 0
        · subst hi
          simpa using HasDegree.one
        · rw [Polynomial.coeff_one, if_neg hi]
          exact HasDegree.zero _
      · exact (Polynomial.degree_one_le).trans_lt (by exact_mod_cast Nat.pos_of_ne_zero h0)
  | succ m ih =>
    obtain ⟨r, k, hr, hk, hlt, he⟩ := ih
    by_cases h0 : d = 0
    · subst h0
      have hr0 : r = 0 := Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hlt)
      refine ⟨0, Polynomial.X * k, fun i => by simpa using HasDegree.zero _, ?_,
        WithBot.bot_lt_coe _, ?_⟩
      · intro i
        cases i with
        | zero => simpa using HasDegree.zero _
        | succ i =>
          rw [Polynomial.coeff_X_mul]
          exact (hk i).congr (by push_cast; ring)
      · rw [hr0, zero_add] at he
        rw [zero_add, pow_succ, ← he]
        ring
    · set t := r.coeff (d - 1) with ht
      refine ⟨Polynomial.X * r - Polynomial.C t * q, Polynomial.X * k + Polynomial.C t, ?_, ?_,
        ?_, ?_⟩
      · intro i
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have h₂ : HasDegree (t * q.coeff i) (2 * (↑(m + 1) : ℤ) - 2 * i) :=
          ((hr (d - 1)).mul (hdeg i)).congr (by push_cast; omega)
        cases i with
        | zero => simpa using h₂.neg
        | succ i =>
          rw [Polynomial.coeff_X_mul]
          exact ((hr i).congr (by push_cast; ring)).sub h₂
      · intro i
        rw [Polynomial.coeff_add]
        cases i with
        | zero =>
          simpa using (hr (d - 1)).congr (e := 2 * ((m : ℤ) + 1) - 2 * d) (by omega)
        | succ i =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero i), add_zero]
          exact (hk i).congr (by push_cast; ring)
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro i hi
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Polynomial.coeff_X_mul]
        rcases eq_or_lt_of_le hi with h | h
        · rw [show j = d - 1 by omega, show d - 1 + 1 = q.natDegree by omega, hq.coeff_natDegree,
            mul_one, ← ht, sub_self]
        · rw [(Polynomial.degree_lt_iff_coeff_zero _ _).1 hlt j (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
      · rw [pow_succ, ← he]
        ring

/-- Division of a homogeneous polynomial by a homogeneous monic one gives homogeneous results. -/
lemma hasUnivariateDegree_divByMonic (hq : q.Monic) (hd : q.natDegree = d)
    (hdeg : HasUnivariateDegree q (2 * d)) {u : Polynomial (MvPolynomial σ ℚ)} {D : ℤ}
    (hu : HasUnivariateDegree u D) :
    HasUnivariateDegree (u %ₘ q) D ∧ HasUnivariateDegree (u /ₘ q) (D - 2 * d) := by
  choose r k hr hk hlt he using exists_homogeneous_division_X_pow hq hd hdeg
  have key : (u /ₘ q) = ∑ i ∈ u.support, Polynomial.C (u.coeff i) * k i ∧
      u %ₘ q = ∑ i ∈ u.support, Polynomial.C (u.coeff i) * r i := by
    refine Polynomial.div_modByMonic_unique _ _ hq ⟨?_, ?_⟩
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_rhs => rw [u.as_sum_support_C_mul_X_pow]
      exact Finset.sum_congr rfl fun i _ => by rw [← he i]; ring
    · rw [Polynomial.degree_eq_natDegree hq.ne_zero, hd]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff
        (WithBot.bot_lt_coe d)).2 fun i _ => lt_of_le_of_lt ?_ (hlt i))
      exact (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le le_rfl).trans
        (zero_add _).le)
  refine ⟨key.2 ▸ fun j => ?_, key.1 ▸ fun j => ?_⟩ <;> rw [Polynomial.finsetSum_coeff] <;>
    refine Finset.sum_induction _ (HasDegree · _) (fun _ _ => HasDegree.add) (HasDegree.zero _)
      fun i _ => ?_ <;> rw [Polynomial.coeff_C_mul]
  · exact ((hu i).mul (hr i j)).congr (by ring)
  · exact ((hu i).mul (hk i j)).congr (by ring)

/-- A divisor in one internal variable: of degree `d` in it, with a non-zero rational as top
coefficient, and homogeneous. -/
structure Divisor (σ : Type) (d : ℕ) where
  /-- The polynomial. -/
  poly : OneMarkRing σ
  /-- The inverse of the top coefficient. -/
  scalar : ℚ
  scalar_ne_zero : scalar ≠ 0
  monic : (toUnivariate (C (C scalar) * poly)).Monic
  natDegree_eq : (toUnivariate (C (C scalar) * poly)).natDegree = d
  hasTotalDegree : HasTotalDegree poly (2 * d)

namespace Divisor

variable (P : Divisor σ d)

/-- The monic multiple of a divisor, in a single variable. -/
def monicPoly : Polynomial (MvPolynomial σ ℚ) := toUnivariate (C (C P.scalar) * P.poly)

lemma monicPoly_monic : P.monicPoly.Monic := P.monic

lemma natDegree_monicPoly : P.monicPoly.natDegree = d := P.natDegree_eq

lemma monicPoly_degree : HasUnivariateDegree P.monicPoly (2 * d) :=
  hasTotalDegree_iff_toUnivariate.1 (((hasTotalDegree_C P.scalar).mul P.hasTotalDegree).congr
    (zero_add _))

/-- The remainder, by its coefficients at the powers below the degree. -/
def rem : OneMarkRing σ →ₗ[MvPolynomial σ ℚ] (Fin d → MvPolynomial σ ℚ) :=
  LinearMap.pi fun i => Polynomial.lcoeff _ (i : ℕ) ∘ₗ Polynomial.modByMonicHom P.monicPoly ∘ₗ
    toUnivariate.toLinearMap

lemma rem_apply (v : OneMarkRing σ) (i : Fin d) :
    P.rem v i = (toUnivariate v %ₘ P.monicPoly).coeff i := rfl

variable (σ d) in
/-- A polynomial of degree below `d` from its coefficients. -/
def ofCoeffs : (Fin d → MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] OneMarkRing σ :=
  Fintype.linearCombination (MvPolynomial σ ℚ) fun i : Fin d => X PUnit.unit ^ (i : ℕ)

lemma toUnivariate_ofCoeffs (u : Fin d → MvPolynomial σ ℚ) :
    toUnivariate (ofCoeffs σ d u) = ∑ i, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ) := by
  simp [ofCoeffs, Fintype.linearCombination_apply, map_sum, map_pow, toUnivariate_X,
    Polynomial.smul_eq_C_mul]

lemma ofCoeffs_single (i : Fin d) :
    ofCoeffs σ d (Pi.single i 1) = X PUnit.unit ^ (i : ℕ) := by
  simp [ofCoeffs, Fintype.linearCombination_apply_single]

lemma degree_ofCoeffs_lt (u : Fin d → MvPolynomial σ ℚ) :
    (toUnivariate (ofCoeffs σ d u)).degree < d := by
  rw [toUnivariate_ofCoeffs]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff
    (WithBot.bot_lt_coe d)).2 fun i _ => lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_)
  exact WithBot.coe_lt_coe.2 i.2

lemma rem_ofCoeffs (u : Fin d → MvPolynomial σ ℚ) : P.rem (ofCoeffs σ d u) = u := by
  funext i
  rw [rem_apply, (Polynomial.modByMonic_eq_self_iff P.monicPoly_monic).2, toUnivariate_ofCoeffs,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
  · simp
  · rw [Polynomial.degree_eq_natDegree P.monicPoly_monic.ne_zero]
    exact lt_of_lt_of_le (degree_ofCoeffs_lt u) (by rw [show P.monicPoly.natDegree = d from
      P.natDegree_monicPoly])

lemma toUnivariate_ofCoeffs_rem (v : OneMarkRing σ) :
    toUnivariate (ofCoeffs σ d (P.rem v)) = toUnivariate v %ₘ P.monicPoly := by
  have hlt : (toUnivariate v %ₘ P.monicPoly).degree < d := by
    have := Polynomial.degree_modByMonic_lt (toUnivariate v) P.monicPoly_monic
    rwa [Polynomial.degree_eq_natDegree P.monicPoly_monic.ne_zero, P.natDegree_monicPoly] at this
  ext1 k
  rw [toUnivariate_ofCoeffs, Polynomial.finsetSum_coeff]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [rem_apply]
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
    · simp
  · rw [(Polynomial.degree_lt_iff_coeff_zero _ _).1 hlt k (by omega)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

/-- The quotient by a divisor. -/
def quot : OneMarkRing σ →ₗ[MvPolynomial σ ℚ] OneMarkRing σ where
  toFun v := C (C P.scalar) * toUnivariate.symm (toUnivariate v /ₘ P.monicPoly)
  map_add' u v := by
    rw [← mul_add, ← map_add toUnivariate.symm, map_add]
    congr 2
    refine (Polynomial.div_modByMonic_unique _ ((toUnivariate u %ₘ P.monicPoly) +
      (toUnivariate v %ₘ P.monicPoly)) P.monicPoly_monic ⟨?_, ?_⟩).1
    · conv_rhs => rw [← Polynomial.modByMonic_add_div (toUnivariate u) P.monicPoly,
        ← Polynomial.modByMonic_add_div (toUnivariate v) P.monicPoly]
      ring
    · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt _ P.monicPoly_monic)
          (Polynomial.degree_modByMonic_lt _ P.monicPoly_monic))
  map_smul' c v := by
    rw [RingHom.id_apply, ← mul_smul_comm, ← map_smul toUnivariate.symm, map_smul]
    congr 2
    refine (Polynomial.div_modByMonic_unique _ (c • (toUnivariate v %ₘ P.monicPoly))
        P.monicPoly_monic
      ⟨?_, ?_⟩).1
    · rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div]
    · exact lt_of_le_of_lt (Polynomial.degree_smul_le _ _)
        (Polynomial.degree_modByMonic_lt _ P.monicPoly_monic)

lemma mul_quot (v : OneMarkRing σ) : P.poly * P.quot v = v - ofCoeffs σ d (P.rem v) := by
  apply toUnivariate.injective
  rw [map_sub, toUnivariate_ofCoeffs_rem, eq_sub_iff_add_eq, add_comm]
  have h : P.poly * P.quot v =
      C (C P.scalar) * P.poly * toUnivariate.symm (toUnivariate v /ₘ P.monicPoly) := by
    rw [quot, LinearMap.coe_mk, AddHom.coe_mk]
    exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm
  rw [h, map_mul, AlgEquiv.apply_symm_apply]
  exact Polynomial.modByMonic_add_div _ _

lemma poly_ne_zero : P.poly ≠ 0 := fun h => P.monicPoly_monic.ne_zero (by simp [monicPoly, h])

lemma rem_mul (v : OneMarkRing σ) : P.rem (P.poly * v) = 0 := by
  funext i
  have h : toUnivariate (P.poly * v) =
      P.monicPoly * toUnivariate (C (C P.scalar⁻¹) * v) := by
    rw [monicPoly, ← map_mul]
    congr 1
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, mul_inv_cancel₀ P.scalar_ne_zero, map_one,
      map_one, one_mul]
  rw [rem_apply, h, Polynomial.modByMonic_eq_zero_iff_dvd P.monicPoly_monic |>.2
      (dvd_mul_right _ _)]
  simp

lemma quot_mul (v : OneMarkRing σ) : P.quot (P.poly * v) = v :=
  mul_left_cancel₀ P.poly_ne_zero (by rw [mul_quot, rem_mul, map_zero, sub_zero])

lemma hasDegree_rem {v : OneMarkRing σ} {D : ℤ} (hv : HasTotalDegree v D) (i : Fin d) :
    HasDegree (P.rem v i) (D - 2 * (i : ℕ)) :=
  (hasUnivariateDegree_divByMonic P.monicPoly_monic P.natDegree_monicPoly P.monicPoly_degree
    (hasTotalDegree_iff_toUnivariate.1 hv)).1 i

lemma hasTotalDegree_quot {v : OneMarkRing σ} {D : ℤ} (hv : HasTotalDegree v D) :
    HasTotalDegree (P.quot v) (D - 2 * d) := by
  have h := (hasUnivariateDegree_divByMonic P.monicPoly_monic P.natDegree_monicPoly
      P.monicPoly_degree
    (hasTotalDegree_iff_toUnivariate.1 hv)).2
  refine ((hasTotalDegree_C P.scalar).mul
    (hasTotalDegree_iff_toUnivariate.2 ?_)).congr (zero_add _)
  rwa [AlgEquiv.apply_symm_apply]

end Divisor

end Canon.LinkHomology.KhovanovRozansky
