import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonExpansion
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gaussian series in the Cartan elements

A series in `ℏ` with polynomial coefficients of degree at most twice the power of `ℏ`, read at a
commuting family of Cartan elements, is the sum of the monomials in the family with series
coefficients, and evaluation of the polynomials at numbers is the same sum of numbers. We apply
this to the series `K γ exp (c ℏ ∑ C i j H i H j)`, of which the Cartan part of the ribbon element
is one, in the elements of the fundamental weights, and to `K γ` in the `d j H j`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 4.13.

## Main definitions

* `Canon.FormalQuantumGroup.gaussCartan`: the series `K γ exp (c ℏ ∑ C i j H i H j)`.

## Main results

* `Canon.FormalQuantumGroup.exists_gaussCartan_expansion`: its expansion, with the values of the
  coefficients at a point.
* `Canon.FormalQuantumGroup.hasAdicSum_K_two_smul`: `K (2 μ)` in the Cartan monomials.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [Field k]

section Monomial

variable {A : Type*} [Ring A] [Algebra k A]

/-- The algebra map from polynomials given by monomials that multiply by adding exponents. -/
def monomialHom (g : (I → ℕ) → A) (h0 : g 0 = 1) (hg : ∀ m l, g (m + l) = g m * g l) :
    MvPolynomial I k →ₐ[k] A :=
  AddMonoidAlgebra.lift k A (I →₀ ℕ)
    { toFun := fun e ↦ g ⇑e.toAdd
      map_one' := h0
      map_mul' := fun e e' ↦ by rw [toAdd_mul, Finsupp.coe_add, hg] }

variable {g : (I → ℕ) → A} {h0 : g 0 = 1} {hg : ∀ m l, g (m + l) = g m * g l}

omit [Fintype I] in
theorem monomialHom_monomial (e : I →₀ ℕ) (c : k) :
    monomialHom g h0 hg (MvPolynomial.monomial e c) = c • g ⇑e :=
  AddMonoidAlgebra.lift_single _ _ _

omit [Fintype I] in
theorem monomialHom_X [DecidableEq I] (i : I) :
    monomialHom g h0 hg (MvPolynomial.X (R := k) i) = g (Pi.single i 1) := by
  rw [MvPolynomial.X, monomialHom_monomial, one_smul, Finsupp.single_eq_pi_single]

/-- The value at a polynomial is the sum of its coefficients times the monomials, over any finite
set of exponents that contains those of the polynomial. -/
theorem monomialHom_eq_sum (P : MvPolynomial I k) {s : Finset (I → ℕ)}
    (hs : ∀ e ∈ P.support, ⇑e ∈ s) :
    monomialHom g h0 hg P =
      ∑ κ ∈ s, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm κ) P • g κ := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  simp only [monomialHom_monomial]
  rw [← Finset.sum_subset (s₁ := P.support.image fun e : I →₀ ℕ ↦ (e : I → ℕ)) (s₂ := s)
    (Finset.image_subset_iff.2 hs) fun κ _ hκ ↦ by
      rw [MvPolynomial.notMem_support_iff.1 fun h ↦
        hκ (Finset.mem_image.2 ⟨_, h, by simp⟩), zero_smul],
    Finset.sum_image fun e _ e' _ h ↦ DFunLike.coe_injective h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

end Monomial

/-- The coefficient series of an exponent. -/
def exponentCoeff (R : PowerSeries (MvPolynomial I k)) (κ : I → ℕ) : PowerSeries k :=
  PowerSeries.mk fun p ↦ MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm κ) (coeff p R)

/-- The exponents of total at most `m`. -/
def exponentBox [DecidableEq I] (m : ℕ) : Finset (I → ℕ) :=
  ((Finset.range (m + 1)).biUnion fun p ↦ Finset.univ.piAntidiag p)

theorem mem_exponentBox [DecidableEq I] {m : ℕ} {κ : I → ℕ} :
    κ ∈ exponentBox m ↔ ∑ i, κ i ≤ m := by
  simp [exponentBox, Finset.mem_piAntidiag]

/-- In bounded degree the exponents of a polynomial lie in the box. -/
theorem mem_exponentBox_of_mem_support [DecidableEq I] {P : MvPolynomial I k} {m : ℕ}
    (hP : P.totalDegree ≤ m) {e : I →₀ ℕ} (he : e ∈ P.support) : ⇑e ∈ exponentBox m := by
  refine mem_exponentBox.2 ?_
  have := (MvPolynomial.le_totalDegree he).trans hP
  rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at this

variable {R : PowerSeries (MvPolynomial I k)} (hR : ∀ p, (coeff p R).totalDegree ≤ 2 * p)

include hR in
/-- The series of an exponent is divisible by half its total. -/
theorem X_pow_dvd_squareParameter_exponentCoeff (κ : I → ℕ) :
    (X : PowerSeries k) ^ (∑ i, κ i) ∣ HAdic.squareParameter (k := k) (exponentCoeff R κ) := by
  classical
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  rw [HAdic.coeff_squareParameter, exponentCoeff, coeff_mk]
  split_ifs with h
  · by_contra hne
    have := mem_exponentBox.1 (mem_exponentBox_of_mem_support (hR (m / 2))
      (MvPolynomial.mem_support_iff.2 hne))
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at this
    omega
  · rfl

include hR in
/-- The values of the coefficients at a point sum to the series of the values. -/
theorem hasAdicSum_exponentCoeff_eval (a : I → k) :
    HasAdicSum (X : PowerSeries k) (fun κ ↦ exponentCoeff R κ * C (∏ i, a i ^ κ i))
      (PowerSeries.map (MvPolynomial.eval a) R) := fun N ↦ by
  classical
  refine ⟨exponentBox (2 * N), fun s hs ↦ ?_⟩
  obtain ⟨y, hy⟩ : (X : PowerSeries k) ^ N ∣ PowerSeries.map (MvPolynomial.eval a) R -
      ∑ κ ∈ s, exponentCoeff R κ * C (∏ i, a i ^ κ i) := by
    refine X_pow_dvd_iff.2 fun p hp ↦ ?_
    simp only [map_sub, map_sum, PowerSeries.coeff_map, coeff_mul_C, exponentCoeff, coeff_mk]
    rw [MvPolynomial.eval_eq', ← Finset.sum_subset
      (s₁ := (coeff p R).support.image fun e : I →₀ ℕ ↦ (e : I → ℕ)) (s₂ := s), Finset.sum_image
      fun e _ e' _ h ↦ DFunLike.coe_injective h, sub_eq_zero]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp
    · refine Finset.image_subset_iff.2 fun e he ↦ hs ?_
      exact mem_exponentBox_of_mem_support ((hR p).trans (by omega)) he
    · intro κ _ hκ
      rw [MvPolynomial.notMem_support_iff.1 fun h ↦
        hκ (Finset.mem_image.2 ⟨_, h, by simp⟩), zero_mul]
  exact ⟨y, by simpa using hy⟩

variable [CharZero k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {g : (I → ℕ) → FormalQuantumGroup a d} {h0 : g 0 = 1} {hg : ∀ m l, g (m + l) = g m * g l}

include hR in
omit [CharZero k] in
/-- A series with the values of the polynomials as coefficients is the sum of the monomials. -/
theorem hasAdicSum_exponentCoeff (v : PowerSeries (Free I k))
    (hv : ∀ p, mk a d (C (coeff p v)) = monomialHom g h0 hg (coeff p R)) :
    HasAdicSum (X : PowerSeries k) (fun κ ↦ exponentCoeff R κ • g κ) (mk a d v) := fun N ↦ by
  classical
  refine ⟨exponentBox (2 * N), fun s hs ↦ ?_⟩
  obtain ⟨w, hw⟩ := CoreClosure.exists_sub_sum_eq v N
  rw [sub_eq_iff_eq_add'] at hw
  have hc : ∀ κ, (X : PowerSeries k) ^ N ∣ exponentCoeff R κ -
      ∑ p ∈ Finset.range N, X ^ p * C (coeff p (exponentCoeff R κ)) := fun κ ↦ by
    obtain ⟨z, hz⟩ := CoreClosure.exists_sub_sum_eq (exponentCoeff R κ) N
    exact ⟨z, hz⟩
  choose z hz using hc
  refine ⟨mk a d w - ∑ κ ∈ s, z κ • g κ, ?_⟩
  have e1 : mk a d v = ∑ p ∈ Finset.range N,
      ∑ κ ∈ s, ((X : PowerSeries k) ^ p * C (coeff p (exponentCoeff R κ))) • g κ +
        (X : PowerSeries k) ^ N • mk a d w := by
    conv_lhs => rw [hw]
    rw [map_add, map_sum, mk_X_pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [mk_X_pow_mul, hv, monomialHom_eq_sum _ (s := s) fun e he ↦
      hs (mem_exponentBox_of_mem_support ((hR p).trans (by omega)) he), Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [mul_smul, exponentCoeff, coeff_mk]
    congr 1
    rw [← algebraMap_smul (PowerSeries k), PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [Finset.sum_comm] at e1
  rw [e1, smul_sub, Finset.smul_sum]
  simp only [smul_smul, ← hz, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  abel

section Exp

omit [Fintype I] [CharZero k] in
/-- The exponentials of two polynomials of degree at most two multiply in bounded degree. -/
theorem totalDegree_coeff_expSeries_mul {P Q : MvPolynomial I k} (hP : P.totalDegree ≤ 2)
    (hQ : Q.totalDegree ≤ 2) (p : ℕ) :
    (coeff p (expSeries (k := k) P * expSeries (k := k) Q)).totalDegree ≤ 2 * p := by
  have h : ∀ {P : MvPolynomial I k}, P.totalDegree ≤ 2 → ∀ q,
      (coeff q (expSeries (k := k) P)).totalDegree ≤ 2 * q := fun {P} hP q ↦ by
    rw [expSeries, coeff_mk]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans (by
        rw [mul_comm 2]; exact Nat.mul_le_mul_left q hP))
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have := h hP q.1
  have := h hQ q.2
  omega

omit [Fintype I] [CharZero k] in
/-- Evaluating the exponential of a polynomial. -/
theorem map_eval_expSeries (b : I → k) (P : MvPolynomial I k) :
    PowerSeries.map (MvPolynomial.eval b) (expSeries (k := k) P) =
      (QuantumGroup.formalExp (MvPolynomial.eval b P) : PowerSeries k) := by
  ext p
  simp [expSeries, QuantumGroup.formalExp, coeff_rescale, MvPolynomial.smul_eval, mul_comm]

omit [Fintype I] [CharZero k] in
/-- Series with corresponding exponents have corresponding coefficients. -/
theorem mk_C_coeff_expSeries_mul {x y : Free I k} {P Q : MvPolynomial I k}
    (hx : constClass a d x = monomialHom g h0 hg P) (hy : constClass a d y = monomialHom g h0 hg Q)
    (p : ℕ) : mk a d (C (coeff p (expSeries (k := k) x * expSeries (k := k) y))) =
      monomialHom g h0 hg (coeff p (expSeries (k := k) P * expSeries (k := k) Q)) := by
  change constClass a d _ = _
  simp [coeff_mul, expSeries, hx, hy]

end Exp

section Gauss

variable [DecidableEq I] (D : CartanDatum I) (d)

/-- The series `K γ exp (c ℏ ∑ C i j H i H j)` of the Cartan part, with `C` inverse to the Gram
matrix of the coroots. -/
def gaussCartan (γ : I →₀ ℤ) (c : k) : FormalQuantumGroup D.a d :=
  K D.a d γ * mk D.a d (expSeries (k := k)
    (c • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • (freeH i * freeH j)))

variable {D d}

omit [CharZero k] in
/-- The expansion of `K γ exp (c ℏ ∑ C i j H i H j)` in the monomials in the elements of the
fundamental weights. At the point `-μ_i d_i` its coefficients give
`exp (ℏ (c (μ, μ) - (γ, μ) / 2))`. -/
theorem exists_gaussCartan_expansion (hd : ∀ i, (d i : k) = D.d i)
    (hdet : IsUnit (gramMatrix D.a d).det) (γ : I →₀ ℤ) (c : k) :
    ∃ e : (I → ℕ) → PowerSeries k,
      HasAdicSum (X : PowerSeries k) (fun κ ↦ e κ • fundamentalMonomial D d κ)
        (gaussCartan d D γ c) ∧
      (∀ κ, (X : PowerSeries k) ^ (∑ i, κ i) ∣ HAdic.squareParameter (k := k) (e κ)) ∧
      ∀ μ : I →₀ ℤ, HasAdicSum (X : PowerSeries k)
        (fun κ ↦ e κ * C (∏ i, (-((μ i : k) * d i)) ^ κ i))
        (QuantumGroup.formalExp
          (c * (D.form μ μ : k) - algebraMap ℚ k (1 / 2) * (D.form γ μ : k)) : PowerSeries k) := by
  set Y : I → MvPolynomial I k := fun j ↦ ∑ i, gramMatrix D.a d j i • MvPolynomial.X i with hY
  set P : MvPolynomial I k := ∑ j, ((γ j : k) * half d j) • Y j with hP
  set Q : MvPolynomial I k := c • ∑ i, ∑ j, (gramMatrix D.a d)⁻¹ i j • (Y i * Y j) with hQ
  have hhom : ∀ j, monomialHom (fundamentalMonomial D d) fundamentalMonomial_zero
      fundamentalMonomial_add (Y j) = H D.a d j := fun j ↦ by
    simp only [hY, map_sum, map_smul, monomialHom_X, fundamentalMonomial_single, fundamentalH,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  have hY1 : ∀ j, (Y j).totalDegree ≤ 1 := fun j ↦
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X i).le)
  have hP2 : P.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans ((hY1 j).trans one_le_two))
  have hQ2 : Q.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ ↦ (MvPolynomial.totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun j _ ↦ (MvPolynomial.totalDegree_smul_le _ _).trans
          ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hY1 i) (hY1 j))))))
  have hR := totalDegree_coeff_expSeries_mul hP2 hQ2
  have hH : ∀ i, constClass D.a d (freeH i) = H D.a d i := fun i ↦ by
    simp [constClass, constSeries, H]
  refine ⟨exponentCoeff _, ?_, X_pow_dvd_squareParameter_exponentCoeff hR, fun μ ↦ ?_⟩
  · rw [gaussCartan, K_eq_mk, ← map_mul]
    refine hasAdicSum_exponentCoeff hR _ (mk_C_coeff_expSeries_mul
      (h0 := fundamentalMonomial_zero) (hg := fundamentalMonomial_add) ?_ ?_)
    · simp [cartanSymbol, hP, hH, hhom]
    · simp [hQ, hH, hhom]
  convert hasAdicSum_exponentCoeff_eval hR fun i ↦ -((μ i : k) * d i) using 1
  set b : I → k := fun i ↦ -((μ i : k) * d i) with hb
  rw [map_mul, map_eval_expSeries, map_eval_expSeries, ← Units.val_mul,
    ← QuantumGroup.formalExp_add]
  congr 2
  have hYb : ∀ j, (d j : k) * MvPolynomial.eval b (Y j) = -∑ i, (D.dot i j : k) * (μ i : k) :=
    fun j ↦ by
      simp only [hY, map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X, Finset.mul_sum, hb,
        gramMatrix, Matrix.of_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [CartanDatum.dot, Int.cast_mul, Int.cast_natCast, ← hd, Units.val_inv_eq_inv_val]
      field_simp [(d j).ne_zero]
  have hform : ∀ ν : I →₀ ℤ, (D.form ν μ : k) = ∑ j, (ν j : k) * ∑ i, (D.dot i j : k) * (μ i : k) :=
    fun ν ↦ by
      rw [CartanDatum.form, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finsupp.linearCombination_apply, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (by simp), Int.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [D.dot_comm i j]; push_cast; ring
  have hinv : ∀ i, ∑ j, (gramMatrix D.a d)⁻¹ i j * MvPolynomial.eval b (Y j) = b i := fun i ↦ by
    simp only [hY, map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X, Finset.mul_sum,
      ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp
  have eP : MvPolynomial.eval b P = -(algebraMap ℚ k (1 / 2) * (D.form γ μ : k)) := by
    rw [hform, hP, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.smul_eval, half]
    linear_combination (algebraMap ℚ k (1 / 2) * (γ j : k)) * hYb j
  have eQ : MvPolynomial.eval b Q = c * (D.form μ μ : k) := by
    have e1 : ∀ i, ∑ j, MvPolynomial.eval b ((gramMatrix D.a d)⁻¹ i j • (Y i * Y j)) =
        MvPolynomial.eval b (Y i) * b i := fun i ↦ by
      rw [← hinv i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MvPolynomial.smul_eval, map_mul]; ring
    rw [hQ, MvPolynomial.smul_eval, map_sum]
    simp only [map_sum, e1]
    rw [hform]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hb]
    linear_combination (-(μ i : k)) * hYb i
  rw [eP, eQ]
  ring

omit [CharZero k] in
/-- `K (2 μ)` in the Cartan monomials. -/
theorem hasAdicSum_K_two_smul (μ : I →₀ ℤ) :
    HasAdicSum (X : PowerSeries k)
      (fun κ : I → ℕ ↦ ((X : PowerSeries k) ^ (∑ i, κ i) *
        C (∏ i, algebraMap ℚ k ((κ i).factorial : ℚ)⁻¹ * (μ i : k) ^ κ i)) •
          cartanMonomial D.a d κ)
      (K D.a d (2 • μ)) := by
  set L : MvPolynomial I k := ∑ i, (μ i : k) • MvPolynomial.X i with hL
  have hL2 : L.totalDegree ≤ 2 := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ ↦ (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_X i).le.trans one_le_two))
  have hR := totalDegree_coeff_expSeries_mul hL2 (Q := (0 : MvPolynomial I k)) (by simp)
  have hhom : constClass D.a d (cartanSymbol d (2 • μ)) =
      monomialHom (cartanMonomial D.a d) (cartanMonomial_zero D.a) cartanMonomial_add L := by
    simp only [cartanSymbol, hL, map_sum, map_smul, monomialHom_X, cartanMonomial_single,
      smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finsupp.smul_apply, nsmul_eq_mul, half, Int.cast_mul]
    rw [show ((((2 : ℕ) : ℤ)) : k) = algebraMap ℚ k 2 by rw [map_ofNat]; norm_num]
    rw [mul_comm (algebraMap ℚ k 2), mul_assoc, ← mul_assoc (algebraMap ℚ k 2), ← map_mul]
    norm_num
  have h := hasAdicSum_exponentCoeff hR
    (expSeries (k := k) (cartanSymbol d (2 • μ)) * expSeries (k := k) 0)
    (mk_C_coeff_expSeries_mul hhom (by simp))
  rw [K_eq_mk]
  simp only [expSeries_zero_eq_one, mul_one] at h
  convert h using 2 with κ
  congr 1
  ext p
  rw [exponentCoeff, coeff_mk, coeff_X_pow_mul', coeff_C, expSeries, coeff_mk,
    MvPolynomial.coeff_smul, smul_eq_mul, hL, Finset.sum_pow_eq_sum_piAntidiag,
    MvPolynomial.coeff_sum]
  have hm : ∀ e : I → ℕ, (Nat.multinomial Finset.univ e : MvPolynomial I k) *
      ∏ i, ((μ i : k) • MvPolynomial.X i) ^ e i = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm e) ((Nat.multinomial Finset.univ e : k) *
          ∏ i, (μ i : k) ^ e i) := fun e ↦ by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp [MvPolynomial.smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib, mul_assoc]
  simp only [hm, MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq,
    Finset.sum_ite_eq']
  by_cases hκ : ∑ i, κ i = p
  · subst hκ
    rw [if_pos le_rfl, Nat.sub_self, if_pos rfl, if_pos (by simp [Finset.mem_piAntidiag]),
      Finset.prod_mul_distrib, ← map_prod, ← mul_assoc]
    congr 1
    rw [← map_natCast (algebraMap ℚ k), ← map_mul]
    congr 1
    have hs := Nat.multinomial_spec Finset.univ κ
    have hp : (((∑ i, κ i).factorial : ℕ) : ℚ) =
        (∏ i, ((κ i).factorial : ℚ)) * (Nat.multinomial Finset.univ κ : ℚ) := by
      rw [← hs]; push_cast; ring
    rw [Finset.prod_inv_distrib, hp]
    have : (∏ i, ((κ i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast Nat.factorial_ne_zero _
    have : (Nat.multinomial Finset.univ κ : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos _ _).ne'
    field_simp
  · rw [if_neg (fun h ↦ hκ (Finset.mem_piAntidiag.1 h).1), mul_zero]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

end Gauss

end Canon.FormalQuantumGroup

end
