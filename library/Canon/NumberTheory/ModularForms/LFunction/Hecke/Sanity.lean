import Canon.NumberTheory.ModularForms.LFunction.Hecke
import Canon.NumberTheory.ModularForms.LFunction.Twisted
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.ModularForms.LFunction

open scoped MatrixGroups ModularForm Kronecker ComplexConjugate

open UpperHalfPlane CongruenceSubgroup Matrix Polynomial

noncomputable section

namespace ModularForm.Sanity

variable {N : ℕ} {k : ℤ}

/-- The Satake diagonal is `diag(x, y)` with `x + y = a` and `x y = D`. -/
theorem exists_satakeDiagonal_eq (a D : ℂ) (hD : D ≠ 0) :
    ∃ x y : ℂ, (satakeDiagonal a D hD : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![x, y] ∧
      x + y = a ∧ x * y = D :=
  ⟨(a + (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2, (a - (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2, rfl, by ring,
    by linear_combination (-1 / 4 : ℂ) * Complex.cpow_ofNat_inv_pow (a ^ 2 - 4 * D) 2⟩

/-- The Satake diagonal has trace `a`. -/
theorem trace_satakeDiagonal (a D : ℂ) (hD : D ≠ 0) :
    trace (satakeDiagonal a D hD : Matrix (Fin 2) (Fin 2) ℂ) = a := by
  obtain ⟨x, y, hM, hxy, -⟩ := exists_satakeDiagonal_eq a D hD
  rw [hM, trace_diagonal, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_zero, hxy]

/-- The Satake diagonal has determinant `D`. -/
theorem det_satakeDiagonal (a D : ℂ) (hD : D ≠ 0) :
    det (satakeDiagonal a D hD : Matrix (Fin 2) (Fin 2) ℂ) = D := by
  obtain ⟨x, y, hM, -, hxy⟩ := exists_satakeDiagonal_eq a D hD
  rw [hM, det_diagonal, Fin.prod_univ_two, cons_val_zero, cons_val_one, cons_val_zero, hxy]

/-- The Satake matrix of `f` at `p ∤ N` has determinant `ε(p) p^{k-1}`.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
theorem det_satakeMatrix (f : ModularForm (Gamma1 N) k) (ε : DirichletCharacter ℂ N) (p : ℕ)
    (hp : p.Prime) (hpN : p.Coprime N) :
    det (satakeMatrix f ε p hp hpN : Matrix (Fin 2) (Fin 2) ℂ) = ε p * (p : ℂ) ^ (k - 1) :=
  det_satakeDiagonal _ _ _

/-- A repeated eigenvalue gives the scalar class: the Satake matrix with trace `2` and
determinant `1` is the identity (semisimple), not the unipotent Jordan block.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
theorem satakeDiagonal_two_one : satakeDiagonal 2 1 one_ne_zero = 1 := by
  have h0 : ((2 : ℂ) ^ 2 - 4 * 1) ^ (2⁻¹ : ℂ) = 0 := by
    rw [show (2 : ℂ) ^ 2 - 4 * 1 = 0 by norm_num]
    exact Complex.zero_cpow (by norm_num)
  have hM : (satakeDiagonal 2 1 one_ne_zero : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    change diagonal ![((2 : ℂ) + ((2 : ℂ) ^ 2 - 4 * 1) ^ (2⁻¹ : ℂ)) / 2,
      ((2 : ℂ) - ((2 : ℂ) ^ 2 - 4 * 1) ^ (2⁻¹ : ℂ)) / 2] = 1
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact Units.ext hM

/-- Every member of the Satake parameter class of `f` at `p ∤ N` has trace `aₚ` and determinant
`ε(p) p^{k-1}`.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
theorem satakeParameter_trace_det (f : ModularForm (Gamma1 N) k) (ε : DirichletCharacter ℂ N)
    (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N) (g : GL (Fin 2) ℂ)
    (hg : ConjClasses.mk g = satakeParameter f ε p hp hpN) :
    trace (g : Matrix (Fin 2) (Fin 2) ℂ) = (qExpansion 1 f).coeff p ∧
      det (g : Matrix (Fin 2) (Fin 2) ℂ) = ε p * (p : ℂ) ^ (k - 1) := by
  rw [satakeParameter, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hg
  obtain ⟨c, hc⟩ := hg
  have hc' : (satakeMatrix f ε p hp hpN : Matrix (Fin 2) (Fin 2) ℂ) =
      (c : Matrix (Fin 2) (Fin 2) ℂ) * g * (c⁻¹ : GL (Fin 2) ℂ) := by
    rw [← hc]
    rfl
  constructor
  · rw [← trace_satakeDiagonal ((qExpansion 1 f).coeff p) (ε p * (p : ℂ) ^ (k - 1))
      (det_satakeMatrix f ε p hp hpN ▸ (satakeMatrix f ε p hp hpN).det.ne_zero)]
    change _ = trace (satakeMatrix f ε p hp hpN : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hc', trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  · rw [← det_satakeMatrix f ε p hp hpN, hc', det_mul, det_mul, mul_comm (det _) (det _),
      mul_assoc, ← det_mul, Units.mul_inv, det_one, mul_one]

/-- `det(1 - X diag(x, y)) = 1 - (x + y) X + x y X²`. -/
theorem charpolyRev_diagonal_two (x y : ℂ) :
    charpolyRev (diagonal ![x, y]) = 1 - C (x + y) * X + C (x * y) * X ^ 2 := by
  rw [charpolyRev, det_fin_two]
  simp only [map_zero, diagonal_map, Matrix.sub_apply, one_apply, ↓reduceIte,
    Matrix.smul_apply, diagonal_apply_eq, cons_val_zero, cons_val_one, smul_eq_mul, X_mul_C,
    zero_ne_one, one_ne_zero, ne_eq, not_false_eq_true, diagonal_apply_ne, mul_zero, sub_self,
    sub_zero, map_add, map_mul]
  ring

/-- `Hₚ(X) = det(1 - φₚ X)` for the Satake matrix `φₚ` with trace `τ(p)` and determinant `p¹¹`.
Catalogue: nt-not-hecke-polynomial-euler-factor-of-the-ramanujan-form. -/
theorem ramanujanHeckePolynomial_eq_charpolyRev (p : ℕ) (hp : p ≠ 0) :
    ramanujanHeckePolynomial p = charpolyRev (satakeDiagonal (ramanujanTau p) ((p : ℂ) ^ 11)
      (pow_ne_zero _ (Nat.cast_ne_zero.2 hp)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨x, y, hM, hxy, hxy'⟩ :=
    exists_satakeDiagonal_eq (ramanujanTau p) ((p : ℂ) ^ 11) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp))
  rw [hM, charpolyRev_diagonal_two, hxy, hxy', ramanujanHeckePolynomial]

/-- The Euler factor is normalised: `Hₚ(0) = 1`.
Catalogue: nt-not-hecke-polynomial-euler-factor-of-the-ramanujan-form. -/
theorem ramanujanHeckePolynomial_eval_zero (p : ℕ) : (ramanujanHeckePolynomial p).eval 0 = 1 := by
  simp [ramanujanHeckePolynomial]

/-- Mathlib's `L`-function of `Δ` is the sum of `Σ τ(n) n^{-s}` for `re s > 7`. -/
theorem hasSum_ramanujanTau {s : ℂ} (hs : 7 < s.re) :
    HasSum (LSeries.term ramanujanTau s)
      (ModularForm.L (k := 12) (by norm_num) CuspForm.discriminant s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hL := CuspForm.hasSum_L (hk := (by norm_num : (0 : ℤ) < 12)) (f := CuspForm.discriminant)
    (s := s) (by push_cast; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z, Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
  convert hL using 1
  funext n
  rcases n with _ | n
  · simp [Complex.zero_cpow hs0]
  · simp [LSeries.term, ramanujanTau]

/-- Agreement with Mathlib: for `re s > 7`, `L(τ, s)` is Mathlib's `L`-function of the cusp form
`Δ` of weight `12` and level one.
Catalogue: nt-con-l-function-of-the-discriminant-form. -/
theorem ramanujanTauLSeries_eq_L {s : ℂ} (hs : 7 < s.re) :
    ramanujanTauLSeries s = ModularForm.L (k := 12) (by norm_num) CuspForm.discriminant s :=
  (hasSum_ramanujanTau hs).tsum_eq

/-- For `re s > 7` the Dirichlet series `Σ τ(n) n^{-s}` converges to `L(τ, s)`.
Catalogue: nt-con-l-function-of-the-discriminant-form. -/
theorem lseriesHasSum_ramanujanTauLSeries {s : ℂ} (hs : 7 < s.re) :
    LSeriesHasSum ramanujanTau s (ramanujanTauLSeries s) :=
  (hasSum_ramanujanTau hs).summable.hasSum

/-- The local factor of two diagonal matrices is `∏ᵢⱼ (1 - xᵢ yⱼ T)`. -/
theorem rankinSelbergLocalFactor_of_diagonal (φ ψ : GL (Fin 2) ℂ) (x y x' y' T : ℂ)
    (hφ : (φ : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![x, y])
    (hψ : (ψ : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![x', y']) :
    rankinSelbergLocalFactor φ ψ T =
      (1 - x * x' * T) * (1 - x * y' * T) * (1 - y * x' * T) * (1 - y * y' * T) := by
  have hdiag : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      T • diagonal (fun i : Fin 2 × Fin 2 ↦ ![x, y] i.1 * ![x', y'] i.2) =
      diagonal (fun i ↦ 1 - T * (![x, y] i.1 * ![x', y'] i.2)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h, one_apply_ne h]
  rw [rankinSelbergLocalFactor, hφ, hψ, diagonal_kronecker_diagonal, hdiag, det_diagonal,
    Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one]
  ring

/-- The entrywise conjugate of a Satake diagonal. -/
theorem coe_map_conj_of_diagonal (φ : GL (Fin 2) ℂ) (x y : ℂ)
    (hφ : (φ : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ![x, y]) :
    (GeneralLinearGroup.map (starRingEnd ℂ) φ : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![conj x, conj y] := by
  ext i j
  rw [GeneralLinearGroup.map_apply, hφ]
  fin_cases i <;> fin_cases j <;> simp

/-- The Rankin–Selberg local factor of `φ = diag(λ, μ)` (`λ + μ = a`, `λμ = D`) with its
conjugate `φ̄` is `(1 - λλ̄T)(1 - λμ̄T)(1 - μλ̄T)(1 - μμ̄T)`.
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
theorem rankinSelbergLocalFactor_satakeDiagonal (a D : ℂ) (hD : D ≠ 0) (T : ℂ) :
    ∃ x y : ℂ, x + y = a ∧ x * y = D ∧
      rankinSelbergLocalFactor (satakeDiagonal a D hD)
        (GeneralLinearGroup.map (starRingEnd ℂ) (satakeDiagonal a D hD)) T =
      (1 - x * conj x * T) * (1 - x * conj y * T) * (1 - y * conj x * T) *
        (1 - y * conj y * T) := by
  obtain ⟨x, y, hM, hxy, hxy'⟩ := exists_satakeDiagonal_eq a D hD
  exact ⟨x, y, hxy, hxy', rankinSelbergLocalFactor_of_diagonal _ _ _ _ _ _ _ hM
    (coe_map_conj_of_diagonal _ _ _ hM)⟩

/-- The local factor depends only on the conjugacy classes of `φ` and `ψ`:
`det(1 - (gφg⁻¹ ⊗ hψh⁻¹) T) = det(1 - (φ ⊗ ψ) T)`.
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
theorem rankinSelbergLocalFactor_conj (g h φ ψ : GL (Fin 2) ℂ) (T : ℂ) :
    rankinSelbergLocalFactor (g * φ * g⁻¹) (h * ψ * h⁻¹) T = rankinSelbergLocalFactor φ ψ T := by
  set P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (h : Matrix (Fin 2) (Fin 2) ℂ)
  set Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((h⁻¹ : GL (Fin 2) ℂ) : Matrix _ _ ℂ)
  have hPQ : P * Q = 1 := by
    rw [← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel,
      Units.val_one, one_kronecker_one]
  have hQP : Q * P = 1 := by
    rw [← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
      Units.val_one, one_kronecker_one]
  simp only [rankinSelbergLocalFactor, Units.val_mul]
  rw [mul_kronecker_mul, mul_kronecker_mul]
  have : 1 - T • (P * ((φ : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ψ : Matrix (Fin 2) (Fin 2) ℂ)) * Q) =
      P * (1 - T • ((φ : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ψ : Matrix (Fin 2) (Fin 2) ℂ))) * Q := by
    rw [mul_sub, sub_mul, mul_one, hPQ, mul_smul_comm, smul_mul_assoc]
  rw [this, det_mul, det_mul, mul_comm P.det, mul_assoc, ← det_mul, hPQ, det_one, mul_one]

/-- Degenerate case: at level `N = 0` no prime is coprime to `N`, so `L(s) = 1` (empty product).
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
theorem rankinSelbergL_level_zero (f : ModularForm (Gamma1 0) k) (ε : DirichletCharacter ℂ 0)
    (s : ℂ) : rankinSelbergL f ε s = 1 := by
  have : IsEmpty {p : ℕ // p.Prime ∧ p.Coprime 0} :=
    ⟨fun p ↦ p.2.1.ne_one (Nat.coprime_zero_right _ |>.1 p.2.2)⟩
  rw [rankinSelbergL, tprod_empty]

/-- `L(s)` is the product over `p ∤ N` of
`[(1 - λₚλ̄ₚ p^{-s})(1 - λₚμ̄ₚ p^{-s})(1 - μₚλ̄ₚ p^{-s})(1 - μₚμ̄ₚ p^{-s})]^{-1}`, `λₚ, μₚ` the
diagonal entries (eigenvalues) of the Satake matrix `φₚ`.
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
theorem rankinSelbergL_eq_tprod_eigenvalues (f : ModularForm (Gamma1 N) k)
    (ε : DirichletCharacter ℂ N) (s : ℂ) :
    rankinSelbergL f ε s = ∏' p : {p : ℕ // p.Prime ∧ p.Coprime N},
      ((1 - satakeMatrix f ε p.1 p.2.1 p.2.2 0 0 * conj (satakeMatrix f ε p.1 p.2.1 p.2.2 0 0) *
          (p.1 : ℂ) ^ (-s)) *
        (1 - satakeMatrix f ε p.1 p.2.1 p.2.2 0 0 * conj (satakeMatrix f ε p.1 p.2.1 p.2.2 1 1) *
          (p.1 : ℂ) ^ (-s)) *
        (1 - satakeMatrix f ε p.1 p.2.1 p.2.2 1 1 * conj (satakeMatrix f ε p.1 p.2.1 p.2.2 0 0) *
          (p.1 : ℂ) ^ (-s)) *
        (1 - satakeMatrix f ε p.1 p.2.1 p.2.2 1 1 * conj (satakeMatrix f ε p.1 p.2.1 p.2.2 1 1) *
          (p.1 : ℂ) ^ (-s)))⁻¹ := by
  rw [rankinSelbergL]
  congr 1
  funext p
  obtain ⟨x, y, hM⟩ : ∃ x y : ℂ, (satakeMatrix f ε p.1 p.2.1 p.2.2 : Matrix (Fin 2) (Fin 2) ℂ) =
      diagonal ![x, y] := by
    obtain ⟨x, y, hM, -, -⟩ := exists_satakeDiagonal_eq _ _ _
    exact ⟨x, y, hM⟩
  rw [rankinSelbergLocalFactor_of_diagonal _ _ x y (conj x) (conj y) _ hM
    (coe_map_conj_of_diagonal _ _ _ hM), hM]
  simp only [diagonal_apply_eq, cons_val_zero, cons_val_one]

/-- Degenerate case: there are no Hecke matrices of index `0`.
Catalogue: nt-def-the-set-x-n-of-hecke-matrices-of-index-n. -/
theorem heckeMatricesOfIndex_zero : heckeMatricesOfIndex 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun M ⟨_, ha, had, hb, hbd⟩ ↦ ?_
  have hd : M 1 1 = 0 := by
    rcases mul_eq_zero.1 (by exact_mod_cast had : M 0 0 * M 1 1 = 0) with h | h
    · omega
    · exact h
  omega

/-- `X₂` consists of the three matrices `(1 0; 0 2)`, `(1 1; 0 2)`, `(2 0; 0 1)`, one for each of
the three index-`2` sublattices of `ℤ²`.
Catalogue: nt-def-the-set-x-n-of-hecke-matrices-of-index-n. -/
theorem heckeMatricesOfIndex_two :
    heckeMatricesOfIndex 2 = {!![1, 0; 0, 2], !![1, 1; 0, 2], !![2, 0; 0, 1]} := by
  ext M
  constructor
  · rintro ⟨hc, ha, had, hb, hbd⟩
    have had' : M 0 0 * M 1 1 = 2 := by exact_mod_cast had
    have hd : 1 ≤ M 1 1 := by nlinarith
    have ha2 : M 0 0 ≤ 2 := by nlinarith
    have hd2 : M 1 1 ≤ 2 := by nlinarith
    rw [eta_fin_two M, hc]
    generalize M 0 0 = a at ha had' ha2 ⊢
    generalize M 1 1 = d at hd hd2 had' hbd ⊢
    generalize M 0 1 = b at hb hbd ⊢
    interval_cases a <;> interval_cases d <;> (try omega) <;> interval_cases b <;> simp
  · rintro (rfl | rfl | rfl) <;> norm_num [heckeMatricesOfIndex]

/-- Degenerate case: for `Δ = ∅` the Hecke operator is `0` (the empty sum).
Catalogue: nt-def-hecke-operator-10. -/
theorem heckeCosetOperator_empty {Γ : Subgroup SL(2, ℤ)} (R : HeckeCosetReps Γ ∅) (k : ℤ)
    (f : ℍ → ℂ) : heckeCosetOperator R k f = 0 := by
  have h : R.reps = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 R.subset)
  rw [heckeCosetOperator, h, Finset.sum_empty]

/-- Two representatives in the same coset `Γ r` are equal: no coset is counted twice.
Catalogue: nt-def-hecke-operator-10. -/
theorem heckeCosetReps_eq_of_mem_coset {Γ : Subgroup SL(2, ℤ)} {Δ : Set (GL (Fin 2) ℚ)}
    (R : HeckeCosetReps Γ Δ) {r₁ r₂ : GL (Fin 2) ℚ} (h₁ : r₁ ∈ R.reps) (h₂ : r₂ ∈ R.reps)
    (h : ∃ γ ∈ Γ, r₁ = SpecialLinearGroup.mapGL ℚ γ * r₂) : r₁ = r₂ :=
  (R.existsUnique r₁ (R.subset h₁)).unique ⟨h₁, 1, Γ.one_mem, by rw [map_one, one_mul]⟩ ⟨h₂, h⟩

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
def diagTwoOne : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [det_fin_two_of])

/-- `{diag(2, 1)}` is its own system of representatives for the trivial group. -/
def diagTwoOneReps : HeckeCosetReps ⊥ {diagTwoOne} where
  reps := {diagTwoOne}
  subset := by simp
  det_pos := by
    intro δ hδ
    rw [Set.mem_singleton_iff] at hδ
    subst hδ
    norm_num [diagTwoOne, det_fin_two_of]
  mapGL_mul_mem := by
    intro γ hγ δ hδ
    rw [Subgroup.mem_bot.1 hγ, map_one, one_mul]
    exact hδ
  mul_mapGL_mem := by
    intro γ hγ δ hδ
    rw [Subgroup.mem_bot.1 hγ, map_one, mul_one]
    exact hδ
  existsUnique := by
    intro δ hδ
    rw [Set.mem_singleton_iff] at hδ
    subst hδ
    refine ⟨diagTwoOne, ⟨Finset.mem_singleton_self _, 1, Subgroup.one_mem _, ?_⟩, ?_⟩
    · rw [map_one, one_mul]
    · rintro r ⟨hr, -⟩
      exact Finset.mem_singleton.1 hr

/-- The weight is in the slash action: for `Δ = {diag(2, 1)}` (trivial `Γ`) and `k = 2`,
`T_Δ 1 = det(δ)^{k-1} = 2`.
Catalogue: nt-def-hecke-operator-10. -/
theorem heckeCosetOperator_diagTwoOne :
    heckeCosetOperator diagTwoOneReps 2 (fun _ ↦ 1) = fun _ ↦ 2 := by
  have hg : (GeneralLinearGroup.map (Rat.castHom ℝ) diagTwoOne : Matrix (Fin 2) (Fin 2) ℝ) =
      !![2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, diagTwoOne]
  funext τ
  have hdet : (GeneralLinearGroup.map (Rat.castHom ℝ) diagTwoOne).det.val = 2 := by
    rw [GeneralLinearGroup.val_det_apply, hg, det_fin_two_of]
    norm_num
  have hden : denom (GeneralLinearGroup.map (Rat.castHom ℝ) diagTwoOne) (τ : ℂ) = 1 := by
    rw [denom, hg]
    simp
  rw [heckeCosetOperator, Finset.sum_apply]
  simp only [diagTwoOneReps, Finset.sum_singleton]
  rw [slash_apply, hdet, hden]
  norm_num

namespace HeckeTwo

/-- The integer matrices of determinant `2`, as a subset of `GL₂(ℚ)`. -/
def detTwo : Set (GL (Fin 2) ℚ) :=
  {δ | ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 2 ∧
    (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)}

/-- `(1 0; 0 2) ∈ GL₂(ℚ)`. -/
def repA : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by norm_num [det_fin_two_of])

/-- `(1 1; 0 2) ∈ GL₂(ℚ)`. -/
def repB : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by norm_num [det_fin_two_of])

/-- `(2 0; 0 1) ∈ GL₂(ℚ)`. -/
def repC : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [det_fin_two_of])

/-- For `ad - bc = 2` exactly one of the three parity conditions holds. -/
theorem parity_trichotomy (a b c d : ℤ) (h : a * d - b * c = 2) :
    ((2 ∣ b ∧ 2 ∣ d) ∧ ¬(2 ∣ b - a ∧ 2 ∣ d - c) ∧ ¬(2 ∣ a ∧ 2 ∣ c)) ∨
    (¬(2 ∣ b ∧ 2 ∣ d) ∧ (2 ∣ b - a ∧ 2 ∣ d - c) ∧ ¬(2 ∣ a ∧ 2 ∣ c)) ∨
    (¬(2 ∣ b ∧ 2 ∣ d) ∧ ¬(2 ∣ b - a ∧ 2 ∣ d - c) ∧ (2 ∣ a ∧ 2 ∣ c)) := by
  rcases Int.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' b with ⟨q, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' c with ⟨r, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' d with ⟨s, rfl | rfl⟩ <;>
  ring_nf at h <;> omega

/-- An integer matrix of determinant `2` in entries. -/
theorem det_entries {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 2 := by
  rw [← hM, det_fin_two]

/-- The element `(a b; c d)` of `SL₂(ℤ)` for `ad - bc = 1`. -/
def slOf (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

/-- The matrix of `slOf`. -/
@[simp]
theorem coe_slOf (a b c d : ℤ) (h : a * d - b * c = 1) :
    (slOf a b c d h : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  rfl

/-- The entries of `γ r` for `γ ∈ SL₂(ℤ)`. -/
theorem coe_mapGL_mul (γ : SL(2, ℤ)) (r : GL (Fin 2) ℚ) :
    ((SpecialLinearGroup.mapGL ℚ γ * r : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ) *
        (r : Matrix (Fin 2) (Fin 2) ℚ) :=
  rfl

/-- `M ∈ Γ (1 0; 0 2)` iff the second column of `M` is even. -/
theorem coset_repA_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repA) ↔
      (2 ∣ M 0 1 ∧ 2 ∣ M 1 1) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e01 := congrFun (congrFun hδ 0) 1
    have e11 := congrFun (congrFun hδ 1) 1
    simp [repA, Matrix.mul_apply, Fin.sum_univ_two] at e01 e11
    exact ⟨⟨γ 0 1, by exact_mod_cast e01.symm.trans (mul_comm _ _)⟩,
      ⟨γ 1 1, by exact_mod_cast e11.symm.trans (mul_comm _ _)⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    have h := det_entries hM
    refine ⟨slOf (M 0 0) b (M 1 0) d ?_, Subgroup.mem_top _, ?_⟩
    · rw [hb, hd] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repA, Matrix.mul_apply,
        Fin.sum_univ_two, hb, hd] <;>
        ring

/-- `M ∈ Γ (1 1; 0 2)` iff the two columns of `M` are congruent mod `2`. -/
theorem coset_repB_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repB) ↔
      (2 ∣ M 0 1 - M 0 0 ∧ 2 ∣ M 1 1 - M 1 0) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e00 := congrFun (congrFun hδ 0) 0
    have e01 := congrFun (congrFun hδ 0) 1
    have e10 := congrFun (congrFun hδ 1) 0
    have e11 := congrFun (congrFun hδ 1) 1
    simp [repB, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    have e00' : M 0 0 = γ 0 0 := by exact_mod_cast e00.symm
    have e01' : M 0 1 = γ 0 0 + γ 0 1 * 2 := by exact_mod_cast e01.symm
    have e10' : M 1 0 = γ 1 0 := by exact_mod_cast e10.symm
    have e11' : M 1 1 = γ 1 0 + γ 1 1 * 2 := by exact_mod_cast e11.symm
    exact ⟨⟨γ 0 1, by rw [e00', e01']; ring⟩, ⟨γ 1 1, by rw [e10', e11']; ring⟩⟩
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    have h := det_entries hM
    have hb' : M 0 1 = M 0 0 + 2 * b := by linarith
    have hd' : M 1 1 = M 1 0 + 2 * d := by linarith
    refine ⟨slOf (M 0 0) b (M 1 0) d ?_, Subgroup.mem_top _, ?_⟩
    · rw [hb', hd'] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repB, Matrix.mul_apply,
        Fin.sum_univ_two, hb', hd'] <;>
        ring

/-- `M ∈ Γ (2 0; 0 1)` iff the first column of `M` is even. -/
theorem coset_repC_iff {δ : GL (Fin 2) ℚ} {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 2)
    (hδ : (δ : Matrix (Fin 2) (Fin 2) ℚ) = M.map (algebraMap ℤ ℚ)) :
    (∃ γ ∈ (⊤ : Subgroup SL(2, ℤ)), δ = SpecialLinearGroup.mapGL ℚ γ * repC) ↔
      (2 ∣ M 0 0 ∧ 2 ∣ M 1 0) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    rw [coe_mapGL_mul] at hδ
    have e00 := congrFun (congrFun hδ 0) 0
    have e10 := congrFun (congrFun hδ 1) 0
    simp [repC, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
    exact ⟨⟨γ 0 0, by exact_mod_cast e00.symm.trans (mul_comm _ _)⟩,
      ⟨γ 1 0, by exact_mod_cast e10.symm.trans (mul_comm _ _)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    have h := det_entries hM
    refine ⟨slOf a (M 0 1) c (M 1 1) ?_, Subgroup.mem_top _, ?_⟩
    · rw [ha, hc] at h
      linarith
    · apply Units.ext
      rw [hδ]
      ext i j
      simp only [Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix]
      fin_cases i <;> fin_cases j <;> simp [repC, Matrix.mul_apply,
        Fin.sum_univ_two, ha, hc] <;>
        ring

end HeckeTwo

open HeckeTwo in
/-- The system of representatives `X₂ = {(1 0; 0 2), (1 1; 0 2), (2 0; 0 1)}` of
`SL₂(ℤ) \ {M ∈ M₂(ℤ) : det M = 2}`, the index set of the level-one Hecke operator `T₂`: an
integer matrix of determinant `2` lies in exactly one of the three cosets, by the parity of its
columns.
See more: Stein, *Modular Forms: A Computational Approach*, §2.4, p. 22, and Remark 8.20, p. 139.
Catalogue: nt-def-hecke-operator-10. -/
def heckeCosetRepsTwo_prepWitness : HeckeCosetReps ⊤ detTwo where
  reps := {repA, repB, repC}
  subset := by
    intro r hr
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨!![1, 0; 0, 2], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repA]⟩
    · exact ⟨!![1, 1; 0, 2], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repB]⟩
    · exact ⟨!![2, 0; 0, 1], by simp [det_fin_two_of], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [repC]⟩
  det_pos := by
    rintro δ ⟨M, hM, hδ⟩
    have e := RingHom.map_det (algebraMap ℤ ℚ) M
    rw [RingHom.mapMatrix_apply] at e
    rw [hδ, ← e, hM]
    norm_num
  mapGL_mul_mem := by
    rintro γ - δ ⟨M, hM, hδ⟩
    refine ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * M, by rw [det_mul, γ.2, hM, one_mul], ?_⟩
    rw [coe_mapGL_mul, hδ, Matrix.map_mul]
  mul_mapGL_mem := by
    rintro γ - δ ⟨M, hM, hδ⟩
    refine ⟨M * (γ : Matrix (Fin 2) (Fin 2) ℤ), by rw [det_mul, γ.2, hM, mul_one], ?_⟩
    rw [Units.val_mul, hδ, SpecialLinearGroup.mapGL_coe_matrix, Matrix.map_mul]
    rfl
  existsUnique := by
    rintro δ ⟨M, hM, hδ⟩
    have hA := coset_repA_iff hM hδ
    have hB := coset_repB_iff hM hδ
    have hC := coset_repC_iff hM hδ
    have mem : ∀ r, r ∈ ({repA, repB, repC} : Finset (GL (Fin 2) ℚ)) ↔
        r = repA ∨ r = repB ∨ r = repC := by
      intro r; simp
    rcases parity_trichotomy _ _ _ _ (det_entries hM) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩
    · refine ⟨repA, ⟨(mem _).2 (Or.inl rfl), hA.2 h1⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · rfl
      · exact absurd (hB.1 hγ) h2
      · exact absurd (hC.1 hγ) h3
    · refine ⟨repB, ⟨(mem _).2 (Or.inr (Or.inl rfl)), hB.2 h2⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · exact absurd (hA.1 hγ) h1
      · rfl
      · exact absurd (hC.1 hγ) h3
    · refine ⟨repC, ⟨(mem _).2 (Or.inr (Or.inr rfl)), hC.2 h3⟩, ?_⟩
      rintro r ⟨hr, hγ⟩
      rcases (mem r).1 hr with rfl | rfl | rfl
      · exact absurd (hA.1 hγ) h1
      · exact absurd (hB.1 hγ) h2
      · rfl

/-- Agreement with Mathlib: for a cusp form `f = Σ aₙ qⁿ ∈ S_k(Γ₁(N))` (`k > 0`; the source's
case is `k = 2`), Mathlib's `L`-function `ModularForm.L` is the Dirichlet series
`L(f, s) = Σ_{n ≥ 1} aₙ n^{-s}` of the `q`-expansion coefficients, on its half-plane of absolute
convergence `re s > k/2 + 1` (the cusp `∞` of `Γ₁(N)` has width `1`).
Catalogue: nt-def-l-function-of-a-modular-form. -/
theorem LSeries_qExpansion_eq_L {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 N) k) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion 1 f).coeff n) s = ModularForm.L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < k := by exact_mod_cast hk
    norm_num at hs
    linarith
  have hL := CuspForm.hasSum_L hk f hs
  rw [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
  refine HasSum.tsum_eq ?_
  convert hL using 1
  funext n
  rcases n with _ | n
  · simp [Complex.zero_cpow hs0]
  · simp [LSeries.term]

/-- Agreement of `LSeries.completed` with the source's completed `L`-function: for a cusp form
`f = Σ aₙ qⁿ ∈ S_k(Γ₁(N))` (`k > 0`; the source's case is `k = 2`) and `re s > k/2 + 1`,
`Λ(f, s) = N^{s/2} Λ(a, s)` with `Λ(a, s) = LSeries.completed a s` is
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)`, `L(f, s)` Mathlib's `ModularForm.L`. The level factor `N^{s/2}`
of the source is not part of `LSeries.completed`.
Catalogue: nt-def-completed-l-function. -/
theorem completed_qExpansion_eq_mul_L {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 N) k) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    (N : ℂ) ^ (s / 2) * LSeries.completed (fun n ↦ (qExpansion 1 f).coeff n) s =
      (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        ModularForm.L hk f s := by
  rw [LSeries.completed, LSeries_qExpansion_eq_L hk f hs]
  ring

end ModularForm.Sanity
