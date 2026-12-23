import Canon.Lemmas.NumberTheory.Roth.WeightedOrder
import Canon.Lemmas.NumberTheory.Roth.Product
import Canon.Lemmas.NumberTheory.Roth.Decompose
import Canon.Lemmas.NumberTheory.Roth.GeneralWronskian
import Canon.Lemmas.NumberTheory.Roth.Arith
import Canon.Lemmas.SUnitEquation.Roth.Norm
import Canon.Lemmas.SUnitEquation.Roth.Slice

/-!
# Roth's lemma with parameters: the induction

Roth's lemma bounds the index of a polynomial `P` in `m` variables at a point `ξ` whose
coordinates have large height, when the degrees of `P` increase rapidly. For the Subspace
Theorem the lemma is needed for hyperplanes instead of points, that is, for points whose
coordinates are linear forms in further variables ("parameters"). This file proves the lemma in
an abstract form that covers both: the coefficients of `P` lie in a ring `A₀` with a seminorm
`N`, the points in a domain `A` of characteristic zero containing `A₀`, and the only arithmetic
input is a hypothesis on polynomials in one variable (`hbase`).

## Main statement

* `SUnitEquation.exists_weight_le_coeff_translate_ne_zero`: the abstract form of Roth's lemma.

The proof is Roth's induction on the number of variables: a generalised Wronskian `W` of `P`
is a product `U(X_1, …, X_n) V(X_0)`; the factors are recovered, up to constants, as slices of
`W`, so that no factorisation over `A₀` is needed.
-/

open Finsupp

namespace MvPolynomial

section Translate

variable {σ R : Type*} [CommRing R]

/-- Translation by `-ξ` undoes translation by `ξ`. -/
theorem translate_neg_translate (ξ : σ → R) (P : MvPolynomial σ R) :
    translate (-ξ) (translate ξ P) = P := by
  have h : (translate (-ξ)).comp (translate ξ) = AlgHom.id R (MvPolynomial σ R) := by
    refine algHom_ext fun h => ?_
    simp [translate]
  exact congrArg (fun f => f P) h

/-- Translations are injective. -/
theorem translate_injective (ξ : σ → R) : Function.Injective (translate ξ) :=
  Function.LeftInverse.injective (translate_neg_translate ξ)

/-- Reduction of coefficients commutes with determinants of Hasse derivatives. -/
theorem map_det_hasseDeriv {S : Type*} [CommRing S] (f : R →+* S) {k : ℕ}
    (J : Fin k → Fin k → (σ →₀ ℕ)) (P : MvPolynomial σ R) :
    map f (Matrix.of fun i j => hasseDeriv (J i j) P).det =
      (Matrix.of fun i j => hasseDeriv (J i j) (map f P)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact map_hasseDeriv _ _ _

/-- Reduction of coefficients commutes with translations. -/
theorem map_translate {S : Type*} [CommRing S] (f : R →+* S) (ξ : σ → R)
    (P : MvPolynomial σ R) : map f (translate ξ P) = translate (fun h => f (ξ h)) (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp [translate]

end Translate

/-- The degree in the variable `h` of a determinant of order `k` of polynomials of degree at
most `d` in `h` is at most `k * d`. -/
theorem degreeOf_det_le {σ R : Type*} [CommRing R] {k : ℕ} (h : σ)
    (M : Matrix (Fin k) (Fin k) (MvPolynomial σ R)) (d : ℕ) (hM : ∀ i j, degreeOf h (M i j) ≤ d) :
    degreeOf h M.det ≤ k * d := by
  classical
  rw [Matrix.det_apply]
  refine (degreeOf_sum_le h _ _).trans (Finset.sup_le fun τ _ => ?_)
  have h1 : degreeOf h (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = degreeOf h (∏ i, M (τ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, degreeOf, degrees_neg, ← degreeOf]
  rw [h1]
  refine (degreeOf_prod_le h _ _).trans ?_
  calc ∑ i, degreeOf h (M (τ i) i) ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = k * d := by simp

end MvPolynomial

/-- For a non-zero polynomial `V` over a field and `e` the multiplicity of `x` as a root of `V`,
the coefficient of `X ^ e` in `V(X + x)` is not zero. -/
theorem Polynomial.coeff_rootMultiplicity_taylor_ne_zero {K : Type*} [Field K] (V : Polynomial K)
    (hV : V ≠ 0) (x : K) : (taylor x V).coeff (rootMultiplicity x V) ≠ 0 := by
  have h0 : taylor x V ≠ 0 := fun h => hV ((taylor_injective x) (by rw [h, map_zero]))
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  exact trailingCoeff_nonzero_iff_nonzero.mpr h0

namespace SUnitEquation

open MvPolynomial

section Field

variable {A₀ F : Type*} [CommRing A₀] [Field F] [CharZero F]

/-- The Wronskian determinant of a non-zero polynomial `P`: for suitable multi-indices `I i` of
degree at most `i` in the variables other than `X 0`, the determinant of the Hasse derivatives
`∂^(j, I i) P` becomes a product `U(X') V(X 0)` of two non-zero polynomials over the field. -/
theorem exists_det_hasseDeriv_eq_mul (f : A₀ →+* F) (hf : Function.Injective f) {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) A₀) (hP : P ≠ 0) :
    ∃ (k : ℕ) (I : Fin k → (Fin n →₀ ℕ)) (U : MvPolynomial (Fin n) F) (V : Polynomial F),
      0 < k ∧ k ≤ P.degreeOf 0 + 1 ∧ (∀ i, (I i).degree ≤ i) ∧ U ≠ 0 ∧ V ≠ 0 ∧
        map f (Matrix.of fun i j : Fin k => hasseDeriv (cons (j : ℕ) (I i)) P).det =
          rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) F) V := by
  have hP' : map f P ≠ 0 := fun h => hP (map_injective _ hf (h.trans (map_zero _).symm))
  obtain ⟨k, φ, ψ, hk, hφ, hψ, hsum⟩ := exists_sum_rename_succ_mul_aeval (map f P)
  obtain ⟨I, hI, hU⟩ := exists_det_hasseDeriv_ne_zero φ hφ
  have hV := Polynomial.det_hasseDeriv_ne_zero ψ hψ
  refine ⟨k, I, _, _, ?_, ?_, hI, hU, hV, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (by rw [hsum]; simp) hP'
    · exact h
  · refine hk.trans (Nat.succ_le_succ ?_)
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset _ _)
  · rw [← det_hasseDeriv_sum_rename_succ_mul_aeval, ← hsum]
    exact map_det_hasseDeriv _ _ P

omit [CharZero F] in
/-- A non-vanishing coefficient of the translate of a product `U(X') V(X 0)`. -/
theorem coeff_translate_mul_ne_zero {n : ℕ} (ξ : Fin (n + 1) → F) (U : MvPolynomial (Fin n) F)
    (V : Polynomial F) (I : Fin n →₀ ℕ) (e : ℕ)
    (hU : coeff I (translate (fun h => ξ h.succ) U) ≠ 0)
    (hV : (Polynomial.taylor (ξ 0) V).coeff e ≠ 0) :
    coeff (cons e I) (translate ξ
      (rename Fin.succ U * Polynomial.aeval (X 0 : MvPolynomial (Fin (n + 1)) F) V)) ≠ 0 := by
  rw [translate_rename_succ_mul_aeval, coeff_rename_succ_mul_aeval]
  exact mul_ne_zero hU hV

/-- The index of the Wronskian determinant from below: if the translate of `P` has weighted
order at least `θ`, the translate of the determinant of the Hasse derivatives `∂^(j, I i) P` has
weighted order at least `∑ j, max (θ - b - j w₀) 0`, where `b` bounds the weights of the
`I i`. -/
theorem weightedOrderGE_det_hasseDeriv {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ h, 0 ≤ w h)
    (ξ : Fin (n + 1) → F) (P : MvPolynomial (Fin (n + 1)) F) {θ : ℝ}
    (hθ : WeightedOrderGE w (translate ξ P) θ) {k : ℕ} (I : Fin k → (Fin n →₀ ℕ)) {b : ℝ}
    (hb : ∀ i, weight (fun h => w h.succ) (I i) ≤ b) :
    WeightedOrderGE w
      (translate ξ (Matrix.of fun i j : Fin k => hasseDeriv (cons (j : ℕ) (I i)) P).det)
      (∑ j : Fin k, max (θ - b - j * w 0) 0) := by
  rw [AlgHom.map_det]
  refine WeightedOrderGE.det fun i j L hL => max_le ?_ ?_
  · simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply] at hL
    rw [translate_hasseDeriv] at hL
    have h1 := hθ.hasseDeriv (cons (j : ℕ) (I i)) L hL
    rw [weight_cons] at h1
    have h2 := hb i
    linarith
  · exact weight_nonneg hw L

/-- The exponents of the translate of a polynomial are bounded by its degrees. -/
theorem le_degreeOf_of_coeff_translate_ne_zero {σ : Type*} (ξ : σ → F) (Q : MvPolynomial σ F)
    (s : σ →₀ ℕ) (hs : coeff s (translate ξ Q) ≠ 0) (h : σ) : s h ≤ degreeOf h Q := by
  rw [← eval_hasseDeriv] at hs
  have h1 : hasseDeriv s Q ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
  obtain ⟨L, hL⟩ := ne_zero_iff.1 h1
  rw [coeff_hasseDeriv] at hL
  have h2 : L + s ∈ Q.support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hL)
  exact (Nat.le_add_left _ _).trans (monomial_le_degreeOf h h2)

/-! ### Real arithmetic of the induction -/

/-- The logarithm of the bound `k ! (2 ^ D p) ^ k` for the norm of a Wronskian determinant. -/
theorem log_factorial_mul_pow_le {k D : ℕ} {p : ℝ} (hk : k ≤ D + 1) (hp : 1 ≤ p) :
    Real.log (k.factorial * (2 ^ D * p) ^ k) ≤ k * (2 * D + Real.log p) := by
  have hp0 : 0 < p := by linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfac : Real.log (k.factorial : ℝ) ≤ k * D := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      have h3 : Real.log ((k : ℝ) ^ k) = k * Real.log k := by rw [Real.log_pow]
      have h4 : Real.log (k : ℝ) ≤ k - 1 :=
        Real.log_le_sub_one_of_pos (by exact_mod_cast hk0)
      have h5 : (k : ℝ) - 1 ≤ D := by
        have : (k : ℝ) ≤ D + 1 := by exact_mod_cast hk
        linarith
      calc Real.log (k.factorial : ℝ) ≤ Real.log ((k : ℝ) ^ k) :=
            Real.log_le_log (by exact_mod_cast Nat.factorial_pos k) h1
        _ = k * Real.log k := h3
        _ ≤ k * D := by
            refine mul_le_mul_of_nonneg_left (h4.trans h5) (Nat.cast_nonneg k)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos k).ne') (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hp0.ne', Real.log_pow]
  have h6 : (k : ℝ) * ((D : ℝ) * Real.log 2 + Real.log p) ≤ k * (D + Real.log p) := by
    refine mul_le_mul_of_nonneg_left ?_ hk0
    nlinarith
  nlinarith

/-- The last step of the induction: the inequality between the index `θ` and the bounds for
the Wronskian determinant forces `θ ≤ 3 (n + 1) η`. -/
theorem le_of_min_sub_le {η ω θ : ℝ} {n : ℕ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hωη : ω ≤ η ^ 2)
    (h : min ((θ - ω) / 2) ((θ - ω) ^ 2 / 4) ≤ ω / 2 + 3 * n * η ^ 2) :
    θ ≤ 3 * (n + 1) * η := by
  by_contra hcon
  rw [not_le] at hcon
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hη2 : η ^ 2 ≤ η / 2 := by nlinarith
  have ht : (3 * n + 5 / 2) * η < θ - ω := by nlinarith
  have hb : ω / 2 + 3 * n * η ^ 2 ≤ (3 * n + 1 / 2) * η ^ 2 := by nlinarith
  have ht0 : 0 < θ - ω := lt_of_le_of_lt (by positivity) ht
  rcases min_le_iff.1 h with h1 | h1
  · have h2 : θ - ω ≤ (6 * n + 1) * η ^ 2 := by linarith
    have h3 : (6 * n + 1) * η ^ 2 ≤ (6 * n + 1) * (η / 2) :=
      mul_le_mul_of_nonneg_left hη2 (by positivity)
    nlinarith
  · have h2 : (θ - ω) ^ 2 ≤ (12 * n + 2) * η ^ 2 := by linarith
    have h3 : ((3 * n + 5 / 2) * η) ^ 2 < (θ - ω) ^ 2 :=
      pow_lt_pow_left₀ ht (by positivity) two_ne_zero
    have h4 : (12 * n + 2) * η ^ 2 ≤ ((3 * n + 5 / 2) * η) ^ 2 := by
      have : (12 * (n : ℝ) + 2) ≤ (3 * n + 5 / 2) ^ 2 := by nlinarith
      calc (12 * n + 2) * η ^ 2 ≤ (3 * n + 5 / 2) ^ 2 * η ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ((3 * n + 5 / 2) * η) ^ 2 := by ring
    linarith

/-! ### The induction -/

/-- The statement of the abstract form of Roth's lemma in `m` variables over a field: see
`SUnitEquation.exists_weight_le_coeff_translate_ne_zero`. -/
def RothStatement (N : RingSeminorm A₀) (f : A₀ →+* F) (C : ℝ) (m : ℕ) : Prop :=
  ∀ (ξ : Fin m → F) (lam : Fin m → ℝ),
    (∀ h (w : Polynomial A₀), w ≠ 0 → ∀ μ : ℕ,
      (Polynomial.X - Polynomial.C (ξ h)) ^ μ ∣ w.map f →
        μ * lam h ≤ 2 * Real.log (Polynomial.lOneNorm N w) + C * w.natDegree) →
    ∀ (η ω : ℝ), 0 < η → 0 < ω → ω ≤ η ^ 2 ^ m →
    ∀ (r : Fin m → ℕ), (∀ h, 0 < r h) →
      (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h : ℝ) ≤ ω * r h') →
    ∀ (P : MvPolynomial (Fin m) A₀), P ≠ 0 → (∀ h, degreeOf h P ≤ r h) →
      (∀ h, 4 * (Real.log (lOneNorm N P) + C * m * ∑ h', (r h' : ℝ)) ≤ ω * r h * lam h) →
      ∃ s : Fin m →₀ ℕ, weight (fun h => (1 : ℝ) / r h) s ≤ 3 * m * η ∧
        coeff s (translate ξ (map f P)) ≠ 0

omit [CharZero F] in
/-- Roth's lemma in no variables: a non-zero constant does not vanish. -/
theorem rothStatement_zero (N : RingSeminorm A₀) (f : A₀ →+* F) (hf : Function.Injective f)
    (C : ℝ) : RothStatement N f C 0 := by
  intro ξ lam _ η ω _ _ _ r _ _ P hP _ _
  have hP' : map f P ≠ 0 := fun h => hP (map_injective _ hf (h.trans (map_zero _).symm))
  have hQ : translate ξ (map f P) ≠ 0 := fun h =>
    hP' (translate_injective ξ (h.trans (map_zero _).symm))
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hQ
  refine ⟨0, by simp, ?_⟩
  rwa [Subsingleton.elim d 0] at hd

set_option maxHeartbeats 1600000 in
/-- The inductive step of Roth's lemma. -/
theorem rothStatement_succ (N : RingSeminorm A₀) (hN1 : N 1 ≤ 1) (hN : ∀ a, a ≠ 0 → 1 ≤ N a)
    (f : A₀ →+* F) (hf : Function.Injective f) {C : ℝ} (hC : 4 ≤ C) (n : ℕ)
    (IH : RothStatement N f C n) : RothStatement N f C (n + 1) := by
  intro ξ lam hbase η ω hη hω hωη r hr hrr P hP hdeg hht
  classical
  set w : Fin (n + 1) → ℝ := fun h => (1 : ℝ) / r h with hw_def
  have hw : ∀ h, 0 ≤ w h := fun h => by positivity
  have hP' : map f P ≠ 0 := fun h => hP (map_injective _ hf (h.trans (map_zero _).symm))
  have hQ : translate ξ (map f P) ≠ 0 := fun h =>
    hP' (translate_injective ξ (h.trans (map_zero _).symm))
  -- the index `θ` of `P` at `ξ`
  obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image (translate ξ (map f P)).support
    (fun s => weight w s) (by
      obtain ⟨d, hd⟩ := ne_zero_iff.1 hQ
      exact ⟨d, MvPolynomial.mem_support_iff.2 hd⟩)
  set θ : ℝ := weight w s₀ with hθ_def
  have hθ0 : 0 ≤ θ := weight_nonneg hw s₀
  have hθ : WeightedOrderGE w (translate ξ (map f P)) θ := fun I hI => hmin I hI
  suffices hgoal : θ ≤ 3 * (n + 1) * η from
    ⟨s₀, by push_cast; exact hgoal, MvPolynomial.mem_support_iff.1 hs₀⟩
  have hdeg' : ∀ h, degreeOf h (map f P) ≤ r h := fun h => by
    refine le_trans ?_ (hdeg h)
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    exact Finset.sup_mono (support_map_subset _ _)
  -- the trivial bound
  have htriv : θ ≤ n + 1 := by
    rw [hθ_def, weight_eq_sum]
    calc ∑ i, s₀ i • w i ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h1 : s₀ i ≤ r i :=
            (le_degreeOf_of_coeff_translate_ne_zero ξ _ s₀
              (MvPolynomial.mem_support_iff.1 hs₀) i).trans (hdeg' i)
          have h2 : (0 : ℝ) < r i := by exact_mod_cast hr i
          rw [nsmul_eq_mul, hw_def, mul_one_div, div_le_one h2]
          exact_mod_cast h1
      _ = n + 1 := by simp
  rcases lt_or_ge (1 / 2 : ℝ) η with hη2 | hη2
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  -- the main case `η ≤ 1 / 2`
  have hη1 : η ≤ 1 := by linarith
  have hωη2 : ω ≤ η ^ 2 :=
    hωη.trans (pow_le_pow_of_le_one hη.le hη1 (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.zero_le n))))
  have hω1 : ω ≤ 1 := by nlinarith
  have hmono : Monotone r := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    have h1 : (r i.castSucc : ℝ) ≤ r i.succ :=
      (hrr i.castSucc i.succ (by simp)).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
    exact_mod_cast h1
  set D : ℝ := ∑ h, (r h : ℝ) with hD
  have hr0D : (r 0 : ℝ) ≤ D :=
    Finset.single_le_sum (f := fun h => (r h : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ 0)
  have hr0 : (0 : ℝ) < r 0 := by exact_mod_cast hr 0
  have hD1 : 1 ≤ D := le_trans (by exact_mod_cast hr 0) hr0D
  have hDnat : ((∑ h, r h : ℕ) : ℝ) = D := by rw [hD, Nat.cast_sum]
  set Lg : ℝ := Real.log (lOneNorm N P) with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (one_le_lOneNorm hN hP)
  have hht' : ∀ h, 4 * (Lg + C * (n + 1) * D) ≤ ω * r h * lam h := fun h => by
    have := hht h
    push_cast at this
    exact this
  have hpos : 0 < 4 * (Lg + C * (n + 1) * D) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 < C * (n + 1) * D := by positivity
    linarith
  have hlam : ∀ h, 0 < lam h := by
    intro h
    have h2 : 0 < ω * r h := mul_pos hω (by exact_mod_cast hr h)
    by_contra hcon
    have h3 : ω * r h * lam h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.1 hcon)
    linarith [hht' h]
  -- the Wronskian determinant
  obtain ⟨k, I, U, V, hk0, hk, hI, hU, hV, hW⟩ := exists_det_hasseDeriv_eq_mul f hf P hP
  set W₀ := (Matrix.of fun i j : Fin k => hasseDeriv (cons (j : ℕ) (I i)) P).det with hW₀
  have hkr : k ≤ r 0 + 1 := hk.trans (Nat.succ_le_succ (hdeg 0))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hWn : lOneNorm N W₀ ≤ k.factorial * (2 ^ (∑ h, r h) * lOneNorm N P) ^ k :=
    lOneNorm_det_hasseDeriv_le N hN1 r P hdeg _
  have hWdeg : ∀ h, degreeOf h W₀ ≤ k * r h := fun h =>
    degreeOf_det_le h _ (r h) fun i j => (degreeOf_hasseDeriv_le h _ P).trans (hdeg h)
  have hlogW : ∀ x : ℝ, 0 ≤ x → x ≤ lOneNorm N W₀ → Real.log x ≤ k * (2 * D + Lg) := by
    intro x hx0 hx
    rcases hx0.eq_or_lt with rfl | hxpos
    · rw [Real.log_zero]
      positivity
    · have h1 := log_factorial_mul_pow_le (k := k) (D := ∑ h, r h) (p := lOneNorm N P)
        (hkr.trans (Nat.succ_le_succ (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ 0)))) (one_le_lOneNorm hN hP)
      rw [hDnat] at h1
      exact (Real.log_le_log hxpos (hx.trans hWn)).trans h1
  -- the slice of `W₀` proportional to `U` and the induction hypothesis
  obtain ⟨e, he⟩ : ∃ e, V.coeff e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hV (Polynomial.ext fun e => by simpa using hcon e)
  set U₀ := (finSuccEquiv A₀ n W₀).coeff e with hU₀
  have hU₀map : map f U₀ = V.coeff e • U := map_coeff_finSuccEquiv_eq_smul f W₀ U V hW e
  have hU₀ne : U₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hU₀map
    exact (smul_ne_zero he hU) hU₀map.symm
  have hsumr : D = r 0 + ∑ h : Fin n, (r h.succ : ℝ) := by rw [hD, Fin.sum_univ_succ]
  obtain ⟨s', hs'w, hs'c⟩ := IH (fun h => ξ h.succ) (fun h => lam h.succ)
    (fun h => hbase h.succ) (η ^ 2) ω (by positivity) hω
    (by rw [← pow_mul, ← pow_succ']; exact hωη)
    (fun h => k * r h.succ) (fun h => Nat.mul_pos hk0 (hr _))
    (fun h h' hh => by
      have h1 := hrr h.succ h'.succ (by simp [← hh])
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)])
    U₀ hU₀ne (fun h => (degreeOf_coeff_finSuccEquiv W₀ h e).trans (hWdeg h.succ))
    (fun h => by
      have h1 : Real.log (lOneNorm N U₀) ≤ k * (2 * D + Lg) :=
        hlogW _ (lOneNorm_nonneg N _) (lOneNorm_coeff_finSuccEquiv_le N W₀ e)
      have h2 : ∑ h' : Fin n, (((k * r h'.succ : ℕ)) : ℝ) = k * (D - r 0) := by
        rw [hsumr, add_sub_cancel_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h' _ => by push_cast; ring
      rw [h2]
      have h3 := hht' h.succ
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hk0' : (0 : ℝ) ≤ k := by linarith
      have h4 : (k : ℝ) * (4 * (Lg + C * (n + 1) * D)) ≤ k * (ω * r h.succ * lam h.succ) :=
        mul_le_mul_of_nonneg_left h3 hk0'
      have h5 : C * n * (k * (D - r 0)) ≤ C * n * (k * D) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hk0'
      have h6 : (k : ℝ) * (2 * D) ≤ k * (C * D) := by
        refine mul_le_mul_of_nonneg_left ?_ hk0'
        nlinarith
      push_cast
      nlinarith)
  have hs'U : coeff s' (translate (fun h => ξ h.succ) U) ≠ 0 := by
    rw [hU₀map, map_smul, coeff_smul] at hs'c
    exact right_ne_zero_of_mul hs'c
  -- the slice of `W₀` proportional to `V` and the base case
  obtain ⟨s'', hs''⟩ := ne_zero_iff.1 hU
  set V₀ := slice s'' W₀ with hV₀
  have hV₀map : V₀.map f = coeff s'' U • V := map_slice_eq_smul f W₀ U V hW s''
  have hV₀ne : V₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hV₀map
    exact (smul_ne_zero hs'' hV) hV₀map.symm
  set μ := Polynomial.rootMultiplicity (ξ 0) V with hμ_def
  have hdvd : (Polynomial.X - Polynomial.C (ξ 0)) ^ μ ∣ V₀.map f := by
    rw [hV₀map, Polynomial.smul_eq_C_mul]
    exact Dvd.dvd.mul_left (Polynomial.pow_rootMultiplicity_dvd V (ξ 0)) _
  have hμ := hbase 0 V₀ hV₀ne μ hdvd
  have hμr : (μ : ℝ) ≤ k * ω * r 0 / 2 := by
    have h1 : Real.log (Polynomial.lOneNorm N V₀) ≤ k * (2 * D + Lg) :=
      hlogW _ (Finset.sum_nonneg fun _ _ => apply_nonneg N _) (lOneNorm_slice_le N s'' W₀)
    have h2 : (V₀.natDegree : ℝ) ≤ k * r 0 := by
      exact_mod_cast (natDegree_slice_le s'' W₀).trans (hWdeg 0)
    have h3 := hht' 0
    have h4 := hlam 0
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk0' : (0 : ℝ) ≤ k := by linarith
    have h5 : C * (V₀.natDegree : ℝ) ≤ C * (k * D) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hr0D hk0')) (by linarith)
    have h6 : (k : ℝ) * (4 * (Lg + C * (n + 1) * D)) ≤ k * (ω * r 0 * lam 0) :=
      mul_le_mul_of_nonneg_left h3 hk0'
    have h7 : (k : ℝ) * (4 * D) ≤ k * (C * D) := by
      refine mul_le_mul_of_nonneg_left ?_ hk0'
      nlinarith
    have h8 : 0 ≤ (k : ℝ) * (C * n * D) := by positivity
    have h9 : (μ : ℝ) * lam 0 ≤ k * ω * r 0 / 2 * lam 0 := by linarith
    exact le_of_mul_le_mul_right h9 h4
  have hVμ : (Polynomial.taylor (ξ 0) V).coeff μ ≠ 0 :=
    Polynomial.coeff_rootMultiplicity_taylor_ne_zero V hV (ξ 0)
  have hmem : cons μ s' ∈ (translate ξ (map f W₀)).support := by
    rw [MvPolynomial.mem_support_iff, hW]
    exact coeff_translate_mul_ne_zero ξ U V s' μ hs'U hVμ
  -- the index of the Wronskian determinant from below
  have hb : ∀ i, weight (fun h => w h.succ) (I i) ≤ ω := by
    intro i
    have h1 : ∀ h : Fin n, w h.succ ≤ ω / r 0 := by
      intro h
      have h2 : (r 0 : ℝ) ≤ ω * r h.succ := by
        have h3 : r 0 ≤ r h.castSucc := hmono (Fin.zero_le _)
        exact (by exact_mod_cast h3 : (r 0 : ℝ) ≤ r h.castSucc).trans
          (hrr h.castSucc h.succ (by simp))
      have h4 : (0 : ℝ) < r h.succ := by exact_mod_cast hr h.succ
      rw [hw_def]
      simp only
      rw [div_le_div_iff₀ h4 hr0]
      linarith
    refine (weight_le_degree_mul h1 (I i)).trans ?_
    have h3 : ((I i).degree : ℝ) ≤ r 0 := by
      have h4 := hI i
      have h5 := i.isLt
      exact_mod_cast (by omega : (I i).degree ≤ r 0)
    calc ((I i).degree : ℝ) * (ω / r 0) ≤ r 0 * (ω / r 0) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ω := by field_simp
  have hord := weightedOrderGE_det_hasseDeriv hw ξ (map f P) hθ I hb
  rw [← map_det_hasseDeriv] at hord
  have hkey := hord _ hmem
  rw [weight_cons] at hkey
  have hws' : weight (fun h => w h.succ) s' ≤ k * (3 * n * η ^ 2) := by
    have h1 : weight (fun h : Fin n => w h.succ) s' =
        k * weight (fun h : Fin n => (1 : ℝ) / ((k * r h.succ : ℕ) : ℝ)) s' := by
      rw [weight_eq_sum, weight_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h4 : (r h.succ : ℝ) ≠ 0 := by exact_mod_cast (hr h.succ).ne'
      have h5 : (k : ℝ) ≠ 0 := by linarith
      simp only [nsmul_eq_mul, hw_def]
      push_cast
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hs'w (by linarith)
  -- conclusion
  rcases lt_or_ge θ ω with hθω | hθω
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hsum := Roth.sum_max_sub_ge (θ := θ - ω) (by linarith) hk0 hkr (hr 0)
  have hsum' : ∑ j : Fin k, max (θ - ω - (j : ℕ) * w 0) 0 =
      ∑ j ∈ Finset.range k, max (θ - ω - (j : ℝ) / r 0) 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => max (θ - ω - (j : ℝ) / r 0) 0) k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw_def, mul_one_div]
  rw [hsum'] at hkey
  have hμw : (μ : ℝ) * w 0 ≤ k * ω / 2 := by
    rw [hw_def, mul_one_div, div_le_iff₀ hr0]
    linarith
  have hfin : (k : ℝ) * min ((θ - ω) / 2) ((θ - ω) ^ 2 / 4) ≤ k * (ω / 2 + 3 * n * η ^ 2) := by
    calc (k : ℝ) * min ((θ - ω) / 2) ((θ - ω) ^ 2 / 4)
        ≤ ∑ j ∈ Finset.range k, max (θ - ω - (j : ℝ) / r 0) 0 := hsum
      _ ≤ μ * w 0 + weight (fun h => w h.succ) s' := hkey
      _ ≤ k * ω / 2 + k * (3 * n * η ^ 2) := add_le_add hμw hws'
      _ = k * (ω / 2 + 3 * n * η ^ 2) := by ring
  exact le_of_min_sub_le hη hη2 hωη2 (le_of_mul_le_mul_left hfin (by linarith))

/-- Roth's lemma, abstract form over a field, for every number of variables. -/
theorem rothStatement (N : RingSeminorm A₀) (hN1 : N 1 ≤ 1) (hN : ∀ a, a ≠ 0 → 1 ≤ N a)
    (f : A₀ →+* F) (hf : Function.Injective f) {C : ℝ} (hC : 4 ≤ C) (m : ℕ) :
    RothStatement N f C m := by
  induction m with
  | zero => exact rothStatement_zero N f hf C
  | succ n ih => exact rothStatement_succ N hN1 hN f hf hC n ih

end Field

/-- **Roth's lemma, abstract form.** Let `A₀` be a ring with a seminorm `N` such that `N a ≥ 1`
for `a ≠ 0`, and `f : A₀ → A` an injective homomorphism into a domain of characteristic zero.
Let `ξ h ∈ A` be points with "heights" `lam h` in the sense of `hbase`: a non-zero polynomial
`w` in one variable over `A₀` that vanishes to order `μ` at `ξ h` has
`μ * lam h ≤ 2 log ‖w‖₁ + C deg w`. If `P ≠ 0` has degree at most `r h` in `X h`, the degrees
`r h` increase rapidly (`r h ≤ ω r (h + 1)`, `ω ≤ η ^ 2 ^ m`) and the heights are large
(`4 (log ‖P‖₁ + C m ∑ r) ≤ ω r h lam h`), then the index of `P` at `ξ` with respect to `r` is
at most `3 m η`: some coefficient of `P(X + ξ)` with exponent `s`, `∑ s h / r h ≤ 3 m η`, is
not zero. -/
theorem exists_weight_le_coeff_translate_ne_zero
    {A₀ A : Type*} [CommRing A₀] [CommRing A] [IsDomain A] [CharZero A]
    (N : RingSeminorm A₀) (hN1 : N 1 ≤ 1) (hN : ∀ a, a ≠ 0 → 1 ≤ N a)
    (f : A₀ →+* A) (hf : Function.Injective f) {C : ℝ} (hC : 4 ≤ C)
    (m : ℕ) (ξ : Fin m → A) (lam : Fin m → ℝ)
    (hbase : ∀ h (w : Polynomial A₀), w ≠ 0 → ∀ μ : ℕ,
      (Polynomial.X - Polynomial.C (ξ h)) ^ μ ∣ w.map f →
        μ * lam h ≤ 2 * Real.log (Polynomial.lOneNorm N w) + C * w.natDegree)
    {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) (hωη : ω ≤ η ^ 2 ^ m)
    (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (hrr : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h : ℝ) ≤ ω * r h')
    (P : MvPolynomial (Fin m) A₀) (hP : P ≠ 0) (hdeg : ∀ h, degreeOf h P ≤ r h)
    (hht : ∀ h, 4 * (Real.log (lOneNorm N P) + C * m * ∑ h', (r h' : ℝ)) ≤ ω * r h * lam h) :
    ∃ s : Fin m →₀ ℕ, weight (fun h => (1 : ℝ) / r h) s ≤ 3 * m * η ∧
      coeff s (translate ξ (map f P)) ≠ 0 := by
  set g : A →+* FractionRing A := algebraMap A (FractionRing A) with hg_def
  have hg : Function.Injective g := IsFractionRing.injective A (FractionRing A)
  have : CharZero (FractionRing A) := charZero_of_injective_ringHom hg
  obtain ⟨s, hs, hc⟩ := rothStatement N hN1 hN (g.comp f) (hg.comp hf) hC m (fun h => g (ξ h))
    lam (fun h w hw μ hdvd => hbase h w hw μ (by
      have h1 : ((Polynomial.X - Polynomial.C (ξ h)) ^ μ).map g ∣ (w.map f).map g := by
        simpa [Polynomial.map_map] using hdvd
      exact (Polynomial.map_dvd_map g hg ((Polynomial.monic_X_sub_C _).pow μ)).1 h1))
    η ω hη hω hωη r hr hrr P hP hdeg hht
  refine ⟨s, hs, fun h0 => hc ?_⟩
  rw [← map_map, ← map_translate, coeff_map, h0, map_zero]

end SUnitEquation
