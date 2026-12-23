import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Cons
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.RankOne

/-!
# Matrix coefficients in Bott–Samelson coordinates

A functional `ξ` on the algebra on divided powers and a weight `ν` give the polynomial in the
coordinates of a word `w` whose coefficient at `y ^ m`, for `m` of content `ν`, is the value of `ξ`
at the product of the divided powers `x (w k) (m k)`. If `ξ` kills the left ideal
`integrableKernel C R l`, so comes from the integrable quotient, the polynomial is regular on the
Bott–Samelson tower.

## Main definitions

* `Canon.DividedPresentation.wordProd`: the product of the divided powers along a word.
* `Canon.DividedPresentation.coefficientMap`: the matrix coefficients.

## Main statements

* `Canon.DividedPresentation.dividedE_coefficientMap`: `e_j ^ (p)` acts as raising does.
* `Canon.DividedPresentation.coefficientMap_mem_bottSamelson`: the regularity.
-/

noncomputable section

namespace Canon

open Finset MvPolynomial BottSamelson

variable {I : Type*} [DecidableEq I] {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]
  {n : ℕ}

namespace DividedPresentation

/-- The product of the divided powers of the colours of a word with exponents `m`. -/
def wordProd (w : Fin n → I) (m : Fin n →₀ ℕ) : DividedPresentation C R :=
  (List.ofFn fun k => x (w k) (m k)).prod

omit [DecidableEq I] in
lemma wordProd_nil (w : Fin 0 → I) (m : Fin 0 →₀ ℕ) :
    (wordProd w m : DividedPresentation C R) = 1 := by
  simp [wordProd]

omit [DecidableEq I] in
lemma wordProd_cons (i : I) (w : Fin n → I) (a : ℕ) (m : Fin n →₀ ℕ) :
    (wordProd (Fin.cons i w : Fin (n + 1) → I) (m.cons a) : DividedPresentation C R) =
      x i a * wordProd w m := by
  simp [wordProd, List.ofFn_succ]

omit [DecidableEq I] in
lemma weight_letterWeight_cons (i : I) (w : Fin n → I) (a : ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight (letterWeight (Fin.cons i w : Fin (n + 1) → I)) (m.cons a) =
      Finsupp.single i a + Finsupp.weight (letterWeight w) m := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_succ, letterWeight]

omit [DecidableEq I] in
lemma wordProd_mem_weightPiece : ∀ {n : ℕ} (w : Fin n → I) (m : Fin n →₀ ℕ),
    (wordProd w m : DividedPresentation C R) ∈
      weightPiece C R (Finsupp.weight (letterWeight w) m)
  | 0, w, m => by
    rw [wordProd_nil, Subsingleton.elim m 0, map_zero]
    exact one_mem_weightPiece
  | n + 1, w, m => by
    rw [← m.cons_tail, ← Fin.cons_self_tail w, wordProd_cons, weight_letterWeight_cons]
    exact mul_mem_weightPiece (x_mem_weightPiece _ _) (wordProd_mem_weightPiece _ _)

omit [DecidableEq I] in
/-- The value at a coroot of the weight of a monomial depends only on its content. -/
lemma pairing_eq_stringWeight (w : Fin n → I) (l : I → ℤ) (i : I) (m : Fin n →₀ ℕ) :
    pairing C w l i m = stringWeight C l i (Finsupp.weight (letterWeight w) m) := by
  rw [pairing, stringWeight, sub_right_inj, Finsupp.weight_apply,
    Finsupp.sum_fintype m (fun k c => c • letterWeight w k) fun k => zero_smul ℕ _]
  rw [← Finsupp.sum_finsetSum_index (fun a => by simp) fun a b c => by push_cast; ring]
  exact sum_congr rfl fun k _ => by simp [letterWeight]

/-- The exponents of content `ν`. -/
def contentExponents (w : Fin n → I) (ν : I →₀ ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun k => range (ν (w k) + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter
      fun m => Finsupp.weight (letterWeight w) m = ν

lemma mem_contentExponents {w : Fin n → I} {ν : I →₀ ℕ} {m : Fin n →₀ ℕ} :
    m ∈ contentExponents w ν ↔ Finsupp.weight (letterWeight w) m = ν := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_map.2 ⟨⇑m,
    Fintype.mem_piFinset.2 fun k => mem_range.2 (Nat.lt_succ_of_le ?_),
    Finsupp.equivFunOnFinite.symm_apply_apply m⟩, h⟩⟩
  rw [← h, Finsupp.weight_apply,
    Finsupp.sum_fintype m (fun k c => c • letterWeight w k) fun k => zero_smul ℕ _,
    Finsupp.finsetSum_apply]
  refine le_trans ?_ (single_le_sum (f := fun p => (m p • letterWeight w p) (w k))
    (fun _ _ => Nat.zero_le _) (mem_univ k))
  simp [letterWeight]

/-- The matrix coefficients of content `ν` of a functional in the coordinates of a word. -/
def coefficientMap (w : Fin n → I) (ν : I →₀ ℕ) :
    (DividedPresentation C R →ₗ[R] R) →ₗ[R] MvPolynomial (Fin n) R :=
  ∑ m ∈ contentExponents w ν, (monomial m).comp (LinearMap.applyₗ (wordProd w m))

open scoped Classical in
lemma coeff_coefficientMap (w : Fin n → I) (ν : I →₀ ℕ) (ξ : DividedPresentation C R →ₗ[R] R)
    (m : Fin n →₀ ℕ) : coeff m (coefficientMap w ν ξ) =
      if Finsupp.weight (letterWeight w) m = ν then ξ (wordProd w m) else 0 := by
  simp [coefficientMap, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_contentExponents]

lemma isWeightedHomogeneous_coefficientMap (w : Fin n → I) (ν : I →₀ ℕ)
    (ξ : DividedPresentation C R →ₗ[R] R) :
    IsWeightedHomogeneous (letterWeight w) (coefficientMap w ν ξ) ν := by
  intro m hm
  classical
  rw [coeff_coefficientMap] at hm
  split_ifs at hm with h
  exacts [h, absurd rfl hm]

lemma coeff_coeffFirst_coefficientMap (i : I) (w : Fin n → I) (ν : I →₀ ℕ)
    (ξ : DividedPresentation C R →ₗ[R] R) (a : ℕ) (m : Fin n →₀ ℕ) :
    coeff m (coeffFirst a (coefficientMap (Fin.cons i w : Fin (n + 1) → I) ν ξ)) =
      if Finsupp.single i a + Finsupp.weight (letterWeight w) m = ν then
        ξ (x i a * wordProd w m) else 0 := by
  rw [coeff_coeffFirst, coeff_coefficientMap, weight_letterWeight_cons, wordProd_cons]


/-- The coefficient of a power of the first coordinate. -/
lemma coeffFirst_coefficientMap (i : I) (w : Fin n → I) (ν : I →₀ ℕ)
    (ξ : DividedPresentation C R →ₗ[R] R) (a : ℕ) :
    coeffFirst a (coefficientMap (Fin.cons i w : Fin (n + 1) → I) ν ξ) =
      if a ≤ ν i then coefficientMap w (ν - Finsupp.single i a)
        (ξ.comp (LinearMap.mulLeft R (x i a))) else 0 := by
  ext m
  rw [coeff_coeffFirst_coefficientMap]
  split_ifs with h h' h'
  · rw [coeff_coefficientMap, if_pos (by rw [← h, add_tsub_cancel_left]), LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  · exact absurd (by rw [← h]; simp) h'
  · rw [coeff_coefficientMap, if_neg fun e => h (by
      rw [e, add_tsub_cancel_of_le]; exact Finsupp.single_le_iff.2 h')]
  · simp

lemma coeffFirst_X_zero_pow_mul (r a : ℕ) (Q : MvPolynomial (Fin n) R) :
    coeffFirst a (X 0 ^ r * rename Fin.succ Q) = if a = r then Q else 0 := by
  have h : finSuccEquiv R n (rename Fin.succ Q) = Polynomial.C Q :=
    congrArg (fun f : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) => f Q)
      (MvPolynomial.algHom_ext (f := (finSuccEquiv R n).toAlgHom.comp (rename Fin.succ))
        (g := Polynomial.CAlgHom) fun k => by simp [finSuccEquiv_X_succ])
  rw [coeffFirst_apply, map_mul, map_pow, finSuccEquiv_X_zero, h, mul_comm,
    Polynomial.coeff_C_mul_X_pow]

omit [DecidableEq I] in
private lemma weight_eq_of_sub {μ κ : I →₀ ℕ} {i : I} {a p r q : ℕ}
    (hκ : κ = μ + Finsupp.single i p - Finsupp.single i a) (ha : a ≤ μ i + p) (hr : r ≤ μ i)
    (hq : a + q = r + p) : κ = μ - Finsupp.single i r + Finsupp.single i q := by
  ext j
  rw [hκ]
  rcases eq_or_ne j i with rfl | h
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.single_eq_of_ne h]

omit [DecidableEq I] in
private lemma stringWeight_eq_of_weight {μ κ : I →₀ ℕ} {i : I} {a p r q : ℕ} {l : I → ℤ}
    (hκ : κ = μ + Finsupp.single i p - Finsupp.single i a) (ha : a ≤ μ i + p) (hr : r ≤ μ i)
    (hq : a + q = r + p) :
    stringWeight C l i κ = stringWeight C l i (μ - Finsupp.single i r) - 2 * q := by
  rw [weight_eq_of_sub hκ ha hr hq, stringWeight, stringWeight,
    Finsupp.sum_add_index' (fun _ => by simp) fun _ b c => by push_cast; ring,
    Finsupp.sum_single_index (by simp), C.a_self]
  ring

omit [DecidableEq I] in
private lemma stringWeight_sub {μ κ : I →₀ ℕ} {i : I} {a p t q : ℕ} {l : I → ℤ}
    (hκ : κ = μ + Finsupp.single i p - Finsupp.single i a) (ha : a ≤ μ i + p)
    (hta : t ≤ a) (ht : a - t ≤ μ i) (hq : a + q = a - t + p) :
    stringWeight C l i (μ - Finsupp.single i (a - t)) - (a - t : ℕ) - (p - t : ℕ) =
      stringWeight C l i κ + p - a := by
  rw [stringWeight_eq_of_weight hκ ha ht hq]
  omega

/-- The divided power `e_j ^ (p)` of the coordinates acts on matrix coefficients as raising. -/
theorem dividedE_coefficientMap (l : I → ℤ) (j : I) (p : ℕ) : ∀ {n : ℕ} (w : Fin n → I)
    (μ : I →₀ ℕ) (ξ : DividedPresentation C R →ₗ[R] R),
    dividedE C w l j p (coefficientMap w μ ξ) =
      coefficientMap w (μ + Finsupp.single j p) (ξ.comp (raising l j p))
  | 0, w, μ, ξ => by
    ext m
    rw [coeff_coefficientMap, LinearMap.comp_apply, wordProd_nil, raising_one]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [dividedE_zero, Module.End.one_apply, coeff_coefficientMap, wordProd_nil,
        Finsupp.single_zero, add_zero, if_pos rfl]
    · have h : dividedE C w l j p (coefficientMap w μ ξ) = 0 := by
        rw [eq_C_of_isEmpty (coefficientMap w μ ξ)]
        have h1 : pivot (R := R) w j 0 = 1 := Units.ext (by simp [pivot])
        simp [dividedE_apply, expAct_apply, h1, expSubst, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_C, hp]
      rw [h, coeff_zero, if_neg hp, map_zero, ite_self]
  | n + 1, w, μ, ξ => by
    rw [← Fin.cons_self_tail w]
    generalize w 0 = i
    generalize Fin.tail w = w'
    have hP : coefficientMap (Fin.cons i w' : Fin (n + 1) → I) μ ξ =
        ∑ r ∈ range (μ i + 1), X 0 ^ r * rename Fin.succ (coefficientMap w'
          (μ - Finsupp.single i r) (ξ.comp (LinearMap.mulLeft R (x i r)))) := by
      refine coeffFirst_ext fun a => ?_
      rw [coeffFirst_coefficientMap, map_sum]
      simp only [coeffFirst_X_zero_pow_mul]
      rw [Finset.sum_ite_eq]
      exact if_congr (by simp) rfl rfl
    rw [hP, map_sum]
    refine coeffFirst_ext fun a => ?_
    rw [coeffFirst_coefficientMap, map_sum]
    rcases eq_or_ne i j with rfl | hij
    · have hterm : ∀ r ∈ range (μ i + 1), coeffFirst a
          (dividedE C (Fin.cons i w' : Fin (n + 1) → I) l i p (X 0 ^ r * rename Fin.succ
            (coefficientMap w' (μ - Finsupp.single i r)
              (ξ.comp (LinearMap.mulLeft R (x i r)))))) =
          if r ≤ a ∧ a ≤ r + p then
            Ring.choose (stringWeight C l i (μ - Finsupp.single i r) - r - (r + p - a : ℕ))
              (a - r) • coefficientMap w' (μ - Finsupp.single i r + Finsupp.single i (r + p - a))
                ((ξ.comp (LinearMap.mulLeft R (x i r))).comp (raising l i (r + p - a)))
          else 0 := fun r _ => by
        rw [dividedE_cons_self C w' l i p r (z := stringWeight C l i (μ - Finsupp.single i r))
          fun m hm => by rw [pairing_eq_stringWeight,
            isWeightedHomogeneous_coefficientMap w' _ _ (mem_support_iff.1 hm)], map_sum]
        simp only [map_zsmul, coeffFirst_X_zero_pow_mul, dividedE_coefficientMap l i _ w']
        split_ifs with h
        · rw [sum_eq_single (r + p - a) (fun q hq hne => by
            rw [if_neg (by have := mem_range.1 hq; omega), smul_zero])
            (fun h' => absurd (mem_range.2 (by omega)) h'), if_pos (by omega),
            show p - (r + p - a) = a - r by omega]
        · exact sum_eq_zero fun q hq => by
            rw [if_neg (by have := mem_range.1 hq; omega), smul_zero]
      rw [sum_congr rfl hterm]
      split_ifs with ha
      swap
      · exact sum_eq_zero fun r hr => if_neg fun h => ha (by
          have := mem_range.1 hr
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega)
      ext m
      simp only [coeff_sum, coeff_coefficientMap, apply_ite (coeff m), coeff_zero]
      split_ifs with hm
      · set κ := Finsupp.weight (letterWeight w') m with hκ
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          raising_x_mul_self l i a p (wordProd_mem_weightPiece w' m), map_sum]
        simp only [map_zsmul]
        have ha' : a ≤ μ i + p := by simpa using ha
        refine Finset.sum_bij_ne_zero (fun r _ _ => a - r)
          (fun r _ h => ?_) (fun r _ h r' _ h' e => ?_) (fun t ht h => ?_) fun r _ h => ?_
        · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
          exact mem_range.2 (by omega)
        · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
          obtain ⟨h1', h2'⟩ := (ite_ne_right_iff.1 h').1
          omega
        · have ht' := mem_range.1 ht
          have hlt : a - t ≤ μ i := by
            by_contra hlt
            refine h ?_
            have hzero : κ i < p - t := by
              have := DFunLike.congr_fun hm i
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at this
              omega
            rw [raising_eq_zero_of_lt l hzero (wordProd_mem_weightPiece w' m), mul_zero, map_zero,
              smul_zero]
          refine ⟨a - t, mem_range.2 (by omega), ?_, by omega⟩
          rw [if_pos (by omega), coeff_smul, coeff_coefficientMap,
            if_pos (weight_eq_of_sub (q := a - t + p - a) hm ha' hlt (by omega))]
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
          rw [show a - t + p - a = p - t by omega, show a - (a - t) = t by omega,
            stringWeight_sub (q := p - t) hm ha' (by omega) hlt (by omega)]
          exact h
        · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 h).1
          have hr := mem_range.1 ‹r ∈ range (μ i + 1)›
          rw [if_pos ⟨h1, h2⟩, coeff_smul, coeff_coefficientMap,
            if_pos (weight_eq_of_sub (q := r + p - a) hm ha' (by omega) (by omega))]
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
          rw [show p - (a - r) = r + p - a by omega, show a - (a - r) = r by omega,
            show ((r + p - a : ℕ) : ℤ) = r + p - a by omega]
          congr 1
          congr 1
          rw [stringWeight_eq_of_weight (r := r) (q := r + p - a) hm ha' (by omega) (by omega)]
          omega
      · refine sum_eq_zero fun r hr => ?_
        split_ifs with h
        · rw [coeff_smul, coeff_coefficientMap, if_neg fun e => hm ?_, smul_zero]
          rw [e]
          have := mem_range.1 hr
          ext k
          rcases eq_or_ne k i with rfl | hk
          · simp_all
            omega
          · simp [Finsupp.single_eq_of_ne hk]
        · rfl
    · have hterm : ∀ r ∈ range (μ i + 1), coeffFirst a
          (dividedE C (Fin.cons i w' : Fin (n + 1) → I) l j p (X 0 ^ r * rename Fin.succ
            (coefficientMap w' (μ - Finsupp.single i r)
              (ξ.comp (LinearMap.mulLeft R (x i r)))))) =
          if a = r then coefficientMap w' (μ - Finsupp.single i r + Finsupp.single j p)
            ((ξ.comp (LinearMap.mulLeft R (x i r))).comp (raising l j p)) else 0 := fun r _ => by
        rw [dividedE_cons_of_ne C w' l i hij, coeffFirst_X_zero_pow_mul,
          dividedE_coefficientMap l j p w']
      rw [sum_congr rfl hterm, Finset.sum_ite_eq]
      have hi : (μ + Finsupp.single j p) i = μ i := by simp [Finsupp.single_eq_of_ne hij]
      simp only [hi, mem_range, Nat.lt_succ_iff]
      split_ifs
      swap
      · rfl
      have hw : μ - Finsupp.single i a + Finsupp.single j p =
          μ + Finsupp.single j p - Finsupp.single i a := by
        ext k
        rcases eq_or_ne k i with rfl | hk
        · simp [Finsupp.single_eq_of_ne hij]
        · simp [Finsupp.single_eq_of_ne hk]
      rw [hw]
      congr 1
      refine LinearMap.ext fun u => ?_
      simp [raising_x_mul_of_ne l hij]

/-- The matrix coefficients of the integrable quotient are regular on the tower. -/
theorem coefficientMap_mem_bottSamelson (l : I → ℕ) : ∀ {n : ℕ} (w : Fin n → I)
    (ν : I →₀ ℕ) {ξ : DividedPresentation C R →ₗ[R] R},
    (∀ u ∈ integrableKernel C R l, ξ u = 0) →
      coefficientMap w ν ξ ∈ bottSamelson C (fun j => (l j : ℤ)) w
  | 0, _, _, _, _ => by simp
  | n + 1, w, ν, ξ, hξ => by
    classical
    rw [← Fin.cons_self_tail w, mem_bottSamelson_cons]
    set i := w 0
    set w' := Fin.tail w
    set P := coefficientMap (Fin.cons i w' : Fin (n + 1) → I) ν ξ with hP
    refine ⟨fun a => ?_, (cech_eq_zero_iff C w' _).2 fun m d hd => ?_⟩
    · rw [hP, coeffFirst_coefficientMap]
      split_ifs
      · exact coefficientMap_mem_bottSamelson l w' _ fun u hu =>
          hξ _ (mul_mem_integrableKernel _ hu)
      · exact zero_mem _
    set κ := Finsupp.weight (letterWeight w') m with hκ
    set N := (finSuccEquiv R n P).natDegree + 1 + d.natAbs + κ i + 1 with hN
    rw [coeff_chart C w' _ (N := N) (by omega), coeff_sum]
    -- the term of the exponent `a` pairs `ξ` with one term of the rank-one identity
    have hterm : ∀ a : ℕ, coeff m (if 0 ≤ d + a then (-1) ^ (d + a).toNat *
        dividedE C w' (fun j => (l j : ℤ)) i (d + a).toNat (coeffFirst a P) else 0) =
        if 0 ≤ d + a ∧ a ≤ ν i ∧ κ = ν - Finsupp.single i a + Finsupp.single i (d + a).toNat
          then ξ ((-1 : ℤ) ^ (d + a).toNat •
            (x i a * raising (fun j => (l j : ℤ)) i (d + a).toNat (wordProd w' m))) else 0 := by
      intro a
      by_cases h0 : 0 ≤ d + a
      · rw [if_pos h0, hP, coeffFirst_coefficientMap]
        split_ifs with ha h h
        · rw [dividedE_coefficientMap, ← map_one MvPolynomial.C, ← map_neg, ← map_pow,
            coeff_C_mul, coeff_coefficientMap, if_pos h.2.2, LinearMap.comp_apply,
            LinearMap.comp_apply, LinearMap.mulLeft_apply, map_zsmul, zsmul_eq_mul]
          push_cast
          rfl
        · rw [dividedE_coefficientMap, ← map_one MvPolynomial.C, ← map_neg, ← map_pow,
            coeff_C_mul, coeff_coefficientMap, if_neg fun e => h ⟨h0, ha, e⟩, mul_zero]
        · exact absurd h.2.1 ha
        · simp
      · rw [if_neg h0, if_neg fun h => h0 h.1, coeff_zero]
    simp only [hterm]
    by_cases hw : ∀ a : ℕ, 0 ≤ d + a → a ≤ ν i →
        κ ≠ ν - Finsupp.single i a + Finsupp.single i (d + a).toNat
    · exact sum_eq_zero fun a _ => if_neg fun h => hw a h.1 h.2.1 h.2.2
    push Not at hw
    obtain ⟨a₀, ha₀, ha₀', hκ₀⟩ := hw
    have hall : ∀ a : ℕ, 0 ≤ d + a → a ≤ ν i →
        κ = ν - Finsupp.single i a + Finsupp.single i (d + a).toNat := fun a ha ha' => by
      ext j
      have hj := DFunLike.congr_fun hκ₀ j
      rcases eq_or_ne j i with rfl | h
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hj ⊢
        omega
      · simpa [Finsupp.single_eq_of_ne h] using hj
    have hνi : (ν i : ℤ) = κ i - d := by
      have h := DFunLike.congr_fun hκ₀ i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at h
      omega
    have hk : stringWeight C (fun j => (l j : ℤ)) i κ < -d := by
      rw [pairing_eq_stringWeight, ← hκ] at hd
      omega
    have hone := hξ _ (sum_x_mul_raising_mem_integrableKernel l i
      (wordProd_mem_weightPiece w' m) hk)
    rw [map_sum, ← hκ] at hone
    refine Eq.trans ?_ hone
    refine Finset.sum_bij_ne_zero (fun a _ _ => (d + a).toNat)
      (fun a _ h => ?_) (fun a _ h b _ h' e => ?_) (fun q hq h => ?_) fun a _ h => ?_
    · obtain ⟨h1, h2, -⟩ := (ite_ne_right_iff.1 h).1
      exact mem_range.2 (by omega)
    · have := (ite_ne_right_iff.1 h).1.1
      have := (ite_ne_right_iff.1 h').1.1
      omega
    · rw [map_zsmul, apply_ite ξ, map_zero] at h
      have h0 : 0 ≤ -d + q := by
        by_contra hneg
        exact h (by rw [if_neg hneg, smul_zero])
      have hq' := mem_range.1 hq
      refine ⟨(-d + q).toNat, mem_range.2 (by omega), ?_, by omega⟩
      rw [show (d + ((-d + q).toNat : ℕ)).toNat = q by omega,
        if_pos ⟨by omega, by omega, by convert hall (-d + q).toNat (by omega) (by omega) using 3
                                       omega⟩]
      rw [map_zsmul]
      rwa [if_pos h0] at h
    · obtain ⟨h1, h2, h3⟩ := (ite_ne_right_iff.1 h).1
      rw [if_pos ⟨h1, h2, h3⟩, if_pos (by omega)]
      rw [show (-d + ((d + a).toNat : ℕ)).toNat = a by omega]

end DividedPresentation

end Canon

end
