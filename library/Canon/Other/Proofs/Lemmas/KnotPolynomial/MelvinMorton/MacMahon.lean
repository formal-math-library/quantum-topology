import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.MasterTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# MacMahon's master theorem for matrices of power series

For a square matrix of power series whose constant terms strictly raise a rank on the indices,
the coefficient of `X ^ d` of the master term of exponents `m` vanishes once the exponents are
large, and their sum is the coefficient of the inverse of `det (1 - M)`. The indices are rescaled
by powers of a root of `X`, which turns every entry into a multiple of the variable. For matrices
with the two entries a crossing gives to its rows the master term is a product over the crossings.
-/

namespace Canon.MelvinMorton

open Finset PowerSeries
open Canon.FiniteType.WKnot (rowForm masterTerm)

section Scaling

variable {V R S : Type*} [Fintype V] [CommRing R] [CommRing S]

/-- A ring map commutes with master terms. -/
theorem map_masterTerm (f : R →+* S) (M : Matrix V V R) (m : V → ℕ) :
    f (masterTerm M m) = masterTerm (M.map f) m := by
  rw [masterTerm, masterTerm, ← MvPolynomial.coeff_map]
  simp [rowForm, map_prod, map_sum]

/-- Scaling the rows scales a master term by the powers of the factors. -/
theorem masterTerm_rowScale (a : V → R) (M : Matrix V V R) (m : V → ℕ) :
    masterTerm (Matrix.of fun v w => a v * M v w) m = (∏ v, a v ^ m v) * masterTerm M m := by
  have h : ∀ v, rowForm (Matrix.of fun v w => a v * M v w) v =
      MvPolynomial.C (a v) * rowForm M v := fun v => by
    simp [rowForm, mul_sum, mul_assoc]
  simp only [masterTerm, h, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
    MvPolynomial.coeff_C_mul]

/-- Scaling the variables scales the coefficients. -/
theorem coeff_aeval_C_mul_X (c : V → R) (P : MvPolynomial V R) (s : V →₀ ℕ) :
    (MvPolynomial.aeval (fun w => MvPolynomial.C (c w) * MvPolynomial.X w) P).coeff s =
      (∏ w, c w ^ s w) * P.coeff s := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  | monomial u a =>
    have hu : MvPolynomial.aeval (fun w => MvPolynomial.C (c w) * MvPolynomial.X w)
        (MvPolynomial.monomial u a) = MvPolynomial.monomial u (a * ∏ w, c w ^ u w) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod]
      rw [MvPolynomial.monomial_eq, map_mul, mul_assoc,
        Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    classical
    rw [hu, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

/-- Scaling the columns scales a master term by the powers of the factors. -/
theorem masterTerm_colScale (c : V → R) (M : Matrix V V R) (m : V → ℕ) :
    masterTerm (Matrix.of fun v w => M v w * c w) m = (∏ w, c w ^ m w) * masterTerm M m := by
  have h : ∀ v, rowForm (Matrix.of fun v w => M v w * c w) v =
      MvPolynomial.aeval (fun w => MvPolynomial.C (c w) * MvPolynomial.X w) (rowForm M v) :=
    fun v => by simp [rowForm, map_sum, mul_assoc]
  simp only [masterTerm, h, ← map_pow, ← map_prod, coeff_aeval_C_mul_X]
  simp

/-- A zero column kills the master terms with a positive exponent there. -/
theorem masterTerm_updateCol_zero [DecidableEq V] (M : Matrix V V R) (v₀ : V) (m : V → ℕ) :
    masterTerm (M.updateCol v₀ 0) m = if m v₀ = 0 then masterTerm M m else 0 := by
  rw [show M.updateCol v₀ 0 =
      Matrix.of fun v w => M v w * Function.update (1 : V → R) v₀ 0 w by
    ext v w
    rcases eq_or_ne w v₀ with rfl | h <;> simp [*], masterTerm_colScale]
  have hp : ∏ w, Function.update (1 : V → R) v₀ 0 w ^ m w = (0 : R) ^ m v₀ := by
    rw [prod_eq_single v₀ (fun w _ h => by simp [h]) (by simp)]
    simp
  rw [hp]
  split_ifs with h <;> simp [h]

end Scaling

section Series

variable {V R : Type*} [Fintype V] [CommRing R] {M : Matrix V V R⟦X⟧} {rank : V → ℕ} {N : ℕ}

omit [Fintype V] in
/-- The matrix obtained by rescaling the indices by powers of a root of the variable. -/
private theorem exists_rescale (hr : ∀ v, rank v ≤ N)
    (hM : ∀ v w, constantCoeff (M v w) ≠ 0 → rank v < rank w) :
    ∃ Q : Matrix V V R⟦X⟧, (∀ v w, (X : R⟦X⟧) ^ rank v * (X * Q v w) =
      expand (N + 1) N.succ_ne_zero (M v w) * X ^ rank w) := by
  have h : ∀ v w, ∃ q : R⟦X⟧, (X : R⟦X⟧) ^ rank v * (X * q) =
      expand (N + 1) N.succ_ne_zero (M v w) * X ^ rank w := by
    intro v w
    by_cases h0 : constantCoeff (M v w) = 0
    · obtain ⟨g, hg⟩ := X_dvd_iff.2 h0
      refine ⟨X ^ (N - rank v + rank w) * expand (N + 1) N.succ_ne_zero g, ?_⟩
      rw [hg, map_mul, expand_X, pow_add _ (N - rank v)]
      have : (X : R⟦X⟧) ^ rank v * X * X ^ (N - rank v) = X ^ (N + 1) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        have := hr v
        omega
      linear_combination (X ^ rank w * expand (N + 1) N.succ_ne_zero g) * this
    · refine ⟨X ^ (rank w - (rank v + 1)) * expand (N + 1) N.succ_ne_zero (M v w), ?_⟩
      have : (X : R⟦X⟧) ^ rank v * X * X ^ (rank w - (rank v + 1)) = X ^ rank w := by
        rw [← pow_succ, ← pow_add]
        congr 1
        have := hM v w h0
        omega
      linear_combination expand (N + 1) N.succ_ne_zero (M v w) * this
  choose Q hQ using h
  exact ⟨Q, hQ⟩

/-- The rescaled master term is the master term at a power of the variable. -/
private theorem expand_masterTerm {Q : Matrix V V R⟦X⟧}
    (hQ : ∀ v w, (X : R⟦X⟧) ^ rank v * (X * Q v w) =
      expand (N + 1) N.succ_ne_zero (M v w) * X ^ rank w) (m : V → ℕ) :
    expand (N + 1) N.succ_ne_zero (masterTerm M m) =
      masterTerm (Matrix.of fun v w => X * Q v w) m := by
  refine X_pow_mul_cancel (k := ∑ v, rank v * m v) ?_
  have h := congrArg (fun A => masterTerm A m) (show
    (Matrix.of fun v w => (X : R⟦X⟧) ^ rank v * (Matrix.of fun v w => X * Q v w) v w) =
      Matrix.of fun v w => M.map (expand (N + 1) N.succ_ne_zero).toRingHom v w * X ^ rank w from
    Matrix.ext hQ)
  rw [masterTerm_rowScale (fun v => (X : R⟦X⟧) ^ rank v),
    masterTerm_colScale (fun w => (X : R⟦X⟧) ^ rank w), ← map_masterTerm] at h
  simp only [← pow_mul, prod_pow_eq_pow_sum] at h
  exact h.symm

/-- A coefficient of a master term vanishes once the exponents are large. -/
theorem coeff_masterTerm_eq_zero (hr : ∀ v, rank v ≤ N)
    (hM : ∀ v w, constantCoeff (M v w) ≠ 0 → rank v < rank w) {d : ℕ} {m : V → ℕ}
    (hm : (N + 1) * d < ∑ v, m v) : coeff d (masterTerm M m) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_rescale hr hM
  rw [← coeff_expand_mul (N + 1) N.succ_ne_zero, expand_masterTerm hQ,
    masterTerm_rowScale (fun _ : V => (X : R⟦X⟧)), prod_pow_eq_pow_sum, coeff_X_pow_mul',
    if_neg (by omega)]

variable [DecidableEq V]

/-- The master terms below a bound add up to the coefficients of the inverse of the
determinant. -/
theorem sum_coeff_masterTerm (hr : ∀ v, rank v ≤ N)
    (hM : ∀ v w, constantCoeff (M v w) ≠ 0 → rank v < rank w) {d K : ℕ} (hK : (N + 1) * d < K)
    {F : R⟦X⟧} (hF : (1 - M).det * F = 1) :
    ∑ m ∈ Fintype.piFinset (fun _ : V => range K), coeff d (masterTerm M m) = coeff d F := by
  obtain ⟨Q, hQ⟩ := exists_rescale hr hM
  set φ := (expand (R := R) (N + 1) N.succ_ne_zero).toRingHom with hφ
  set M' : Matrix V V R⟦X⟧ := Matrix.of fun v w => X * Q v w with hM'
  set S := ∑ m ∈ Fintype.piFinset (fun _ : V => range K), masterTerm M m with hS
  have hdet : (1 - M').det = φ (1 - M).det := by
    refine X_pow_mul_cancel (k := ∑ v, rank v) ?_
    have h : Matrix.diagonal (fun v => (X : R⟦X⟧) ^ rank v) * (1 - M') =
        φ.mapMatrix (1 - M) * Matrix.diagonal fun v => (X : R⟦X⟧) ^ rank v := by
      ext v w
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, map_sub, map_one, Matrix.sub_apply,
        Matrix.sub_apply, mul_sub, sub_mul, hM', Matrix.of_apply, hQ]
      rcases eq_or_ne v w with rfl | h <;> simp [*, φ]
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal,
      prod_pow_eq_pow_sum] at h'
    rw [h', mul_comm]
  set I : Ideal R⟦X⟧ := Ideal.span {X ^ K}
  let π := Ideal.Quotient.mk I
  have hJ : ((Ideal.span {(X : R⟦X⟧)}).map π) ^ K = ⊥ := by
    rw [← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.map_quotient_self]
  have hmem : ∀ v w, (M'.map π) v w ∈ (Ideal.span {(X : R⟦X⟧)}).map π := fun v w =>
    Ideal.mem_map_of_mem π (Ideal.mem_span_singleton.2 (Dvd.intro _ rfl))
  have hmaster := FiniteType.WKnot.det_one_sub_mul_sum_masterTerm hJ _ hmem
  have h1 : π (φ ((1 - M).det * S - 1)) = 0 := by
    rw [map_sub, map_mul, map_one, map_sub, map_mul, map_one, ← hdet, RingHom.map_det, map_sub,
      map_one, hS, map_sum, map_sum]
    simp only [show ∀ m, φ (masterTerm M m) = masterTerm M' m from expand_masterTerm hQ,
      map_masterTerm]
    exact sub_eq_zero.2 hmaster
  have h2 : ∀ e ≤ d, coeff e ((1 - M).det * S - 1) = 0 := by
    intro e he
    rw [← coeff_expand_mul (N + 1) N.succ_ne_zero]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    change coeff _ (φ ((1 - M).det * S - 1)) = 0
    rw [hg, coeff_X_pow_mul', if_neg]
    have := Nat.mul_le_mul_left (N + 1) he
    omega
  have h3 : S - F = F * ((1 - M).det * S - 1) := by linear_combination -S * hF
  rw [← map_sum, ← hS, ← sub_eq_zero, ← map_sub, h3, coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [h2 p.2 ((mem_antidiagonal.1 hp).symm ▸ Nat.le_add_left _ _), mul_zero]

/-- The determinant of `1 - M` has constant term one. -/
theorem constantCoeff_det_one_sub (hM : ∀ v w, constantCoeff (M v w) ≠ 0 → rank v < rank w) :
    constantCoeff (1 - M).det = 1 := by
  rw [RingHom.map_det]
  have h : Matrix.BlockTriangular ((constantCoeff).mapMatrix (1 - M)) rank := fun v w hvw => by
    have hne : v ≠ w := by rintro rfl; exact lt_irrefl _ hvw
    have : constantCoeff (M v w) = 0 := by
      by_contra h; exact absurd (hM v w h) hvw.not_gt
    simp [hne, this]
  rw [h.det]
  refine prod_eq_one fun k _ => ?_
  rw [show Matrix.toSquareBlock (RingHom.mapMatrix constantCoeff (1 - M)) rank k = 1 by
    ext ⟨v, hv⟩ ⟨w, hw⟩
    have : constantCoeff (M v w) = 0 := by
      by_contra h; exact absurd (hM v w h) (hv.trans hw.symm).not_lt
    simp [Matrix.toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff, this], Matrix.det_one]

end Series

/-- The indices along one cycle are ranked by the number of steps from a given one. -/
theorem exists_rank_of_forall_iterate {V : Type*} [Fintype V] {σ : Equiv.Perm V} {v₀ : V}
    (h : ∀ v, ∃ k, σ^[k] v₀ = v) :
    ∃ rank : V → ℕ, rank v₀ = 0 ∧ (∀ v, rank v < Fintype.card V) ∧
      ∀ v, σ v ≠ v₀ → rank v < rank (σ v) := by
  classical
  refine ⟨fun v => Nat.find (h v), (Nat.find_eq_zero _).2 rfl, fun v => ?_, fun v hv => ?_⟩
  · by_contra hlt
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Nat.find (h v) + 1) => σ^[(i : ℕ)] v₀)
      (by simp only [not_lt] at hlt; simpa using hlt)
    have key : ∀ a b : ℕ, a < b → b ≤ Nat.find (h v) → σ^[a] v₀ = σ^[b] v₀ → False := by
      intro a b hab hb e
      refine Nat.find_min (h v) (m := a + (Nat.find (h v) - b)) (by omega) ?_
      rw [Nat.add_comm, Function.iterate_add_apply, e, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hb]
      exact Nat.find_spec (h v)
    have := i.isLt
    have := j.isLt
    rcases lt_trichotomy (i : ℕ) j with hl | hl | hl
    · exact key _ _ hl (by omega) heq
    · exact hij (Fin.ext hl)
    · exact key _ _ hl (by omega) heq.symm
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find (h (σ v)) = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => hv (((Nat.find_eq_zero _).1 h0).symm)
    show Nat.find (h v) < Nat.find (h (σ v))
    rw [hk, Nat.lt_succ_iff]
    by_contra hlt
    have hk' := Nat.find_spec (h (σ v))
    rw [hk, Function.iterate_succ_apply'] at hk'
    exact hlt (Nat.find_min' (h v) (σ.injective hk'))

section Crossing

variable {C R : Type*} [Fintype C] [DecidableEq C] [CommRing R] (σ : Equiv.Perm (C × Bool))
  (p q r : C → R)

/-- The matrix of the crossings: the upper visit of `c` passes `p c` to its successor, the lower
one `q c` to its own successor and `r c` to that of the upper one. -/
def crossingMatrix : Matrix (C × Bool) (C × Bool) R :=
  Matrix.of fun v => if v.2 then Pi.single (σ v) (p v.1) else
    Pi.single (σ v) (q v.1) + Pi.single (σ (v.1, true)) (r v.1)

omit [Fintype C] in
/-- A ring map carries a crossing matrix with a zero column to another. -/
theorem map_crossingMatrix_updateCol {S : Type*} [CommRing S] (f : R →+* S) (v₀ : C × Bool) :
    ((crossingMatrix σ p q r).updateCol v₀ 0).map f =
      (crossingMatrix σ (f ∘ p) (f ∘ q) (f ∘ r)).updateCol v₀ 0 := by
  ext ⟨i, e⟩ j
  rcases eq_or_ne j v₀ with rfl | h
  · simp
  · cases e <;> simp [h, crossingMatrix, Pi.single_apply, apply_ite f]

/-- The master term of the crossings is the product of their weights at the labels of the edges. -/
theorem masterTerm_crossingMatrix (m : C × Bool → ℕ) :
    masterTerm (crossingMatrix σ p q r) m =
      ∏ c, if m (σ (c, true)) + m (σ (c, false)) = m (c, true) + m (c, false) ∧
          m (c, true) ≤ m (σ (c, true)) then
        p c ^ m (c, true) * q c ^ m (σ (c, false)) *
          r c ^ (m (σ (c, true)) - m (c, true)) *
          ((m (c, false)).choose (m (σ (c, false))) : R)
      else 0 := by
  have hne : ∀ c, σ (c, true) ≠ σ (c, false) := fun c h => by simpa using σ.injective h
  have hsingle : ∀ (a : C × Bool) (x : R), ∑ j, MvPolynomial.C (Pi.single (M := fun _ => R) a x j)
      * MvPolynomial.X j = MvPolynomial.C x * MvPolynomial.X a := fun a x => by
    rw [sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
    simp
  have hT : ∀ c, rowForm (crossingMatrix σ p q r) (c, true) =
      MvPolynomial.C (p c) * MvPolynomial.X (σ (c, true)) := fun c => by
    simp [rowForm, crossingMatrix, hsingle]
  have hF : ∀ c, rowForm (crossingMatrix σ p q r) (c, false) =
      MvPolynomial.C (q c) * MvPolynomial.X (σ (c, false)) +
        MvPolynomial.C (r c) * MvPolynomial.X (σ (c, true)) := fun c => by
    simp [rowForm, crossingMatrix, add_mul, sum_add_distrib, hsingle]
  let e : C → ℕ → (C × Bool →₀ ℕ) := fun c k =>
    Finsupp.single (σ (c, false)) k +
      Finsupp.single (σ (c, true)) (m (c, true) + (m (c, false) - k))
  let w : C → ℕ → R := fun c k => p c ^ m (c, true) * q c ^ k * r c ^ (m (c, false) - k) *
    ((m (c, false)).choose k : R)
  have hprod : ∏ v, rowForm (crossingMatrix σ p q r) v ^ m v =
      ∏ c, ∑ k ∈ range (m (c, false) + 1), MvPolynomial.monomial (e c k) (w c k) := by
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun c _ => ?_
    rw [Fintype.prod_bool, hT, hF, add_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [e, w, MvPolynomial.monomial_single_add, MvPolynomial.C_mul_X_pow_eq_monomial.symm,
      mul_pow, ← map_pow, pow_add, map_mul, map_natCast]
    ring
  rw [masterTerm, hprod, prod_univ_sum, MvPolynomial.coeff_sum]
  have hval : ∀ (f : C → ℕ) c, (∑ c, e c (f c)) (σ (c, false)) = f c ∧
      (∑ c, e c (f c)) (σ (c, true)) = m (c, true) + (m (c, false) - f c) := fun f c => by
    constructor <;>
    · rw [Finsupp.finsetSum_apply, sum_eq_single c (fun c' _ h => by simp [e, h]) (by simp)]
      simp [e, hne c, (hne c).symm]
  have hmono : ∀ f : C → ℕ, ∏ c, MvPolynomial.monomial (e c (f c)) (w c (f c)) =
      MvPolynomial.monomial (∑ c, e c (f c)) (∏ c, w c (f c)) := fun f => by
    rw [MvPolynomial.monomial_sum_index]
    simp only [map_prod, ← prod_mul_distrib, MvPolynomial.C_mul_monomial, mul_one]
  simp only [hmono, MvPolynomial.coeff_monomial]
  have hiff : ∀ f : C → ℕ, (∑ c, e c (f c)) = Finsupp.equivFunOnFinite.symm m ↔
      ∀ c, f c = m (σ (c, false)) ∧ m (c, true) + (m (c, false) - f c) = m (σ (c, true)) :=
    fun f => by
      refine ⟨fun h c => ?_, fun h => Finsupp.ext fun v => ?_⟩
      · exact ⟨by rw [← (hval f c).1, h]; simp, by rw [← (hval f c).2, h]; simp⟩
      · obtain ⟨⟨c, b⟩, rfl⟩ := σ.surjective v
        cases b
        · simp [(hval f c).1, (h c).1]
        · simp [(hval f c).2, (h c).2]
  simp only [hiff]
  by_cases hall : ∀ c, m (σ (c, true)) + m (σ (c, false)) = m (c, true) + m (c, false) ∧
      m (c, true) ≤ m (σ (c, true))
  · rw [sum_eq_single_of_mem (fun c => m (σ (c, false)))
      (by simp only [Fintype.mem_piFinset, mem_range]; intro c; have := hall c; omega)
      (fun f _ hf => if_neg fun h => hf (funext fun c => (h c).1)),
      if_pos fun c => ⟨rfl, by have := hall c; beta_reduce; omega⟩]
    refine prod_congr rfl fun c _ => ?_
    rw [if_pos (hall c)]
    simp only [w]
    have := hall c
    rw [show m (c, false) - m (σ (c, false)) = m (σ (c, true)) - m (c, true) by omega]
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    rw [sum_eq_zero fun f hf => if_neg fun h => hc ?_, prod_eq_zero (mem_univ c) (if_neg hc)]
    have := h c
    have := mem_range.1 (Fintype.mem_piFinset.1 hf c)
    omega

/-- If the constant terms of the `r c` vanish and `σ` is one cycle, the crossing matrix with a
zero column at `v₀` raises the rank along the cycle from `v₀`. -/
theorem exists_rank_crossingMatrix {σ : Equiv.Perm (C × Bool)}
    {p q r : C → R⟦X⟧} {v₀ : C × Bool} (h : ∀ v, ∃ k, σ^[k] v₀ = v)
    (hr : ∀ c, constantCoeff (r c) = 0) :
    ∃ rank : C × Bool → ℕ, (∀ v, rank v ≤ Fintype.card (C × Bool)) ∧
      ∀ v w, constantCoeff ((crossingMatrix σ p q r).updateCol v₀ 0 v w) ≠ 0 →
        rank v < rank w := by
  obtain ⟨rank, -, hlt, hstep⟩ := exists_rank_of_forall_iterate h
  refine ⟨rank, fun v => (hlt v).le, fun v w hne => ?_⟩
  rcases eq_or_ne w v₀ with rfl | hw
  · simp at hne
  rw [Matrix.updateCol_ne hw] at hne
  have hwv : w = σ v := by
    by_contra hwv
    obtain ⟨c, b⟩ := v
    refine hne ?_
    cases b <;> rcases eq_or_ne w (σ (c, true)) with rfl | h' <;>
      simp_all [crossingMatrix]
  subst hwv
  exact hstep v hw

end Crossing

end Canon.MelvinMorton
