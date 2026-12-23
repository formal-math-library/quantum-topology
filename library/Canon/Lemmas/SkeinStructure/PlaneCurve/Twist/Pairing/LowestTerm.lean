/-
The lowest term of the pairing of two Schur functions.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.ContentSum
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.PrincipalValue
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.ProductDiagrams
import Canon.Lemmas.Young.Covers
import Canon.Lemmas.Young.HookLengthRow

/-!
# The lowest term of the pairing

At `A = 0` the twist of `s_ρ`, specialised, begins at `Q ^ L(ρ)` with coefficient `1`, `L(ρ)` the
twist exponent plus the sum of the row indices of the cells.  Down the order of dominance `L`
increases, so for `|μ| = |ν| = n` the pairing begins at `Q ^ L(μ + ν)`, and
`2 L(μ + ν)` is a sum of a function of `μ`, one of `ν` and `-2 ∑ μ_i ν_i`.  By the inequality of
rearrangement the diagonal is the only lowest term of the determinant, which is not zero.

## Main results

* `SkeinStructure.PlaneCurve.lowExponent_lt_of_dominated`
* `SkeinStructure.PlaneCurve.det_pairingMatrix_ne_zero`
-/

noncomputable section

open Finset
open SymmetricFunction (schur schurBasis)

namespace SkeinStructure.PlaneCurve

/-- An antitone weighting of differences with nonnegative partial sums. -/
theorem mul_sum_le_sum_mul {w d : ℕ → ℤ} (hw : Antitone w)
    (hd : ∀ k, 0 ≤ ∑ i ∈ range k, d i) (M : ℕ) :
    w M * ∑ i ∈ range M, d i ≤ ∑ i ∈ range M, w i * d i := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := mul_le_mul_of_nonneg_right (hw M.le_succ) (hd (M + 1))
    rw [sum_range_succ] at h1
    rw [sum_range_succ, sum_range_succ]
    nlinarith

/-- Summation by parts against the linear weight. -/
theorem sum_sub_mul_eq (d : ℕ → ℤ) (M : ℕ) :
    ∑ i ∈ range M, ((M : ℤ) - i) * d i = ∑ k ∈ range M, ∑ i ∈ range (k + 1), d i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ (fun k => ∑ i ∈ range (k + 1), d i), ← ih, sum_range_succ,
      sum_range_succ, ← add_assoc, ← sum_add_distrib]
    push_cast
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring

/-- The lowest exponent of the twist of a Schur function at `A = 0`. -/
def lowExponent (ρ : YoungDiagram) : ℕ := twistExponent ρ + ∑ c ∈ ρ.cells, c.1

/-- The lowest exponent through the rows. -/
theorem two_mul_lowExponent (ρ : YoungDiagram) {M : ℕ} (hM : ρ.colLen 0 ≤ M) :
    2 * (lowExponent ρ : ℤ) = 2 * (ρ.cells.card.choose 2 : ℕ) + ρ.cells.card +
      ∑ i ∈ range M, (4 * i * (ρ.rowLen i : ℤ) - (ρ.rowLen i : ℤ) ^ 2) := by
  have htri : ∀ r : ℕ, 2 * ∑ j ∈ range r, (j : ℤ) + r = (r : ℤ) ^ 2 := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      push_cast
      linear_combination ih
  have htw : (twistExponent ρ : ℤ) = (ρ.cells.card.choose 2 : ℕ) - ρ.contentSum :=
    Int.toNat_of_nonneg (sub_nonneg.2 (contentSum_le ρ))
  have hcard : (ρ.cells.card : ℤ) = ∑ c ∈ ρ.cells, (1 : ℤ) := by simp
  rw [lowExponent, Nat.cast_add, htw, YoungDiagram.contentSum, Nat.cast_sum,
    show (2 : ℤ) * ((ρ.cells.card.choose 2 : ℕ) - ∑ c ∈ ρ.cells, ((c.2 : ℤ) - c.1) +
        ∑ c ∈ ρ.cells, (c.1 : ℤ)) = 2 * (ρ.cells.card.choose 2 : ℕ) + ρ.cells.card +
        ∑ c ∈ ρ.cells, (4 * (c.1 : ℤ) - (2 * c.2 + 1)) from ?_]
  · rw [YoungDiagram.sum_cells_eq_sum_rows ρ hM]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul,
      mul_one]
    linear_combination -(htri (ρ.rowLen i))
  · simp only [hcard, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring

/-- Down the order of dominance the lowest exponent increases. -/
theorem lowExponent_lt_of_dominated {ρ σ : YoungDiagram} (hcard : ρ.cells.card = σ.cells.card)
    (hdom : ∀ k, ∑ i ∈ range k, ρ.rowLen i ≤ ∑ i ∈ range k, σ.rowLen i) (hne : ρ ≠ σ) :
    lowExponent σ < lowExponent ρ := by
  set M := max (ρ.colLen 0) (σ.colLen 0) with hM
  set d : ℕ → ℤ := fun i => (σ.rowLen i : ℤ) - ρ.rowLen i with hd
  have hS : ∀ k, 0 ≤ ∑ i ∈ range k, d i := fun k => by
    simp only [hd, sum_sub_distrib, sub_nonneg]
    exact_mod_cast hdom k
  have htot : ∑ i ∈ range M, d i = 0 := by
    simp only [hd, sum_sub_distrib, sub_eq_zero]
    have h1 := YoungDiagram.sum_cells_eq_sum_rows (μ := σ) (N := M) (by omega) fun _ => (1 : ℤ)
    have h2 := YoungDiagram.sum_cells_eq_sum_rows (μ := ρ) (N := M) (by omega) fun _ => (1 : ℤ)
    simp only [sum_const, card_range, nsmul_one] at h1 h2
    rw [← h1, ← h2, hcard]
  have hsq := mul_sum_le_sum_mul (w := fun i => (σ.rowLen i : ℤ) + ρ.rowLen i)
    (fun i j hij => by
      have := σ.rowLen_anti i j hij
      have := ρ.rowLen_anti i j hij
      simp only
      omega) hS M
  rw [htot, mul_zero] at hsq
  have hlin : 0 < ∑ i ∈ range M, ((M : ℤ) - i) * d i := by
    rw [sum_sub_mul_eq]
    refine sum_pos' (fun k _ => hS _) ?_
    by_contra hall
    push Not at hall
    have hzero : ∀ k ≤ M, ∑ i ∈ range k, d i = 0 := fun k hk => by
      rcases k with _ | k
      · simp
      · exact le_antisymm (hall k (mem_range.2 hk)) (hS _)
    refine hne (TopologicalVertex.rowLen_injOn (n := M) (by omega) (by omega) fun i => ?_)
    have h1 := hzero ((i : ℕ) + 1) i.isLt
    rw [sum_range_succ, hzero i i.isLt.le, zero_add] at h1
    simp only [hd] at h1
    omega
  have e1 := two_mul_lowExponent ρ (M := M) (by omega)
  have e2 := two_mul_lowExponent σ (M := M) (by omega)
  have e3 : ∑ i ∈ range M, ((M : ℤ) - i) * d i =
      ∑ i ∈ range M, (i : ℤ) * ρ.rowLen i - ∑ i ∈ range M, (i : ℤ) * σ.rowLen i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, htot, mul_zero, zero_sub]
    simp only [hd, mul_sub, sum_sub_distrib, neg_sub]
  have e4 : ∑ i ∈ range M, ((σ.rowLen i : ℤ) + ρ.rowLen i) * d i =
      ∑ i ∈ range M, (σ.rowLen i : ℤ) ^ 2 - ∑ i ∈ range M, (ρ.rowLen i : ℤ) ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [hd]; ring
  simp only [sum_sub_distrib, mul_assoc, ← mul_sum, hcard] at e1 e2
  have : (lowExponent σ : ℤ) < lowExponent ρ := by linarith
  exact_mod_cast this

/-- The twist of a constant series, coefficient by coefficient after `A = 0`. -/
theorem coeff_map_evalSeries_twistSeries_C (g : MvPolynomial ℕ ℤ) (l : ℕ) :
    PowerSeries.coeff l (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
        (evalSeries (twistSeries (PowerSeries.C g)))) =
      ((schurBasis ℤ).repr g).sum fun ρ c => if twistExponent ρ ≤ l then
        c * PowerSeries.coeff (l - twistExponent ρ)
          (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (unknotEval (schur ℤ ρ))) else 0 := by
  classical
  set c := (schurBasis ℤ).repr g with hc
  have htwist : ∀ j, PowerSeries.coeff j (twistSeries (PowerSeries.C g)) =
      ∑ ρ ∈ c.support, if twistExponent ρ = j then c ρ • schur ℤ ρ else 0 := by
    intro j
    have hterm : ∀ ρ : YoungDiagram, (if twistExponent ρ ≤ j then
        PowerSeries.coeff (j - twistExponent ρ) (schurSeries ρ (PowerSeries.C g)) • schur ℤ ρ
          else 0) = if twistExponent ρ = j then c ρ • schur ℤ ρ else 0 := by
      intro ρ
      rcases lt_trichotomy (twistExponent ρ) j with h | rfl | h
      · rw [if_pos h.le, if_neg h.ne, schurSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C,
          if_neg (by omega), map_zero, Finsupp.zero_apply, zero_smul]
      · simp [schurSeries, PowerSeries.coeff_C, hc]
      · rw [if_neg h.not_ge, if_neg h.ne']
    rw [twistSeries, PowerSeries.coeff_mk]
    simp only [hterm]
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ => Finsupp.mem_support_iff.2 fun h0 => hρ ?_
    simp [h0]
  rw [PowerSeries.coeff_map, evalSeries, PowerSeries.coeff_mk, map_sum, Finsupp.sum]
  simp only [htwist, map_sum, apply_ite unknotEval, apply_ite (PowerSeries.coeff _),
    apply_ite (Polynomial.evalRingHom (0 : ℤ)), map_zero, map_zsmul]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_ite_eq]
  simp

variable {n : ℕ}

/-- The pairings of the Schur functions of degree `n`, at `A = 0`. -/
def pairingMatrix (n : ℕ) :
    Matrix {μ : YoungDiagram // μ.cells.card = n} {μ : YoungDiagram // μ.cells.card = n}
      (PowerSeries ℤ) :=
  fun μ ν => PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
    (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ.1 * schur ℤ ν.1))))

/-- The pairing begins with the term of the sum of the diagrams. -/
theorem exists_sum_diagram (μ ν : YoungDiagram) :
    ∃ σ : YoungDiagram, (∀ i, σ.rowLen i = μ.rowLen i + ν.rowLen i) ∧
      σ.cells.card = μ.cells.card + ν.cells.card := by
  set M := max (μ.colLen 0) (ν.colLen 0) with hM
  obtain ⟨σ, hσ, hrow⟩ := TopologicalVertex.exists_diagram_rowLen
    (a := fun i : Fin M => μ.rowLen i + ν.rowLen i) fun i j hij =>
      add_le_add (μ.rowLen_anti _ _ hij) (ν.rowLen_anti _ _ hij)
  have hall : ∀ i, σ.rowLen i = μ.rowLen i + ν.rowLen i := fun i => by
    rcases lt_or_ge i M with h | h
    · exact hrow ⟨i, h⟩
    · rw [JacobiTrudi.rowLen_eq_zero_of_colLen_le σ (hσ.trans h),
        JacobiTrudi.rowLen_eq_zero_of_colLen_le μ (show μ.colLen 0 ≤ i by omega),
        JacobiTrudi.rowLen_eq_zero_of_colLen_le ν (show ν.colLen 0 ≤ i by omega)]
  refine ⟨σ, hall, ?_⟩
  simp only [card_eq_sum_ones]
  rw [YoungDiagram.sum_cells_eq_sum_rows (μ := σ) hσ,
    YoungDiagram.sum_cells_eq_sum_rows (μ := μ) (N := M) (by omega),
    YoungDiagram.sum_cells_eq_sum_rows (μ := ν) (N := M) (by omega)]
  simp [hall, sum_add_distrib]

/-- The pairing of `μ` and `ν` begins at the lowest exponent of `μ + ν` with coefficient `1`. -/
theorem coeff_pairing {μ ν σ : YoungDiagram} (hσ : ∀ i, σ.rowLen i = μ.rowLen i + ν.rowLen i)
    (hcard : σ.cells.card = μ.cells.card + ν.cells.card) {l : ℕ} (hl : l ≤ lowExponent σ) :
    PowerSeries.coeff l (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))
        (evalSeries (twistSeries (PowerSeries.C (schur ℤ μ * schur ℤ ν))))) =
      if l = lowExponent σ then 1 else 0 := by
  classical
  rw [coeff_map_evalSeries_twistSeries_C, Finsupp.sum, sum_eq_single σ]
  · have hlow := coeff_unknotEval_schur_lowest σ
    rw [repr_schur_mul_eq_one hσ]
    split_ifs with h1 h2 h2
    · rw [one_mul, h2, lowExponent, Nat.add_sub_cancel_left, hlow.2]
    · rw [one_mul, hlow.1]
      simp only [lowExponent] at hl h2
      omega
    · simp only [lowExponent] at h1 h2
      omega
    · rfl
  · intro ρ hρ hne
    have hr := Finsupp.mem_support_iff.1 hρ
    have hc : ρ.cells.card = σ.cells.card := by
      rw [hcard]
      exact (TopologicalVertex.card_add_card_eq_of_coeff_ne_zero ρ μ ν _
        (by simpa [Finsupp.linearCombination_apply] using
          ((schurBasis ℤ).linearCombination_repr (schur ℤ μ * schur ℤ ν)).symm) hr).symm
    have hlt := lowExponent_lt_of_dominated hc (fun k => by
      simp only [hσ]
      exact sum_rowLen_le_of_repr_schur_mul_ne_zero hr k) hne
    split_ifs with h
    · simp only [lowExponent] at hlt hl
      rw [(coeff_unknotEval_schur_lowest ρ).1 _ (by omega), mul_zero]
    · rfl
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]
    simp

/-- The matrix of the pairings of degree `n` is nonsingular. -/
theorem det_pairingMatrix_ne_zero (n : ℕ) [Fintype {μ : YoungDiagram // μ.cells.card = n}]
    [DecidableEq {μ : YoungDiagram // μ.cells.card = n}] :
    (pairingMatrix n).det ≠ 0 := by
  let ι := {μ : YoungDiagram // μ.cells.card = n}
  choose σ hσ hσc using fun μ ν : ι => exists_sum_diagram μ.1 ν.1
  let e : ι → ι → ℕ := fun μ ν => lowExponent (σ μ ν)
  have hu : ∀ μ ν, ∃ u, pairingMatrix n μ ν = PowerSeries.X ^ e μ ν * u ∧
      PowerSeries.constantCoeff u = 1 := by
    intro μ ν
    obtain ⟨u, hu⟩ := PowerSeries.X_pow_dvd_iff.2 fun l (hl : l < e μ ν) =>
      show PowerSeries.coeff l (pairingMatrix n μ ν) = 0 from
        (coeff_pairing (hσ μ ν) (hσc μ ν) hl.le).trans (if_neg hl.ne)
    refine ⟨u, hu, ?_⟩
    have h := coeff_pairing (hσ μ ν) (hσc μ ν) (le_refl (lowExponent (σ μ ν)))
    rw [if_pos rfl] at h
    have h' : PowerSeries.coeff (e μ ν) (pairingMatrix n μ ν) = 1 := h
    simpa [hu, PowerSeries.coeff_X_pow_mul'] using h'
  choose u hu hu0 using hu
  -- the diagonal is the unique lowest term
  have hdiag : ∀ π : Equiv.Perm ι, π ≠ 1 → ∑ μ, e μ μ < ∑ μ, e (π μ) μ := by
    intro π hπ
    set M := Finset.univ.sup fun μ : ι => μ.1.colLen 0 with hM
    have hle : ∀ μ : ι, μ.1.colLen 0 ≤ M := fun μ =>
      Finset.le_sup (f := fun μ : ι => μ.1.colLen 0) (mem_univ μ)
    have hσM : ∀ μ ν, (σ μ ν).colLen 0 ≤ M := fun μ ν => by
      by_contra h
      have h1 := YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h) : (M, 0) ∈ σ μ ν)
      rw [hσ, JacobiTrudi.rowLen_eq_zero_of_colLen_le _ (hle μ),
        JacobiTrudi.rowLen_eq_zero_of_colLen_le _ (hle ν)] at h1
      omega
    let q : ι → ℤ := fun μ => ∑ i ∈ range M, (4 * i * (μ.1.rowLen i : ℤ) - (μ.1.rowLen i : ℤ) ^ 2)
    let p : ι → ι → ℤ := fun μ ν => ∑ i ∈ range M, (μ.1.rowLen i : ℤ) * ν.1.rowLen i
    have he : ∀ μ ν, 2 * (e μ ν : ℤ) =
        2 * ((n + n).choose 2 : ℕ) + (n + n) + q μ + q ν - 2 * p μ ν := by
      intro μ ν
      have key : ∑ i ∈ range M, (4 * i * ((σ μ ν).rowLen i : ℤ) - ((σ μ ν).rowLen i : ℤ) ^ 2) =
          q μ + q ν - 2 * p μ ν := by
        simp only [hσ, q, p, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Nat.cast_add]
        exact sum_congr rfl fun i _ => by ring
      rw [two_mul_lowExponent _ (hσM μ ν), hσc, μ.2, ν.2, key]
      push_cast
      ring
    have hsq : ∑ μ, p (π μ) (π μ) = ∑ μ, p μ μ := Equiv.sum_comp π fun μ => p μ μ
    have hqq : ∑ μ, q (π μ) = ∑ μ, q μ := Equiv.sum_comp π q
    have hpos : 0 < ∑ μ, (p (π μ) (π μ) + p μ μ - 2 * p (π μ) μ) := by
      have hterm : ∀ μ, p (π μ) (π μ) + p μ μ - 2 * p (π μ) μ =
          ∑ i ∈ range M, ((π μ).1.rowLen i - μ.1.rowLen i : ℤ) ^ 2 := fun μ => by
        simp only [p, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      simp only [hterm]
      obtain ⟨μ, hμ⟩ : ∃ μ, π μ ≠ μ := by
        by_contra hall
        push Not at hall
        exact hπ (Equiv.ext hall)
      refine sum_pos' (fun μ _ => sum_nonneg fun i _ => sq_nonneg _) ⟨μ, mem_univ μ, ?_⟩
      refine sum_pos' (fun i _ => sq_nonneg _) ?_
      by_contra hall
      push Not at hall
      refine hμ (Subtype.ext (TopologicalVertex.rowLen_injOn (n := M) (hle _) (hle _) fun i => ?_))
      have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (le_antisymm (hall i (mem_range.2 i.isLt)) (sq_nonneg _))
      omega
    have h2 : ∀ π' : Equiv.Perm ι, 2 * ((∑ μ, e (π' μ) μ : ℕ) : ℤ) =
        ∑ μ, (2 * ((n + n).choose 2 : ℕ) + (n + n) + q (π' μ) + q μ - 2 * p (π' μ) μ) :=
      fun π' => by
      rw [Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun μ _ => he _ _
    have a := h2 π
    have b := h2 1
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.Perm.one_apply] at a b hpos
    have : ((∑ μ, e μ μ : ℕ) : ℤ) < (∑ μ, e (π μ) μ : ℕ) := by linarith
    exact_mod_cast this
  intro hdet
  have h := congrArg (PowerSeries.coeff (∑ μ, e μ μ)) hdet
  rw [Matrix.det_apply', map_sum, map_zero, Fintype.sum_eq_single 1] at h
  · simp [hu, prod_mul_distrib, prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow_mul'] at h
    have h' := h le_rfl
    rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_prod] at h'
    simp [hu0] at h'
  · intro π hπ
    simp only [hu, prod_mul_distrib, prod_pow_eq_pow_sum,
      ← map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    rw [if_neg (hdiag π hπ).not_ge, mul_zero]

end SkeinStructure.PlaneCurve
