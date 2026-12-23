/-
Exponentials of the solutions of systems of Toda type are entire.
-/
import Canon.Lemmas.Links3.Analysis.LinearEquation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Factorisation of systems of Toda type

Let `E` be a strictly upper triangular matrix and let `θ` be a function of `s > 0` with values in
the real diagonal matrices and `[E, V] = 2 θ''`, where `V = exp (-2 θ) Eᴴ exp (2 θ)`.  With the
upper triangular matrix `K = E + 2 θ'` the matrix `G = K - V` has the derivative `[G, K]`.  So
`exp ((s - 1) G(1))` is the product of an upper triangular matrix with the diagonal entries
`exp (2 θ(s) - 2 θ(1))` and a lower unitriangular matrix, and its lower right minors are the
exponentials of sums of the entries of `2 θ`.  Thus these exponentials are restrictions of functions
that are analytic on the whole line.

## Main result

* `KapustinWitten.TodaFactorisation.exists_analytic_exp_sum`: those functions.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

namespace KapustinWitten.TodaFactorisation

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Two solutions of a linear equation on the line that agree at `0` are equal. -/
theorem solution_unique {ω : ℝ → 𝔸} (hω : Continuous ω) {x y : ℝ → 𝔸}
    (hx : ∀ t, HasDerivAt x (ω t * x t) t) (hy : ∀ t, HasDerivAt y (ω t * y t) t)
    (h : x 0 = y 0) (t : ℝ) : x t = y t :=
  Published3.LinearEquation.eqOn (τ := t) (L := fun t => ContinuousLinearMap.mul ℝ 𝔸 (ω t))
    ((ContinuousLinearMap.mul ℝ 𝔸).continuous.comp hω).continuousOn
    (fun s _ => (hx s).hasDerivWithinAt) (fun s _ => (hy s).hasDerivWithinAt) h right_mem_uIcc

/-- A linear equation with coefficients in a subalgebra has a solution there that begins with
`1`. -/
theorem exists_solution_mem [FiniteDimensional ℝ 𝔸] (S : Subalgebra ℝ 𝔸) {ω : ℝ → 𝔸}
    (hω : Continuous ω) (hS : ∀ t, ω t ∈ S) :
    ∃ x : ℝ → 𝔸, x 0 = 1 ∧ (∀ t, HasDerivAt x (ω t * x t) t) ∧ ∀ t, x t ∈ S := by
  have : CompleteSpace S := FiniteDimensional.complete ℝ S
  obtain ⟨x, h0, hx⟩ := LinearEquationLine.exists_solution (𝔸 := S) (ω := fun t => ⟨ω t, hS t⟩)
    (hω.subtype_mk hS)
  refine ⟨fun t => x t, by simp [h0], fun t => ?_, fun t => (x t).2⟩
  exact S.toSubmodule.subtypeL.hasFDerivAt.comp_hasDerivAt t (hx t)

/-- **The factorisation.**  If `G = K + N` has the derivative `ρ [G, K]`, the solutions `c` and `n`
of `c' = -ρ K c` and `n' = ρ N n` that begin with `1` are related by the exponential of `G(0)`. -/
theorem mul_exp_eq [CompleteSpace 𝔸] {ρ σ : ℝ → ℝ} (hρ : Continuous ρ)
    (hσ : ∀ t, HasDerivAt σ (ρ t) t) (hσ0 : σ 0 = 0) {G K N c n : ℝ → 𝔸} (hK : Continuous K)
    (hN : Continuous N) (hGKN : ∀ t, G t = K t + N t)
    (hG : ∀ t, HasDerivAt G (ρ t • (G t * K t - K t * G t)) t)
    (hc : ∀ t, HasDerivAt c (-(ρ t • K t) * c t) t) (hc0 : c 0 = 1)
    (hn : ∀ t, HasDerivAt n (ρ t • N t * n t) t) (hn0 : n 0 = 1) (t : ℝ) :
    c t * NormedSpace.exp (σ t • G 0) = n t := by
  have hω : Continuous fun t => -(ρ t • K t) := (hρ.smul hK).neg
  -- `c` carries `G(0)` to `G`
  have key : ∀ t, c t * G 0 = G t * c t := solution_unique hω
    (fun t => ((hc t).mul_const (G 0)).congr_deriv (mul_assoc _ _ _))
    (fun t => ((hG t).mul (hc t)).congr_deriv (by
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_assoc, smul_sub]
      abel)) (by rw [hc0, one_mul, mul_one])
  have he : ∀ t, HasDerivAt (fun t => NormedSpace.exp (σ t • G 0))
      (ρ t • (G 0 * NormedSpace.exp (σ t • G 0))) t := fun t =>
    (hasDerivAt_exp_smul_const' (G 0) (σ t)).scomp t (hσ t)
  refine solution_unique (ω := fun t => ρ t • N t) (x := fun t => c t * NormedSpace.exp (σ t • G 0))
    (hρ.smul hN) (fun t => ((hc t).mul (he t)).congr_deriv ?_) hn
    (by simp [hc0, hn0, hσ0]) t
  rw [mul_smul_comm, ← mul_assoc (c t), key, show N t = G t - K t by rw [hGKN]; abel]
  simp only [neg_mul, smul_mul_assoc, sub_mul, smul_sub, mul_assoc]
  abel

end Algebra

section Minors

variable {N : ℕ}

/-- The lower right corner of a matrix from the row `r` on, completed by the identity. -/
def corner (r : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  .of fun i j => if r ≤ i ∧ r ≤ j then M i j else (1 : Matrix (Fin N) (Fin N) ℂ) i j

/-- An upper triangular factor on the left goes through the corner. -/
theorem corner_mul {r : ℕ} {M M' : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsUpperTriangular) :
    corner r (M * M') = corner r M * corner r M' := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : r ≤ i
  · by_cases hj : r ≤ j
    · simp only [corner, of_apply, hi, hj, and_self, if_true, true_and, and_true, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : r ≤ k
      · rw [if_pos hk, if_pos hk]
      · have hki : k < i := Fin.lt_def.2 (lt_of_lt_of_le (not_le.1 hk) hi)
        rw [hM hki, zero_mul, if_neg hk, Matrix.one_apply_ne hki.ne', zero_mul]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [corner, hj, Matrix.one_apply, hne]
  · have h : ∀ k, corner r M i k = (1 : Matrix (Fin N) (Fin N) ℂ) i k := fun k => by
      simp [corner, hi]
    simp only [h, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    simp [corner, hi]

/-- The determinant of the corner of a triangular matrix. -/
theorem det_corner {r : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsUpperTriangular ∨ M.IsLowerTriangular) :
    (corner r M).det = ∏ i : Fin N, if r ≤ i then M i i else 1 := by
  have h : (corner r M).det = ∏ i, corner r M i i := by
    rcases hM with hM | hM
    · refine det_of_isUpperTriangular fun i j hij => ?_
      have : i ≠ j := (ne_of_lt hij).symm
      simp [corner, hM hij, Matrix.one_apply_ne this]
    · refine det_of_isLowerTriangular _ fun i j hij => ?_
      have : i ≠ j := fun h => (ne_of_lt hij) (h ▸ rfl)
      simp [corner, hM hij, Matrix.one_apply_ne this]
  rw [h]
  exact Finset.prod_congr rfl fun i _ => by simp [corner]

/-- The derivative of a real diagonal matrix. -/
theorem hasDerivAt_diagonal {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (f' i) s) :
    HasDerivAt (fun s => diagonal fun i => (f s i : ℂ)) (diagonal fun i => (f' i : ℂ)) s :=
  (LinearMap.toContinuousLinearMap (diagonalLinearMap (Fin N) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.2 fun i => (h i).ofReal_comp)

/-- The derivative of an entry. -/
theorem hasDerivAt_entry {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {M' : Matrix (Fin N) (Fin N) ℂ} {s : ℝ}
    (h : HasDerivAt M M' s) (i j : Fin N) : HasDerivAt (fun s => M s i j) (M' i j) s :=
  (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt s h

/-- The matrix `exp (-2 x) Eᴴ exp (2 x)` for a real diagonal matrix `x`. -/
def lowering (E : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun i => (Real.exp (-2 * x i) : ℂ)) * Eᴴ * diagonal fun i => (Real.exp (2 * x i) : ℂ)

/-- Its derivative. -/
theorem hasDerivAt_lowering (E : Matrix (Fin N) (Fin N) ℂ) {x : ℝ → Fin N → ℝ} {x' : Fin N → ℝ}
    {s : ℝ} (h : ∀ i, HasDerivAt (fun s => x s i) (x' i) s) :
    HasDerivAt (fun s => lowering E (x s))
      (lowering E (x s) * diagonal (fun i => ((2 * x' i : ℝ) : ℂ)) -
        diagonal (fun i => ((2 * x' i : ℝ) : ℂ)) * lowering E (x s)) s := by
  have h1 := hasDerivAt_diagonal fun i => ((h i).const_mul (-2)).exp
  have h2 := hasDerivAt_diagonal fun i => ((h i).const_mul 2).exp
  refine ((h1.mul_const Eᴴ).mul h2).congr_deriv ?_
  ext i j
  simp [lowering, Matrix.mul_apply, diagonal_apply]
  ring

/-- **The factorisation of a system of Toda type.**  The lower right minors of `exp ((s - 1) G)` are
the exponentials of sums of the solution. -/
theorem exists_det_corner_exp {E : Matrix (Fin N) (Fin N) ℂ} (hE : ∀ i j, j ≤ i → E i j = 0)
    {θ θ' θ'' : ℝ → Fin N → ℝ} (hθ : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ s i) (θ' s i) s)
    (hθ' : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ' s i) (θ'' s i) s)
    (heq : ∀ s, 0 < s → E * lowering E (θ s) - lowering E (θ s) * E =
      diagonal fun i => ((2 * θ'' s i : ℝ) : ℂ)) :
    ∃ G : Matrix (Fin N) (Fin N) ℂ, ∀ s, 0 < s → ∀ r : ℕ,
      (corner r (NormedSpace.exp ((s - 1) • G))).det =
        ∏ i : Fin N, if r ≤ i then (Real.exp (2 * (θ s i - θ 1 i)) : ℂ) else 1 := by
  set D : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t =>
    diagonal fun i => ((2 * θ' (Real.exp t) i : ℝ) : ℂ) with hD
  set V : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t => lowering E (θ (Real.exp t)) with hV
  have hp : ∀ t : ℝ, 0 < Real.exp t := Real.exp_pos
  have hDd : ∀ t, HasDerivAt D
      (Real.exp t • diagonal fun i => ((2 * θ'' (Real.exp t) i : ℝ) : ℂ)) t := fun t =>
    (hasDerivAt_diagonal fun i => (hθ' _ (hp t) i).const_mul 2).scomp t (Real.hasDerivAt_exp t)
  have hVd : ∀ t, HasDerivAt V (Real.exp t • (V t * D t - D t * V t)) t := fun t =>
    (hasDerivAt_lowering E (hθ _ (hp t))).scomp t (Real.hasDerivAt_exp t)
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun t => (hDd t).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun t => (hVd t).continuousAt
  have hEu : E.IsUpperTriangular := fun i j hij => hE i j (le_of_lt hij)
  have hVl : ∀ t i j, i ≤ j → V t i j = 0 := fun t i j hij => by
    simp [hV, lowering, Matrix.mul_apply, diagonal_apply, hE j i hij]
  have hKu : ∀ t, (E + D t).IsUpperTriangular := fun t => hEu.add (blockTriangular_diagonal _)
  obtain ⟨c, hc0, hc, hcu⟩ := exists_solution_mem
    (blockTriangularSubalgebra ℝ ℂ (id : Fin N → Fin N))
    (ω := fun t => -(Real.exp t • (E + D t))) (Real.continuous_exp.smul (hDc.const_add E)).neg
    fun t => neg_mem (Subalgebra.smul_mem _ (hKu t) _)
  obtain ⟨n, hn0, hn, hnl⟩ := exists_solution_mem
    (blockTriangularSubalgebra ℝ ℂ (OrderDual.toDual : Fin N → (Fin N)ᵒᵈ))
    (ω := fun t => Real.exp t • -V t) (Real.continuous_exp.smul hVc.neg)
    fun t => Subalgebra.smul_mem _ (neg_mem (show (V t).IsLowerTriangular from
      fun i j hij => hVl t i j (le_of_lt hij))) _
  have hfac := mul_exp_eq (ρ := Real.exp) (σ := fun t => Real.exp t - 1)
    (G := fun t => E + D t - V t) (K := fun t => E + D t) (N := fun t => -V t) Real.continuous_exp
    (fun t => (Real.hasDerivAt_exp t).sub_const 1) (by simp) (hDc.const_add E) hVc.neg
    (fun t => sub_eq_add_neg _ _) (fun t => (((hDd t).const_add E).sub (hVd t)).congr_deriv (by
      rw [← heq _ (hp t), ← smul_sub]
      congr 1
      simp only [hV]
      noncomm_ring)) hc hc0 hn hn0
  -- the diagonal entries of the factors
  have hnd : ∀ t i, n t i i = 1 := fun t i => by
    have h : ∀ t, HasDerivAt (fun t => n t i i) 0 t := fun t =>
      (hasDerivAt_entry (hn t) i i).congr_deriv (by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases le_or_gt i k with hk | hk
        · simp [hVl t i k hk]
        · rw [hnl t (show OrderDual.toDual i < OrderDual.toDual k from hk), mul_zero])
    rw [is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0, hn0,
      Matrix.one_apply_eq]
  have hcd : ∀ t i, c t i i * Real.exp (2 * (θ (Real.exp t) i - θ 1 i)) = 1 := fun t i => by
    have h : ∀ t, HasDerivAt (fun t => c t i i *
        (Real.exp (2 * (θ (Real.exp t) i - θ 1 i)) : ℂ)) 0 t := fun t => by
      have h1 := hasDerivAt_entry (hc t) i i
      have h2 : (-(Real.exp t • (E + D t)) * c t) i i =
          -(Real.exp t * (2 * θ' (Real.exp t) i) : ℝ) * c t i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [hE i i le_rfl, hD]
        · intro k _ hk
          rcases lt_or_gt_of_ne hk with hk | hk
          · simp [hE i k hk.le, hD, diagonal_apply_ne _ hk.ne']
          · rw [hcu t hk, mul_zero]
        · simp
      have h3 := ((((hθ _ (hp t) i).scomp t (Real.hasDerivAt_exp t)).sub_const (θ 1 i)).const_mul
        2).exp.ofReal_comp
      refine (h1.mul h3).congr_deriv ?_
      rw [h2]
      simp
      ring
    rw [is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0, hc0]
    simp
  refine ⟨E + D 0 - V 0, fun s hs r => ?_⟩
  have h := congrArg (fun M => (corner r M).det) (hfac (Real.log s))
  rw [corner_mul (hcu _), det_mul, det_corner (.inl (hcu _)), det_corner (.inr (hnl _)),
    Real.exp_log hs] at h
  have h1 : (∏ i : Fin N, if r ≤ i then c (Real.log s) i i else 1) *
      (∏ i : Fin N, if r ≤ i then (Real.exp (2 * (θ s i - θ 1 i)) : ℂ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs
    · simpa only [Real.exp_log hs] using hcd (Real.log s) i
    · exact one_mul 1
  simp only [hnd, ite_self, Finset.prod_const_one] at h
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h.trans h1.symm)

/-- **Sums of the solution are logarithms of entire functions.** -/
theorem exists_analytic_exp_sum {E : Matrix (Fin N) (Fin N) ℂ} (hE : ∀ i j, j ≤ i → E i j = 0)
    {θ θ' θ'' : ℝ → Fin N → ℝ} (hθ : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ s i) (θ' s i) s)
    (hθ' : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ' s i) (θ'' s i) s)
    (heq : ∀ s, 0 < s → E * lowering E (θ s) - lowering E (θ s) * E =
      diagonal fun i => ((2 * θ'' s i : ℝ) : ℂ)) (r : ℕ) :
    ∃ f : ℝ → ℝ, (∀ s, AnalyticAt ℝ f s) ∧
      ∀ s, 0 < s → f s = Real.exp (2 * ∑ i : Fin N, if r ≤ i then θ s i else 0) := by
  obtain ⟨G, hG⟩ := exists_det_corner_exp hE hθ hθ' heq
  refine ⟨fun s => (corner r (NormedSpace.exp ((s - 1) • G))).det.re *
    Real.exp (2 * ∑ i : Fin N, if r ≤ i then θ 1 i else 0), fun s => ?_, fun s hs => ?_⟩
  · have hexp : AnalyticAt ℝ (fun s : ℝ => NormedSpace.exp ((s - 1) • G)) s :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) ((s - 1) • G)).fun_comp (f := fun s : ℝ => (s - 1) • G)
        ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
    have hent : ∀ i j, AnalyticAt ℝ (fun s : ℝ => corner r (NormedSpace.exp ((s - 1) • G)) i j) s :=
      fun i j => by
      by_cases h : r ≤ i ∧ r ≤ j
      · simp only [corner, of_apply, if_pos h]
        exact (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ i j)).analyticAt _
          |>.fun_comp hexp
      · simp only [corner, of_apply, if_neg h]
        exact analyticAt_const
    simp only [det_apply]
    refine ((Complex.reCLM.analyticAt _).fun_comp (Finset.analyticAt_fun_sum _ fun g _ => ?_)).mul
      analyticAt_const
    exact (Finset.analyticAt_fun_prod _ fun i _ => hent _ _).const_smul
  · have h : (∏ i : Fin N, if r ≤ i then (Real.exp (2 * (θ s i - θ 1 i)) : ℂ) else 1) =
        ((Real.exp (∑ i : Fin N, if r ≤ i then 2 * (θ s i - θ 1 i) else 0) : ℝ) : ℂ) := by
      rw [Real.exp_sum, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    dsimp only
    rw [hG s hs r, h, Complex.ofReal_re, ← Real.exp_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

end Minors

end KapustinWitten.TodaFactorisation

end
