/-
The all-order asymptotic expansion of the coloured Jones polynomials of a braid word near `q = 1`.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.Analysis.DominatedTaylor
import Canon.Lemmas.MelvinMorton.ComplexMajorant
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The expansion of the state sum to every order in `1 / N`

For a word whose permutation is a single cycle, the terms of the normalised state sum at
`t = exp θ`, `Q = exp (θ * x)` are entire in `x` and, for small `θ`, bounded on the disc
`‖x‖ * (S + 1) ≤ 1` by `C * (3 / 4) ^ S`, `S` the sum of the labels.  At `x = 1 / N` only the
labellings below `N` occur, which changes no term with `S < N`.  Hence the state sum expands in
powers of `1 / N` to every order, uniformly in `θ`.

## Main results

* `MelvinMorton.exists_asymptoticExpansion_normalisedStateSum`
* `MelvinMorton.exists_asymptoticExpansion_normalized_of_isClosure`
-/

open scoped Manifold
open Filter Topology

namespace MelvinMorton

universe u

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
/-- A polynomial times a geometric sequence in the degree is summable over multi-indices. -/
theorem summable_pow_mul_geometric_sum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (j : ℕ) :
    Summable fun s : ι → ℕ => r ^ (∑ i, s i) * (((∑ i, s i) + 1 : ℕ) : ℝ) ^ j := by
  obtain ⟨r', hrr, hr'1⟩ := exists_between hr1
  have hr' : 0 < r' := hr0.trans hrr
  have hq0 : 0 ≤ r / r' := (div_pos hr0 hr').le
  have hq1 : r / r' < 1 := (div_lt_one hr').mpr hrr
  have hsum := summable_pow_mul_geometric_of_norm_lt_one j
    (show ‖r / r'‖ < 1 by rwa [Real.norm_of_nonneg hq0])
  have hbound : ∀ S : ℕ, ((S + 1 : ℕ) : ℝ) ^ j * (r / r') ^ (S + 1) ≤
      ∑' n : ℕ, (n : ℝ) ^ j * (r / r') ^ n := fun S =>
    hsum.le_tsum (S + 1) fun n _ => by positivity
  have hgeo : Summable fun s : ι → ℕ => r' ^ (∑ i, s i) := by
    have h := (Finsupp.equivFunOnFinite.symm.summable_iff).mpr
      (Finsupp.summable_pow_degree (n := ι) hr'.le hr'1)
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, Finsupp.degree_eq_sum,
      Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    (hgeo.mul_left ((∑' n : ℕ, (n : ℝ) ^ j * (r / r') ^ n) * (r / r')⁻¹))
  set S := ∑ i, s i
  have hq : 0 < r / r' := div_pos hr0 hr'
  calc r ^ S * ((S + 1 : ℕ) : ℝ) ^ j
      = ((S + 1 : ℕ) : ℝ) ^ j * (r / r') ^ (S + 1) * (r / r')⁻¹ * r' ^ S := by
        rw [pow_succ, ← mul_assoc, mul_inv_cancel_right₀ hq.ne', mul_assoc, ← mul_pow,
          div_mul_cancel₀ r hr'.ne', mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound S) (inv_nonneg.mpr hq0)) (by positivity)

/-- **The all-order expansion of the state sum.** For a word whose permutation is a single cycle
through all positions there is `ε > 0` such that for `‖θ‖ < ε` the normalised state sums at
`t = exp θ`, `Q = exp (θ / N)` with box size `N - 1` expand in powers of `1 / N` to every
order, with error constants independent of `θ`. -/
theorem exists_asymptoticExpansion_normalisedStateSum (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ a : ℂ → ℕ → ℂ, ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ θ : ℂ, ‖θ‖ < ε → ∀ N : ℕ, 1 ≤ N →
        ‖normalisedStateSum (expU θ) (expU (θ / N)) w o (N - 1) -
            ∑ k ∈ Finset.range (M + 1), a θ k * ((N : ℂ)⁻¹) ^ k‖ ≤
          C * ((N : ℝ)⁻¹) ^ (M + 1) := by
  obtain ⟨η, hη0, hη1, v, hv, hcontr⟩ := exists_cutLinMatrix_contraction w hw o
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2 := ⟨_, rfl⟩
  have hPle : ∀ s : ι → ℕ, Matrix.symCoeff (cutLinMatrix (2 * η) (Real.exp η ^ 2) w o) (expo s)
      ≤ (3 / 4 : ℝ) ^ (∑ i, s i) := fun s => by
    refine (Matrix.symCoeff_le_pow _ (cutLinMatrix_nonneg (by positivity) (by positivity) w o) v
      hv (3 / 4) hcontr (expo s)).trans_eq ?_
    rw [Finsupp.degree_eq_sum]
    rfl
  set C₀ : ℝ := Real.exp (|(k : ℝ)| * η) * Real.exp η ^ (Fintype.card ι + 1) with hC₀
  have key : ∀ θ : ℂ, ‖θ‖ < η / 2 → ∃ a : ℕ → ℂ, ∀ M N : ℕ, 1 ≤ N →
      ‖normalisedStateSum (expU θ) (expU (θ / N)) w o (N - 1) -
          ∑ k ∈ Finset.range (M + 1), a k * ((N : ℂ)⁻¹) ^ k‖ ≤
        (((M : ℝ) + 2) * 2 ^ (M + 1) * ∑' s : ι → ℕ,
          C₀ * (3 / 4 : ℝ) ^ (∑ i, s i) * (((∑ i, s i) + 1 : ℕ) : ℝ) ^ (M + 1)) *
          ((N : ℝ)⁻¹) ^ (M + 1) := by
    intro θ hθ
    let f : (ι → ℕ) → ℂ → ℂ := fun s x => if s o = 0 then stateTerm k w s x θ else 0
    let F : ℕ → (ι → ℕ) → ℂ := fun N s =>
      if s ∈ box o (N - 1) then stateTerm k w s (N : ℂ)⁻¹ θ else 0
    have hb : ∀ s x, ‖x‖ * (((∑ i, s i) + 1 : ℕ) : ℝ) ≤ 1 →
        ‖f s x‖ ≤ C₀ * (3 / 4 : ℝ) ^ (∑ i, s i) := by
      intro s x hx
      simp only [f]
      split_ifs with hso
      · refine (norm_stateTerm_le_of_mem_disc k w o hθ.le hη1 s hso hx).trans ?_
        rw [hC₀, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hPle s) (by positivity)).trans
          (mul_le_mul_of_nonneg_right
            (le_self_pow₀ (Real.one_le_exp hη0.le) (Nat.succ_ne_zero _)) (by positivity)))
          (Real.exp_nonneg _)
      · rw [norm_zero]
        positivity
    have hF : ∀ N, 1 ≤ N → ∀ s, ‖F N s‖ ≤ C₀ * (3 / 4 : ℝ) ^ (∑ i, s i) := by
      intro N hN s
      simp only [F]
      split_ifs with hs
      · refine (norm_stateTerm_le k w o hη1 (by linarith) hN s hs).trans ?_
        rw [hC₀, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hPle s) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_exp hη0.le) (Nat.le_succ _))
            (by positivity))) (Real.exp_nonneg _)
      · rw [norm_zero]
        positivity
    have hFf : ∀ N, 1 ≤ N → ∀ s : ι → ℕ, (∑ i, s i) + 1 ≤ N → F N s = f s ((N : ℂ)⁻¹) := by
      intro N _ s hs
      have hbox : s ∈ box o (N - 1) ↔ s o = 0 := by
        rw [box, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨And.right, fun h => ⟨fun i => Finset.mem_range.mpr ?_, h⟩⟩
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
        omega
      simp only [F, f]
      by_cases hso : s o = 0
      · rw [if_pos (hbox.mpr hso), if_pos hso]
      · rw [if_neg (mt hbox.mp hso), if_neg hso]
    obtain ⟨a, ha⟩ := exists_asymptoticExpansion_tsum_of_dominated f F
      (fun s => C₀ * (3 / 4 : ℝ) ^ (∑ i, s i)) (fun s => (∑ i, s i) + 1)
      (fun s => le_add_self)
      (fun s => by
        simp only [f]
        split_ifs
        · exact differentiable_stateTerm k w s θ
        · exact differentiable_const _)
      hb hF hFf
      (fun j => ((summable_pow_mul_geometric_sum (by norm_num) (by norm_num) j).mul_left C₀).congr
        fun s => (mul_assoc _ _ _).symm)
    refine ⟨a, fun M N hN => ?_⟩
    have heq : normalisedStateSum (expU θ) (expU (θ / N)) w o (N - 1) = ∑' s, F N s := by
      rw [div_eq_mul_inv, normalisedStateSum_eq_sum_stateTerm, ← hk,
        tsum_eq_sum (s := box o (N - 1)) (fun s hs => if_neg hs)]
      exact Finset.sum_congr rfl fun s hs => (if_pos hs).symm
    rw [heq]
    exact ha M N hN
  choose! a ha using key
  refine ⟨η / 2, by linarith, a, fun M => ⟨_ + 1, add_pos_of_nonneg_of_pos ?_ one_pos,
    fun θ hθ N hN => (ha θ hθ M N hN).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))⟩⟩
  positivity

/-- **The all-order expansion for a braid word whose closure is a knot.** There is `ε > 0` such
that for `‖θ‖ < ε` the values at `q = exp (θ / N)`, `T = exp (θ / (4 * N))`, of the coloured
Jones polynomials `J_N` of the word expand in powers of `1 / N` to every order. -/
theorem exists_asymptoticExpansion_normalized_of_isClosure {m : ℕ}
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ a : ℂ → ℕ → ℂ, ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ θ : ℂ, ‖θ‖ < ε → ∀ N : ℕ, 1 ≤ N →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
              (ColoredJones.normalized N m w) -
            ∑ k ∈ Finset.range (M + 1), a θ k * ((N : ℂ)⁻¹) ^ k‖ ≤
          C * ((N : ℝ)⁻¹) ^ (M + 1) := by
  obtain ⟨hm, hcyc, -⟩ := ColoredJones.normalized_eq_of_isClosure 1 le_rfl w K h
  obtain ⟨ε, hε, a, ha⟩ := exists_asymptoticExpansion_normalisedStateSum
    (w.reverse.map ColoredJones.toCrossing) hcyc (⟨0, hm⟩ : Fin m)
  refine ⟨ε, hε, a, fun M => ?_⟩
  obtain ⟨C, hC, hCb⟩ := ha M
  refine ⟨C, hC, fun θ hθ N hN => ?_⟩
  rw [eval₂_normalized_of_isClosure N hN w K h hm θ]
  exact hCb θ hθ N hN

end MelvinMorton
