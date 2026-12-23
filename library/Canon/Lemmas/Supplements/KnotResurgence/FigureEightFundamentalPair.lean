/-
The fundamental solutions of Garoufalidis, Gu and Mariño for the figure-eight knot.
-/
import Canon.Lemmas.Supplements.KnotResurgence.Factorization
import Canon.Lemmas.Supplements.KnotResurgence.FigureEightStokes
import Canon.Lemmas.KnotResurgence.StateIntegral.Annihilator

/-!
# The fundamental solutions of the figure-eight knot

The q-series `G⁰` and `G¹`, and the same series at the negative parameters, are fundamental
solutions of the pair of linear q-difference equations of the state integral of the figure-eight
knot, which factorises through them.  The entries of its Stokes matrices are rational combinations
of the products of the values of these solutions, and of any others with this property.

## Main results

* `Supplements.FigureEight.isFundamentalPair_descendant`
* `Supplements.FigureEight.exists_stokesMatrices`
* `Supplements.FigureEight.factorizesThrough_smul_iff`
-/

noncomputable section

open Complex Function.Periodic

open scoped Matrix Real

namespace Supplements.FigureEight

open FurtherTheorems.StateIntegral.FigureEight (HasMatrices fundamentalMatrix pair)

open NeumannZagierDatum.FigureEight (hasReducedValue_pair_iff mem_qDifferenceSolutions_iff
  smul_pair)

variable {D : NeumannZagierDatum Bool}

/-- The equation of Garoufalidis, Gu and Mariño. -/
theorem qDifferenceSolutions_eq (hD : HasMatrices D) {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    D.qDifferenceSolutions (pair 1 0) q = solutions q :=
  Submodule.ext fun _ => mem_qDifferenceSolutions_iff hD hq

/-- A sum over the powers of `exp z`, times a fractional power of it. -/
theorem hasSum_mul_exp_iff {c : ℤ → ℂ} {z w : ℂ} (r : ℂ) :
    HasSum (fun k : ℤ => c k * exp (z * (k + r))) w ↔
      HasSum (fun k : ℤ => c k * exp z ^ k) (exp (-(z * r)) * w) := by
  rw [← hasSum_mul_left_iff (exp_ne_zero (-(z * r)))]
  refine iff_of_eq (congrArg (HasSum · _ _) (funext fun k => ?_))
  rw [mul_left_comm, ← exp_int_mul, ← exp_add]
  ring_nf

/-- **The factorisation of the state integral** in terms of its values on a line of parameters. -/
theorem factorizesThrough_iff (hD : HasMatrices D) {r : ℕ} {V V' : Fin r → ℤ → LaurentSeries ℚ} :
    D.FactorizesThrough (pair 1 0) V V' ↔
      ∃ a n n', ∃ x : ℚ, Factorizes V V' a n n' (fun _ => x) fun _ => x := by
  have hq (b : ℂ) : qParam 1 (b ^ 2) = exp (2 * π * I * b ^ 2) ∧
      qParam 1 (-1 / b ^ 2) = exp (-(2 * π * I) / b ^ 2) := by
    simp only [qParam, ofReal_one, div_one, true_and]
    exact congrArg exp (by ring)
  rw [NeumannZagierDatum.factorizesThrough_iff]
  refine exists_congr fun a => exists_congr fun n => exists_congr fun n' =>
    ⟨fun ⟨x, h⟩ => ⟨x / 2, fun b hb hb' k k' => ?_⟩,
      fun ⟨x, h⟩ => ⟨2 * x, fun τ b l m v hb hv => ?_⟩⟩
  · obtain ⟨w, w', h₁, h₂, h₃⟩ := h ⟨b ^ 2, hb'⟩ b k k' (pairValue b k k') (pow_two b).symm (by
      rw [smul_pair, smul_pair]
      exact (hasReducedValue_pair_iff hD hb').2 ⟨hb, rfl⟩)
    refine ⟨fun i => exp (2 * π * I * b ^ 2 * (x / 2 : ℚ)) * w i,
      fun j => exp (-(2 * π * I) / b ^ 2 * -(x / 2 : ℚ)) * w' j, fun i => ?_, fun j => ?_,
      h₃.trans ?_⟩
    · rw [hasSum_mul_exp_iff, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      exact (hq b).1 ▸ h₁ i
    · simp only [sub_eq_add_neg]
      rw [hasSum_mul_exp_iff, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      exact (hq b).2 ▸ h₂ j
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : exp (π * I * x * (b ^ 2 + 1 / b ^ 2)) = exp (2 * π * I * b ^ 2 * (x / 2 : ℚ)) *
          exp (-(2 * π * I) / b ^ 2 * -(x / 2 : ℚ)) := by
        rw [← exp_add]
        push_cast
        ring_nf
      linear_combination a i j * b ^ (n i + n' j) * w i * w' j * e
  · rw [smul_pair, smul_pair] at hv
    have hb' : 0 < (b ^ 2).im := by
      rw [pow_two, hb]
      exact τ.im_pos
    obtain ⟨hb₀, rfl⟩ := (hasReducedValue_pair_iff hD hb').1 hv
    obtain ⟨w, w', h₁, h₂, h₃⟩ := h b hb₀ hb' l m
    simp only [sub_eq_add_neg] at h₂
    have hτ : (τ : ℂ) = b ^ 2 := by rw [pow_two, hb]
    refine ⟨fun i => exp (-(2 * π * I * b ^ 2 * x)) * w i,
      fun j => exp (-(-(2 * π * I) / b ^ 2 * -x)) * w' j, fun i => ?_, fun j => ?_, h₃.trans ?_⟩
    · rw [hτ, (hq b).1]
      exact (hasSum_mul_exp_iff _).1 (h₁ i)
    · rw [hτ, (hq b).2]
      exact (hasSum_mul_exp_iff _).1 (h₂ j)
    · rw [Finset.mul_sum, hτ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : exp (π * I * (2 * x : ℚ) * (b ^ 2 + 1 / b ^ 2)) *
          exp (-(2 * π * I * b ^ 2 * x)) * exp (-(-(2 * π * I) / b ^ 2 * -x)) = 1 := by
        rw [← exp_add, ← exp_add, exp_eq_one_iff]
        exact ⟨0, by push_cast; ring⟩
      linear_combination -(a i j * b ^ (n i + n' j) * w i * w' j) * e

/-- **The series `G⁰` and `G¹`** of Garoufalidis, Gu and Mariño are fundamental solutions for the
figure-eight knot. -/
theorem isFundamentalPair_descendant (hD : HasMatrices D) :
    D.IsFundamentalPair (pair 1 0) descendant fun i k => descendant i (-k) := by
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℚ) ≠ 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [qDifferenceSolutions_eq hD hq]
    exact basis_descendant
  · rw [qDifferenceSolutions_eq hD (inv_ne_zero hq)]
    exact basis_descendant_neg

/-- **The state integral factorises** through these solutions. -/
theorem factorizesThrough_descendant (hD : HasMatrices D) :
    D.FactorizesThrough (pair 1 0) descendant fun i k => descendant i (-k) :=
  (factorizesThrough_iff hD).2 ⟨_, _, _, _, factorizes_descendant⟩

/-- **Two fundamental solutions of the equations of the figure-eight knot** have two members.  If
its state integral factorises through them, the symmetric products of `G⁰` and `G¹` are rational
combinations of the products of their values. -/
theorem mem_products (hD : HasMatrices D) {r : ℕ} {V V' : Fin r → ℤ → LaurentSeries ℚ}
    (h : D.IsFundamentalPair (pair 1 0) V V') (h' : D.FactorizesThrough (pair 1 0) V V') :
    r = 2 ∧ ∀ k l,
      descendant 0 k * descendant 1 l + descendant 1 k * descendant 0 l ∈ products V V' := by
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℚ) ≠ 0 := by simp
  obtain ⟨⟨h₁, h₂⟩, -, h₃⟩ := h
  rw [qDifferenceSolutions_eq hD hq, ← basis_descendant.2] at h₂
  rw [qDifferenceSolutions_eq hD (inv_ne_zero hq), ← basis_descendant_neg.2] at h₃
  obtain rfl : r = 2 := by
    have := finrank_span_eq_card h₁
    rw [h₂, finrank_span_eq_card basis_descendant.1, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  obtain ⟨a, n, n', x, h₄⟩ := (factorizesThrough_iff hD).1 h'
  refine ⟨rfl, h₄.mem_products (fun i j => by simp) (fun i => ?_) fun j => ?_⟩
  · obtain ⟨P, hP⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (h₂.le (Submodule.subset_span (Set.mem_range_self i)))
    refine ⟨P, fun k => ?_⟩
    rw [← hP]
    simp [Fin.sum_univ_two]
  · obtain ⟨P, hP⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (h₃.le (Submodule.subset_span (Set.mem_range_self j)))
    refine ⟨P, fun k => ?_⟩
    rw [← hP]
    simp [Fin.sum_univ_two]

/-- A rational matrix as a matrix of constant series. -/
abbrev constantMatrix (M : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
  M.map fun r => HahnSeries.C (r : ℂ)

/-- **The Stokes matrices of the figure-eight knot**, as Garoufalidis, Gu and Mariño give them, have
rational coefficients, and their entries are rational combinations of the products of the values of
any two fundamental solutions through which the state integral factorises. -/
theorem exists_stokesMatrices (hD : HasMatrices D) :
    ∃ S S' : Matrix (Fin 2) (Fin 2) (LaurentSeries ℚ),
      S.map extend = constantMatrix !![0, 1; 1, 1] * fundamentalMatrix (-1) *
        constantMatrix !![0, 1 / 2; 1 / 2, 0] * (fundamentalMatrix (-1))ᵀ *
          constantMatrix !![0, -1; 1, 2] ∧
      S'.map extend = constantMatrix !![-1, -1; 0, 1] * fundamentalMatrix (-1) *
        constantMatrix !![0, 1 / 2; 1 / 2, 0] * (fundamentalMatrix (-1))ᵀ *
          constantMatrix !![1, 0; -2, 1] ∧
      ∀ {r : ℕ} {V V' : Fin r → ℤ → LaurentSeries ℚ}, D.IsFundamentalPair (pair 1 0) V V' →
        D.FactorizesThrough (pair 1 0) V V' →
          ∀ i j, S i j ∈ products V V' ∧ S' i j ∈ products V V' := by
  obtain ⟨S, hS, h⟩ := exists_stokesMatrix !![0, 1; 1, 1] !![0, -1; 1, 2]
  obtain ⟨S', hS', h'⟩ := exists_stokesMatrix !![-1, -1; 0, 1] !![1, 0; -2, 1]
  exact ⟨S, S', hS, hS', fun hV hV' i j => ⟨h _ (mem_products hD hV hV').2 i j,
    h' _ (mem_products hD hV hV').2 i j⟩⟩

/-- **Multiples of the fundamental solutions** through which the state integral factorises, with the
same second solutions, are constant ones. -/
theorem factorizesThrough_smul_iff (hD : HasMatrices D) {c : Fin 2 → LaurentSeries ℚ} :
    D.FactorizesThrough (pair 1 0) (fun i => c i • descendant i) (fun i k => descendant i (-k)) ↔
      ∀ i, ∃ r : ℚ, r ≠ 0 ∧ c i = HahnSeries.C r := by
  rw [factorizesThrough_iff hD]
  constructor
  · rintro ⟨a, n, n', x, h⟩
    exact h.exists_eq_C fun i j => by simp
  · intro h
    choose r hr hc using h
    obtain rfl : c = fun i => HahnSeries.C (r i) := funext hc
    exact ⟨_, _, _, _, factorizes_descendant.C_smul hr⟩

end Supplements.FigureEight

end
