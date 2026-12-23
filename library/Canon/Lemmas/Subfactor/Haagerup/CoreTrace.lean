import Canon.Lemmas.Subfactor.Haagerup.Model
import Canon.Lemmas.Cuntz.Cut

/-!
# The trace of the core of the model of the Haagerup subfactor is unique

In a star-algebra with Izumi's data (`Haagerup.IzumiSystem`) the part of degree `0`, the *core*,
is spanned by the elements `v_μ v_ν⋆` with words `μ`, `ν` of equal weight. A functional `ψ` on the
core that is tracial vanishes on these elements for `μ ≠ ν`, and its value on `v_μ v_μ⋆` depends
on the weight `n` of `μ` only; calling it `x n`, the relation `1 = s s⋆ + ∑ g, t g (t g)⋆` gives
`x n = 3 x (n + 1) + x (n + 2)`. The solutions of this recursion are spanned by `d⁻¹ ^ n` and
`(-d) ^ n`, and a solution that is bounded is a multiple of the first. Hence a tracial functional
on the core that is bounded by the two-norm of the weight functional `ω` is a multiple of `ω`:
this is the hypothesis of the factor criterion `TracialData.isFactor_subAlg_of_forall_functional`.

## Main results

* `Haagerup.eq_mul_inv_pow_of_recursion`: bounded solutions of `x n = 3 x (n + 1) + x (n + 2)`.
* `Haagerup.IzumiSystem.eq_mul_ω_of_tracial`: a functional that is tracial on the core and bounded
  there by the two-norm is on it a multiple of the weight functional.
-/

open Cuntz

namespace Haagerup

/-- A bounded complex solution of `x n = 3 x (n + 1) + x (n + 2)` is geometric with ratio `d⁻¹`:
the defect `x (n + 1) - d⁻¹ x n` is multiplied by `-d` at each step, so it vanishes when the
solution is bounded. -/
theorem eq_mul_inv_pow_of_recursion (x : ℕ → ℂ) (hx : ∀ n, x n = 3 * x (n + 1) + x (n + 2))
    {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C) (n : ℕ) : x n = x 0 * ((d : ℂ)⁻¹) ^ n := by
  have hd1 : 1 < d := by linarith [three_lt_d]
  have hdpos : 0 < d := d_pos
  have hdd : (d : ℂ) * ((d : ℂ) - 3) = 1 := by
    have h' : (d : ℂ) ^ 2 = 3 * (d : ℂ) + 1 := by exact_mod_cast d_sq
    linear_combination h'
  have hdinv : (d : ℂ)⁻¹ = (d : ℂ) - 3 := (eq_inv_of_mul_eq_one_right hdd).symm
  have hu : ∀ n, x (n + 1) - (d : ℂ)⁻¹ * x n = (-(d : ℂ)) ^ n * (x 1 - (d : ℂ)⁻¹ * x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := hx k
      have h2 : x (k + 2) - (d : ℂ)⁻¹ * x (k + 1) = -(d : ℂ) * (x (k + 1) - (d : ℂ)⁻¹ * x k) := by
        rw [hdinv]
        linear_combination (-1 : ℂ) * h1 - x k * hdd
      rw [pow_succ, mul_comm ((-(d : ℂ)) ^ k) (-(d : ℂ)), mul_assoc, ← ih]
      exact h2
  have hinv_norm : ‖(d : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
    exact inv_le_one_of_one_le₀ hd1.le
  have hu0 : x 1 - (d : ℂ)⁻¹ * x 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖x 1 - (d : ℂ)⁻¹ * x 0‖ := norm_pos_iff.mpr hne
    have hbound : ∀ n, d ^ n * ‖x 1 - (d : ℂ)⁻¹ * x 0‖ ≤ 2 * C := by
      intro n
      have h3 : ‖(-(d : ℂ)) ^ n * (x 1 - (d : ℂ)⁻¹ * x 0)‖ = d ^ n * ‖x 1 - (d : ℂ)⁻¹ * x 0‖ := by
        rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      rw [← h3, ← hu n]
      calc ‖x (n + 1) - (d : ℂ)⁻¹ * x n‖ ≤ ‖x (n + 1)‖ + ‖(d : ℂ)⁻¹ * x n‖ := norm_sub_le _ _
        _ ≤ C + 1 * C := by
          refine add_le_add (hC _) ?_
          rw [norm_mul]
          exact mul_le_mul hinv_norm (hC n) (norm_nonneg _) zero_le_one
        _ = 2 * C := by ring
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * C / ‖x 1 - (d : ℂ)⁻¹ * x 0‖) hd1
    have := hbound m
    rw [div_lt_iff₀ hpos] at hm
    linarith
  have hstep : ∀ n, x (n + 1) = (d : ℂ)⁻¹ * x n := by
    intro n
    have := hu n
    rw [hu0, mul_zero] at this
    exact sub_eq_zero.mp this
  induction n with
  | zero => simp
  | succ k ih => rw [hstep, ih, pow_succ]; ring

/-- Every letter has positive weight. -/
theorem letterWeight_pos (i : Letter) : 0 < letterWeight i := by
  cases i <;> simp [letterWeight]

section Words

variable {A : Type*} [Ring A] [StarRing A] {v : Letter → A}

/-- Words of the same weight give isometries with orthogonal ranges, or the same isometry. -/
theorem star_wordProd_mul_wordProd_of_weight_eq (hv : IsCuntzFamily v) :
    ∀ μ ν : List Letter, weight letterWeight μ = weight letterWeight ν →
      star (wordProd v ν) * wordProd v μ = if μ = ν then 1 else 0
  | [], [], _ => by simp
  | [], j :: ν, h => by
    rw [weight_nil, weight_cons] at h
    have := letterWeight_pos j
    omega
  | i :: μ, [], h => by
    rw [weight_nil, weight_cons] at h
    have := letterWeight_pos i
    omega
  | i :: μ, j :: ν, h => by
    rw [wordProd_cons, wordProd_cons, star_mul, mul_assoc, ← mul_assoc (star (v j)), hv.star_mul]
    by_cases hij : j = i
    · subst hij
      rw [weight_cons, weight_cons] at h
      rw [if_pos rfl, one_mul, star_wordProd_mul_wordProd_of_weight_eq hv μ ν (by omega)]
      by_cases hμν : μ = ν
      · rw [if_pos hμν, if_pos (by rw [hμν])]
      · rw [if_neg hμν, if_neg (fun hc => hμν (List.cons_injective hc))]
    · rw [if_neg hij, zero_mul, mul_zero, if_neg (fun hc => hij (List.head_eq_of_cons_eq hc).symm)]

end Words

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-- The elements `v_μ v_ν⋆` with words of equal weight lie in the core. -/
theorem wordUnit_mem_gr_zero {μ ν : List Letter}
    (h : weight letterWeight μ = weight letterWeight ν) : wordUnit S.v (μ, ν) ∈ S.gr 0 :=
  wordUnit_mem_graded (by simp [h])

/-- **The trace of the core is unique.** A linear functional `ψ` that is tracial on the part of
degree `0` and bounded there by the two-norm of the weight functional, `|ψ a|² ≤ C ω (a⋆ a)`, is
on it the multiple `ψ 1 • ω` of the weight functional. -/
theorem eq_mul_ω_of_tracial (ψ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a ∈ S.gr 0, ∀ b ∈ S.gr 0, ψ (a * b) = ψ (b * a))
    (hb : ∃ C : ℝ, ∀ a ∈ S.gr 0, ‖ψ a‖ ^ 2 ≤ C * (S.ω (star a * a)).re) :
    ∀ a ∈ S.gr 0, ψ a = ψ 1 * S.ω a := by
  classical
  have hv := S.cuntz
  -- the words `t₀ⁿ`
  let κ : ℕ → List Letter := fun n => List.replicate n (some 0)
  have hκ : ∀ n, weight letterWeight (κ n) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show weight letterWeight (some 0 :: List.replicate k (some 0)) = k + 1
      rw [weight_cons]
      have : weight letterWeight (List.replicate k (some 0)) = k := ih
      rw [this]
      simp [letterWeight, add_comm]
  -- values on the spanning elements
  have hval : ∀ μ ν : List Letter, weight letterWeight μ = weight letterWeight ν →
      ψ (wordUnit S.v (μ, ν)) =
        if μ = ν then ψ (wordUnit S.v (κ (weight letterWeight μ), κ (weight letterWeight μ)))
        else 0 := by
    intro μ ν h
    set k := κ (weight letterWeight μ) with hk
    have hkμ : weight letterWeight μ = weight letterWeight k := (hκ _).symm
    have hkν : weight letterWeight k = weight letterWeight ν := hkμ.symm.trans h
    have e1 : wordUnit S.v (μ, k) * wordUnit S.v (k, ν) = wordUnit S.v (μ, ν) := by
      simp only [wordUnit]
      rw [mul_assoc, ← mul_assoc (star (wordProd S.v k)),
        hv.star_wordProd_mul_wordProd_of_length_eq rfl, if_pos rfl, one_mul]
    have e2 : wordUnit S.v (k, ν) * wordUnit S.v (μ, k) =
        if μ = ν then wordUnit S.v (k, k) else 0 := by
      simp only [wordUnit]
      rw [mul_assoc, ← mul_assoc (star (wordProd S.v ν)),
        star_wordProd_mul_wordProd_of_weight_eq hv μ ν h]
      by_cases hμν : μ = ν
      · rw [if_pos hμν, if_pos hμν, one_mul]
      · rw [if_neg hμν, if_neg hμν, zero_mul, mul_zero]
    have key := htr _ (S.wordUnit_mem_gr_zero hkμ) _ (S.wordUnit_mem_gr_zero hkν)
    rw [e1, e2] at key
    rw [key]
    by_cases hμν : μ = ν
    · rw [if_pos hμν, if_pos hμν]
    · rw [if_neg hμν, if_neg hμν, map_zero]
  -- the sequence of values
  let x : ℕ → ℂ := fun n => ψ (wordUnit S.v (κ n, κ n))
  have hxμ : ∀ μ : List Letter, ψ (wordUnit S.v (μ, μ)) = x (weight letterWeight μ) := by
    intro μ
    rw [hval μ μ rfl, if_pos rfl]
  have hrec : ∀ n, x n = 3 * x (n + 1) + x (n + 2) := by
    intro n
    show ψ (wordUnit S.v (κ n, κ n)) = _
    rw [hv.wordUnit_eq_sum (κ n, κ n), map_sum]
    simp_rw [hxμ, weight_append, hκ]
    rw [Fintype.sum_option]
    have h3 : ∀ g : ZMod 3, weight letterWeight [some g] = 1 := fun g => by
      simp [weight, letterWeight]
    have h2 : weight letterWeight [(none : Letter)] = 2 := by simp [weight, letterWeight]
    simp_rw [h3, h2]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  -- boundedness
  obtain ⟨C, hC⟩ := hb
  have hxb : ∀ n, ‖x n‖ ≤ Real.sqrt |C| := by
    intro n
    have h := hC _ (S.wordUnit_mem_gr_zero (μ := κ n) (ν := κ n) rfl)
    have hproj : star (wordUnit S.v (κ n, κ n)) * wordUnit S.v (κ n, κ n) =
        wordUnit S.v (κ n, κ n) := by
      simp only [wordUnit]
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (wordProd S.v (κ n))),
        hv.star_wordProd_mul_wordProd_of_length_eq rfl, if_pos rfl, one_mul]
    have hω : (S.ω (wordUnit S.v (κ n, κ n))).re = (d⁻¹) ^ n := by
      rw [S.ω_wordUnit, if_pos rfl, hκ]
      have : ((d : ℂ)⁻¹) ^ n = (((d⁻¹) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hle : (d⁻¹) ^ n ≤ 1 := by
      refine pow_le_one₀ (inv_nonneg.mpr d_pos.le) ?_
      exact inv_le_one_of_one_le₀ (by linarith [three_lt_d])
    have hge : 0 ≤ (d⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr d_pos.le) n
    have h' : ‖x n‖ ^ 2 ≤ |C| := by
      have h'' : ‖x n‖ ^ 2 ≤ C * (d⁻¹) ^ n := by
        have := h
        rw [hproj, hω] at this
        exact this
      calc ‖x n‖ ^ 2 ≤ C * (d⁻¹) ^ n := h''
        _ ≤ |C| * (d⁻¹) ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) hge
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg C)
        _ = |C| := mul_one _
    exact Real.le_sqrt_of_sq_le h'
  have hgeo := eq_mul_inv_pow_of_recursion x hrec hxb
  have hx0 : x 0 = ψ 1 := by
    show ψ _ = ψ _
    refine congrArg ψ ?_
    simp [κ, wordUnit]
  -- the span
  intro a ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨μ, ν⟩, hp, rfl⟩ := hz
    have hw : weight letterWeight μ = weight letterWeight ν := by
      have : (weight letterWeight μ : ℤ) - weight letterWeight ν = 0 := hp
      omega
    rw [hval μ ν hw, S.ω_wordUnit]
    by_cases hμν : μ = ν
    · rw [if_pos hμν, if_pos hμν]
      show x (weight letterWeight μ) = _
      rw [hgeo, hx0]
    · rw [if_neg hμν, if_neg hμν, mul_zero]
  | zero => rw [map_zero, map_zero, mul_zero]
  | add y z _ _ ihy ihz => rw [map_add, ihy, ihz, map_add, mul_add]
  | smul c y _ ihy => rw [map_smul, ihy, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

end IzumiSystem

end Haagerup
