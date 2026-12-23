import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval

/-!
# Decay of character kernels away from one

Let `χ γ` be functions of polynomial growth in the exponents `γ` such that multiplication by `h`
is a sum of second differences in `γ`. For smooth compactly supported `F` each multiplication by
`h` gains `r⁻²` in `∑ γ, F (γ / r) χ γ`, so this sum decreases faster than every power of `r`
where `h` is bounded below.

## Main definitions

* `Canon.secondDifference`

## Main results

* `Canon.exists_norm_pow_mul_kernel_le`
-/

open scoped ContDiff

namespace Canon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum over the pairs in `P` of `c γ - c (γ - eᵢ) - c (γ + eₖ) + c (γ - eᵢ + eₖ)`. -/
def secondDifference (P : Finset (ι × ι)) (c : (ι → ℤ) → ℂ) : (ι → ℤ) → ℂ := fun γ =>
  ∑ p ∈ P, (c γ - c (γ - Pi.single p.1 1) - c (γ + Pi.single p.2 1) +
    c (γ - Pi.single p.1 1 + Pi.single p.2 1))

/-- A translation difference bounds an iterated derivative by the following one. -/
theorem norm_iteratedFDeriv_translate_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} (hF : ContDiff ℝ ∞ F) {n : ℕ} {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ (n + 1) F x‖ ≤ C) (u x : E) :
    ‖iteratedFDeriv ℝ n (fun y => F (y + u) - F y) x‖ ≤ C * ‖u‖ := by
  have hshift : ContDiff ℝ n fun y => F (y + u) :=
    (hF.of_le (mod_cast le_top)).comp (contDiff_id.add contDiff_const)
  rw [show (fun y => F (y + u) - F y) = (fun y => F (y + u)) - F from rfl,
    iteratedFDeriv_sub hshift (hF.of_le (mod_cast le_top)),
    Pi.sub_apply, iteratedFDeriv_comp_add_right]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n F) :=
    hF.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ) (fun y _ => hd y)
    (fun y _ => norm_fderiv_iteratedFDeriv.trans_le (hC y)) convex_univ (Set.mem_univ x)
    (Set.mem_univ (x + u))
  simpa using this

/-- The second differences of a scaled smooth function are the values of a scaled smooth function
whose derivatives are smaller by the square of the scale. -/
theorem exists_secondDifference_eq (P : Finset (ι × ι)) {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    {n : ℕ} {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ (n + 2) F x‖ ≤ C) (t : ℝ) :
    ∃ G : (ι → ℝ) → ℂ, ContDiff ℝ ∞ G ∧
      (∀ x, ‖iteratedFDeriv ℝ n G x‖ ≤ P.card * (C * t ^ 2)) ∧
      secondDifference P (fun γ => F (t • fun i => (γ i : ℝ))) =
        fun γ => G (t • fun i => (γ i : ℝ)) := by
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  let T : ι → (ι → ℝ) → ℂ := fun i y => F (y + -(t • e i)) - F y
  let G₂ : ι × ι → (ι → ℝ) → ℂ := fun p y => T p.1 (y + t • e p.2) - T p.1 y
  have hT : ∀ i, ContDiff ℝ ∞ (T i) := fun i =>
    (hF.comp (contDiff_id.add contDiff_const)).sub hF
  have hG₂ : ∀ p, ContDiff ℝ ∞ (G₂ p) := fun p =>
    ((hT p.1).comp (contDiff_id.add contDiff_const)).sub (hT p.1)
  refine ⟨fun y => ∑ p ∈ P, G₂ p y, ContDiff.sum fun p _ => hG₂ p, fun x => ?_, ?_⟩
  · rw [iteratedFDeriv_fun_sum_apply fun p _ => ((hG₂ p).of_le (mod_cast le_top)).contDiffAt]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul P _ (C * t ^ 2) fun p _ => ?_).trans
      (by rw [nsmul_eq_mul]))
    refine (norm_iteratedFDeriv_translate_sub_le (hT p.1) (C := C * |t|) (fun y => ?_) _ x).trans
      (le_of_eq ?_)
    · refine (norm_iteratedFDeriv_translate_sub_le hF hC _ y).trans (le_of_eq ?_)
      simp [e, norm_smul, Pi.norm_single]
    · simp [e, norm_smul, Pi.norm_single, mul_assoc, ← sq]
  · funext γ
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : ∀ i : ι, (t • fun j => (((γ - Pi.single i 1 : ι → ℤ) j : ℤ) : ℝ)) =
        (t • fun j => (γ j : ℝ)) + -(t • e i) := fun i => by
      funext j
      by_cases h : j = i <;> simp [e, h, sub_eq_add_neg, mul_add]
    have h2 : ∀ (δ : ι → ℤ) (i : ι), (t • fun j => (((δ + Pi.single i 1 : ι → ℤ) j : ℤ) : ℝ)) =
        (t • fun j => (δ j : ℝ)) + t • e i := fun δ i => by
      funext j
      by_cases h : j = i <;> simp [e, h, mul_add]
    simp only [G₂, T, h2, h1]
    rw [add_right_comm]
    abel

/-- Iterated second differences of a scaled smooth function are bounded by the scale. -/
theorem norm_secondDifference_iterate_le (P : Finset (ι × ι)) :
    ∀ (m : ℕ) {F : (ι → ℝ) → ℂ}, ContDiff ℝ ∞ F → ∀ {C : ℝ},
      (∀ x, ‖iteratedFDeriv ℝ (2 * m) F x‖ ≤ C) → ∀ (t : ℝ) (γ : ι → ℤ),
        ‖(secondDifference P)^[m] (fun γ => F (t • fun i => (γ i : ℝ))) γ‖ ≤
          C * ((P.card : ℝ) * t ^ 2) ^ m := by
  intro m
  induction m with
  | zero => exact fun _ C hC t γ => by simpa using hC (t • fun i => (γ i : ℝ))
  | succ m ih =>
    intro F hF C hC t γ
    obtain ⟨G, hG, hGb, hGe⟩ :=
      exists_secondDifference_eq P hF (n := 2 * m)
      (fun y => (show 2 * (m + 1) = 2 * m + 2 by ring) ▸ hC y) t
    rw [Function.iterate_succ_apply, hGe]
    refine (ih hG hGb t γ).trans (le_of_eq ?_)
    ring

omit [Fintype ι] in
theorem secondDifference_iterate_eq_zero (P : Finset (ι × ι)) {c : (ι → ℤ) → ℂ} {B : ℕ}
    (hc : ∀ γ : ι → ℤ, (∃ i, (B : ℤ) < |γ i|) → c γ = 0) :
    ∀ (m : ℕ) (γ : ι → ℤ), (∃ i, ((B + 2 * m : ℕ) : ℤ) < |γ i|) →
      (secondDifference P)^[m] c γ = 0 := by
  intro m
  induction m with
  | zero => simpa using hc
  | succ m ih =>
    intro γ ⟨i, hi⟩
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun p _ => ?_
    have hz : ∀ δ : ι → ℤ, |δ i - γ i| ≤ 2 → (secondDifference P)^[m] c δ = 0 := fun δ hδ =>
      ih δ ⟨i, by
        have := abs_sub_abs_le_abs_sub (γ i) (δ i)
        rw [abs_sub_comm] at this
        push_cast at hi ⊢
        linarith⟩
    have hs : ∀ j, |(Pi.single j 1 : ι → ℤ) i| ≤ 1 := fun j => by
      by_cases h : i = j <;> simp [h]
    have t1 := abs_le.1 (hs p.1)
    have t2 := abs_le.1 (hs p.2)
    rw [hz γ (by simp), hz _ (abs_le.2 (by simp only [Pi.sub_apply]; omega)),
      hz _ (abs_le.2 (by simp only [Pi.add_apply]; omega)),
      hz _ (abs_le.2 (by simp only [Pi.add_apply, Pi.sub_apply]; omega))]
    simp

variable {X : Type*} {χ : (ι → ℤ) → X → ℂ} {h : X → ℂ} {P : Finset (ι × ι)}

omit [DecidableEq ι] in
theorem summable_of_eq_zero_outside {c : (ι → ℤ) → ℂ} {B : ℕ}
    (hc : ∀ γ : ι → ℤ, (∃ i, (B : ℤ) < |γ i|) → c γ = 0) : (Function.support c).Finite := by
  classical
  refine (Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B).finite_toSet.subset fun γ hγ => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  by_contra hi
  exact hγ (hc γ ⟨i, lt_of_not_ge fun hle => hi (abs_le.1 hle)⟩)

omit [Fintype ι] in
/-- Multiplication by `h` is the second difference on coefficients of finite support. -/
theorem mul_tsum_eq_tsum_secondDifference
    (hstep : ∀ γ x, h x * χ γ x = ∑ p ∈ P, (χ γ x - χ (γ + Pi.single p.1 1) x -
      χ (γ - Pi.single p.2 1) x + χ (γ + Pi.single p.1 1 - Pi.single p.2 1) x))
    {c : (ι → ℤ) → ℂ} (hc : (Function.support c).Finite) (x : X) :
    h x * ∑' γ, c γ * χ γ x = ∑' γ, secondDifference P c γ * χ γ x := by
  have hs : ∀ u : ι → ℤ, Summable fun γ => c (γ + u) * χ γ x := fun u =>
    summable_of_hasFiniteSupport ((hc.preimage (f := fun γ => γ + u)
      (add_left_injective u).injOn).subset fun γ hγ => left_ne_zero_of_mul hγ)
  have hmove : ∀ u : ι → ℤ, ∑' γ, c γ * χ (γ + u) x = ∑' γ, c (γ - u) * χ γ x := fun u => by
    rw [← (Equiv.addRight u).tsum_eq fun γ => c (γ - u) * χ γ x]
    simp
  have hs' : ∀ u : ι → ℤ, Summable fun γ => c γ * χ (γ + u) x := fun u =>
    summable_of_hasFiniteSupport (hc.subset fun γ hγ => left_ne_zero_of_mul hγ)
  have lhs : ∀ γ, h x * (c γ * χ γ x) = ∑ p ∈ P, (c γ * χ (γ + 0) x -
      c γ * χ (γ + Pi.single p.1 1) x - c γ * χ (γ + -Pi.single p.2 1) x +
      c γ * χ (γ + (Pi.single p.1 1 - Pi.single p.2 1)) x) := fun γ => by
    rw [mul_left_comm, hstep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_zero, ← sub_eq_add_neg, ← add_sub_assoc]
    ring
  have rhs : ∀ γ, secondDifference P c γ * χ γ x = ∑ p ∈ P, (c (γ + 0) * χ γ x -
      c (γ + -Pi.single p.1 1) * χ γ x - c (γ + Pi.single p.2 1) * χ γ x +
      c (γ + (-Pi.single p.1 1 + Pi.single p.2 1)) * χ γ x) := fun γ => by
    rw [secondDifference, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_zero, ← sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
    ring
  rw [← tsum_mul_left]
  simp only [lhs, rhs]
  rw [Summable.tsum_finsetSum fun p _ => (((hs' 0).sub (hs' _)).sub (hs' _)).add (hs' _),
    Summable.tsum_finsetSum fun p _ => (((hs 0).sub (hs _)).sub (hs _)).add (hs _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [((hs' 0).sub (hs' _)).sub (hs' _) |>.tsum_add (hs' _),
    (hs' 0).sub (hs' _) |>.tsum_sub (hs' _),
    (hs' 0).tsum_sub (hs' _), ((hs 0).sub (hs _)).sub (hs _) |>.tsum_add (hs _),
    (hs 0).sub (hs _) |>.tsum_sub (hs _), (hs 0).tsum_sub (hs _), hmove, hmove, hmove, hmove]
  simp [sub_eq_add_neg, add_comm]

/-- Each factor `h` gains the square of the scale in the kernel. -/
theorem exists_norm_pow_mul_kernel_le {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) {C₀ : ℝ} {D : ℕ}
    (hχ : ∀ γ x, ‖χ γ x‖ ≤ C₀ * (1 + ‖fun i => (γ i : ℝ)‖) ^ D)
    (hstep : ∀ γ x, h x * χ γ x = ∑ p ∈ P, (χ γ x - χ (γ + Pi.single p.1 1) x -
      χ (γ - Pi.single p.2 1) x + χ (γ + Pi.single p.1 1 - Pi.single p.2 1) x)) (m : ℕ) :
    ∃ C : ℝ, ∀ r : ℕ, 0 < r → ∀ x,
      ‖h x ^ m * ∑' γ : ι → ℤ, F ((r : ℝ)⁻¹ • fun i => (γ i : ℝ)) * χ γ x‖ * (r : ℝ) ^ (2 * m) ≤
        C * (r : ℝ) ^ (Fintype.card ι + D) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ, R ≤ Rn := ⟨_, Nat.le_ceil R⟩
  obtain ⟨M, hM⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) (2 * m)).exists_bound_of_continuous
    (hF.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨(2 * (Rn + 2 * m) + 1 : ℝ) ^ Fintype.card ι * (M * (P.card : ℝ) ^ m) *
    (|C₀| * (Rn + 2 * m + 1) ^ D), fun r hr x => ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set c : (ι → ℤ) → ℂ := fun γ => F ((r : ℝ)⁻¹ • fun i => (γ i : ℝ))
  have hc : ∀ γ : ι → ℤ, (∃ i, ((Rn * r : ℕ) : ℤ) < |γ i|) → c γ = 0 := fun γ ⟨i, hi⟩ =>
    image_eq_zero_of_notMem_tsupport (f := F) fun hmem => by
      have h1 := (norm_le_pi_norm ((r : ℝ)⁻¹ • fun i => (γ i : ℝ)) i).trans
        ((mem_closedBall_zero_iff.1 (hR hmem)).trans hRn)
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs,
        inv_mul_le_iff₀ hr', mul_comm (r : ℝ)] at h1
      have h2 : |(γ i : ℝ)| ≤ ((Rn * r : ℕ) : ℝ) := by exact_mod_cast h1
      exact not_lt.2 (by exact_mod_cast h2) hi
  have hstep' : ∀ k : ℕ, h x ^ k * ∑' γ, c γ * χ γ x =
      ∑' γ, (secondDifference P)^[k] c γ * χ γ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_tsum_eq_tsum_secondDifference hstep
        (summable_of_eq_zero_outside (secondDifference_iterate_eq_zero P hc k)),
        Function.iterate_succ_apply']
  set B : ℕ := Rn * r + 2 * m
  set S : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B
  have hB : (B : ℝ) ≤ (Rn + 2 * m) * r := by
    simp only [B]
    push_cast
    nlinarith
  rw [hstep' m, tsum_eq_sum (s := S) fun γ hγ => ?_]
  · have hterm : ∀ γ ∈ S, ‖(secondDifference P)^[m] c γ * χ γ x‖ ≤
        M * ((P.card : ℝ) * (r : ℝ)⁻¹ ^ 2) ^ m * (|C₀| * ((Rn + 2 * m + 1) * r) ^ D) := by
      intro γ hγ
      rw [norm_mul]
      refine mul_le_mul (norm_secondDifference_iterate_le P m hF hM _ γ) ((hχ γ x).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) ?_ D) (by positivity)
          (abs_nonneg _))) (norm_nonneg _) (by positivity)
      have hn : ‖fun i => (γ i : ℝ)‖ ≤ (B : ℝ) :=
        (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg B)).2 fun i => by
          have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hγ i)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      linarith
    have hcard : (S.card : ℝ) ≤ ((2 * (Rn + 2 * m) + 1) * r) ^ Fintype.card ι := by
      rw [show S.card = (2 * B + 1) ^ Fintype.card ι by
        simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
        congr 1
        omega]
      push_cast
      gcongr
      linarith
    refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul S _ _ hterm).trans_eq (nsmul_eq_mul _ _)))
        (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
      (by positivity)).trans_eq ?_
    have : ((r : ℝ)⁻¹ ^ 2) ^ m * (r : ℝ) ^ (2 * m) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hr'.ne', one_pow]
    rw [mul_pow, mul_pow, mul_pow, pow_add]
    linear_combination ((2 * (Rn + 2 * m) + 1 : ℝ) ^ Fintype.card ι * (r : ℝ) ^ Fintype.card ι *
      (M * (P.card : ℝ) ^ m) * (|C₀| * ((Rn + 2 * m + 1 : ℝ) ^ D * (r : ℝ) ^ D))) * this
  · rw [secondDifference_iterate_eq_zero P hc m γ ?_, zero_mul]
    by_contra hno
    refine hγ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_))
    exact le_of_not_gt fun hlt => hno ⟨i, hlt⟩

end Canon
