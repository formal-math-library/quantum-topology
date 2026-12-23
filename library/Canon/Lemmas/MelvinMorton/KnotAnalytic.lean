/-
The analytic Melvin–Morton–Rozansky limit for a braid word whose closure is a knot.
-/
import Canon.Lemmas.Analysis.UniformTannery
import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.MelvinMorton.Majorant
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The analytic Melvin–Morton–Rozansky limit

The analytic limit of the Verma-type state sum of a braid word, and its form for the coloured
Jones polynomials of a braid word whose closure is a knot: the values at `exp (θ / N)` of the
coloured Jones polynomials converge, uniformly for `θ` in a small disc, to the inverse of the
Alexander polynomial at `exp θ`.

Lemma-level file: no notion of the library is defined here.
-/

section StateSumLimit

/-!
## The limit of the state sum

For a word whose permutation is a single cycle through all positions, the normalised state
sums at `t = exp θ`, `Q = exp (θ / N)` with box size `N - 1` (the values of the coloured Jones
polynomials of the closure at `exp (θ / N)`) converge, uniformly for `θ` in a small disc, to
the inverse of the determinant `det (1 - cutMatrix (exp θ) w o)` times a power of `exp θ` (the
inverse of the Alexander polynomial at `exp θ`).

The proof is dominated convergence for series, uniformly in `θ`: each term is jointly
continuous in `(1 / N, θ)`, hence converges uniformly on a compact disc; the terms are bounded
by the summable majorant of `Canon.Lemmas.MelvinMorton.Majorant`; the limit series is summed
by the analytic form of MacMahon's master theorem.
-/

namespace MelvinMorton

universe u

open Filter Topology

/-! ### Continuity of the amplitudes in the parameters -/

section Continuity

variable {ι : Type u} {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [TopologicalSpace X]

/-- Gaussian binomial coefficients depend continuously on the variable. -/
theorem continuous_gaussBinom {f : X → 𝕜} (hf : Continuous f) (n k : ℕ) :
    Continuous fun x => gaussBinom (f x) n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp only [gaussBinom] <;> exact continuous_const
  | succ n ih =>
    cases k with
    | zero =>
      simp only [gaussBinom]
      exact continuous_const
    | succ k =>
      simp only [gaussBinom]
      exact (ih k).add ((hf.pow _).mul (ih (k + 1)))

/-- The weight of a crossing depends continuously on the two units `t` and `Q`. -/
theorem Crossing.continuous_weight {t q : X → 𝕜ˣ} (ht : Continuous fun x => ((t x : 𝕜ˣ) : 𝕜))
    (hq : Continuous fun x => ((q x : 𝕜ˣ) : 𝕜)) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    Continuous fun x => c.weight (t x) (q x) s n := by
  have ht' : Continuous fun x => (((t x)⁻¹ : 𝕜ˣ) : 𝕜) := by
    simp only [Units.val_inv_eq_inv_val]
    exact ht.inv₀ fun x => (t x).ne_zero
  have hq' : Continuous fun x => (((q x)⁻¹ : 𝕜ˣ) : 𝕜) := by
    simp only [Units.val_inv_eq_inv_val]
    exact hq.inv₀ fun x => (q x).ne_zero
  unfold Crossing.weight
  split_ifs
  · exact (((ht.pow _).mul (hq'.pow _)).mul (continuous_gaussBinom hq _ _)).mul
      (continuous_finsetProd _ fun a _ => continuous_const.sub (ht.mul (hq'.pow _)))
  · exact (((ht'.pow _).mul (hq.pow _)).mul (continuous_gaussBinom hq _ _)).mul
      (continuous_finsetProd _ fun a _ => continuous_const.sub (ht'.mul (hq.pow _)))

/-- The amplitudes of a word depend continuously on the two units `t` and `Q`. -/
theorem continuous_amp [DecidableEq ι] [Fintype ι] {t q : X → 𝕜ˣ}
    (ht : Continuous fun x => ((t x : 𝕜ˣ) : 𝕜)) (hq : Continuous fun x => ((q x : 𝕜ˣ) : 𝕜))
    (w : List (Crossing ι)) (s s' : ι → ℕ) :
    Continuous fun x => amp (t x) (q x) w s s' := by
  induction w generalizing s with
  | nil =>
    simp only [amp_nil]
    exact continuous_const
  | cons c w ih =>
    simp only [amp_cons]
    exact continuous_finsetSum _ fun n _ => (Crossing.continuous_weight ht hq c s n).mul (ih _)

end Continuity

/-! ### The exponential as a unit -/

/-- The unit `exp z` of the field of complex numbers. -/
noncomputable def expU (z : ℂ) : ℂˣ := Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

/-- The value of the unit `expU z`. -/
theorem val_expU (z : ℂ) : ((expU z : ℂˣ) : ℂ) = Complex.exp z := rfl

/-- `expU 0 = 1`. -/
theorem expU_zero : expU 0 = 1 := Units.ext Complex.exp_zero

/-- The `N`-th power of `exp (θ / N)` is `exp θ`. -/
theorem expU_mul_inv_natCast_pow (θ : ℂ) {N : ℕ} (hN : N ≠ 0) :
    expU (θ * (N : ℂ)⁻¹) ^ N = expU θ := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, val_expU, val_expU, ← Complex.exp_nat_mul]
  congr 1
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

/-- The value of an integer power of a quotient of two exponential units. -/
theorem val_expU_mul_inv_zpow (a b : ℂ) (k : ℤ) :
    (((expU a * (expU b)⁻¹) ^ k : ℂˣ) : ℂ) = Complex.exp (k * (a - b)) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val, val_expU, val_expU,
    ← Complex.exp_neg, ← Complex.exp_add, ← sub_eq_add_neg, Complex.exp_int_mul]

/-- For `j ≤ N` the number `j * (θ / N)` has norm at most `‖θ‖`. -/
theorem norm_natCast_mul_mul_inv_le (θ : ℂ) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    ‖(j : ℂ) * (θ * (N : ℂ)⁻¹)‖ ≤ ‖θ‖ := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (j : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN']
    exact_mod_cast hj
  calc (j : ℝ) * (‖θ‖ * (N : ℝ)⁻¹) = ‖θ‖ * ((j : ℝ) * (N : ℝ)⁻¹) := by ring
    _ ≤ ‖θ‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖θ‖ := mul_one _

/-- If `‖u‖ ≤ ε` then `‖exp u‖ ≤ exp ε`. -/
theorem norm_exp_le_of_norm_le {u : ℂ} {ε : ℝ} (hu : ‖u‖ ≤ ε) :
    ‖Complex.exp u‖ ≤ Real.exp ε :=
  (Complex.norm_exp_le_exp_norm u).trans (Real.exp_le_exp.mpr hu)

/-- If `‖u‖ ≤ ε ≤ 1` then `‖1 - exp u‖ ≤ 2 * ε`. -/
theorem norm_one_sub_exp_le {u : ℂ} {ε : ℝ} (hu : ‖u‖ ≤ ε) (hε : ε ≤ 1) :
    ‖1 - Complex.exp u‖ ≤ 2 * ε := by
  rw [norm_sub_rev]
  exact (Complex.norm_exp_sub_one_le (hu.trans hε)).trans (by linarith)

/-- The bounds on `Q = exp (θ / N)` that make the majorant of the state sum apply, for
`‖θ‖ ≤ ε ≤ 1`. -/
theorem expU_bounds {θ : ℂ} {ε : ℝ} (hθ : ‖θ‖ ≤ ε) (hε : ε ≤ 1) {N : ℕ} (hN : 0 < N) :
    (∀ j ≤ N, ‖((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ)‖ ^ j ≤ Real.exp ε) ∧
    (∀ j ≤ N, ‖((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ)⁻¹‖ ^ j ≤ Real.exp ε) ∧
    (∀ j ≤ N, ‖1 - ((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ) ^ N *
      (((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ)⁻¹) ^ j‖ ≤ 2 * ε) ∧
    (∀ j ≤ N, ‖1 - (((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ) ^ N)⁻¹ *
      ((expU (θ * (N : ℂ)⁻¹) : ℂˣ) : ℂ) ^ j‖ ≤ 2 * ε) := by
  set z : ℂ := θ * (N : ℂ)⁻¹ with hz
  have hjz : ∀ j ≤ N, ‖(j : ℂ) * z‖ ≤ ε := fun j hj =>
    (norm_natCast_mul_mul_inv_le θ hN hj).trans hθ
  have hsub : ∀ j ≤ N, (N : ℂ) * z + (j : ℂ) * (-z) = ((N - j : ℕ) : ℂ) * z := by
    intro j hj
    rw [Nat.cast_sub hj]
    ring
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [val_expU, ← norm_pow, ← Complex.exp_nat_mul]
    exact norm_exp_le_of_norm_le (hjz j hj)
  · rw [val_expU, ← Complex.exp_neg, ← norm_pow, ← Complex.exp_nat_mul]
    refine norm_exp_le_of_norm_le ?_
    rw [mul_neg, norm_neg]
    exact hjz j hj
  · rw [val_expU, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, hsub j hj]
    exact norm_one_sub_exp_le (hjz _ (Nat.sub_le _ _)) hε
  · rw [val_expU, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      ← Complex.exp_add]
    have h2 : -((N : ℂ) * z) + (j : ℂ) * z = -(((N - j : ℕ) : ℂ) * z) := by
      rw [Nat.cast_sub hj]
      ring
    rw [h2]
    refine norm_one_sub_exp_le ?_ hε
    rw [norm_neg]
    exact hjz _ (Nat.sub_le _ _)

/-- A function that is jointly continuous in a complex parameter `x` and a point `a` of a
compact set converges uniformly on this set, along `x = 1 / N`, to its value at `x = 0`. -/
theorem tendstoUniformlyOn_comp_inv_natCast {α β : Type*} [UniformSpace α] [UniformSpace β]
    {f : ℂ × α → β} (hf : Continuous f) {K : Set α} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (N : ℕ) (a : α) => f ((N : ℂ)⁻¹, a)) (fun a => f (0, a)) atTop K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (Function.uncurry fun (x : ℂ) (a : K) => f (x, (a : α))) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have h := Continuous.tendstoUniformly (fun (x : ℂ) (a : K) => f (x, (a : α))) hcont 0
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact fun u hu => (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).eventually (h u hu)

/-! ### The limit of the state sum -/

section Limit

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- The term of the labelling `s` in the normalised state sum of the word `w` at `t = exp θ`,
`Q = exp (θ * x)`, where `k` is the exponent of the normalising factor `(Q / t) ^ k`. -/
noncomputable def stateTerm (k : ℤ) (w : List (Crossing ι)) (s : ι → ℕ) (x θ : ℂ) : ℂ :=
  (((expU (θ * x) * (expU θ)⁻¹) ^ k : ℂˣ) : ℂ) *
    (((expU (θ * x) : ℂˣ) : ℂ) ^ (∑ i, s i) * amp (expU θ) (expU (θ * x)) w s s)

/-- The normalised partial state sum at `t = exp θ`, `Q = exp (θ * x)` is the sum of the terms
of the labellings of the box. -/
theorem normalisedStateSum_eq_sum_stateTerm (w : List (Crossing ι)) (o : ι) (M : ℕ) (θ x : ℂ) :
    normalisedStateSum (expU θ) (expU (θ * x)) w o M =
      ∑ s ∈ box o M, stateTerm (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) w s x θ := by
  rw [normalisedStateSum, stateSum, Finset.mul_sum]
  rfl

/-- At `x = 0`, that is `Q = 1`, the term of a labelling is the normalising factor times the
diagonal amplitude at `Q = 1`. -/
theorem stateTerm_zero (k : ℤ) (w : List (Crossing ι)) (s : ι → ℕ) (θ : ℂ) :
    stateTerm k w s 0 θ = ((expU θ ^ (-k) : ℂˣ) : ℂ) * amp (expU θ) 1 w s s := by
  unfold stateTerm
  rw [mul_zero, expU_zero, one_mul, Units.val_one, one_pow, one_mul, inv_zpow']

/-- The term of a labelling is continuous in `(x, θ)`. -/
theorem continuous_stateTerm (k : ℤ) (w : List (Crossing ι)) (s : ι → ℕ) :
    Continuous fun p : ℂ × ℂ => stateTerm k w s p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℂ => ((expU p.2 : ℂˣ) : ℂ) :=
    Complex.continuous_exp.comp continuous_snd
  have h2 : Continuous fun p : ℂ × ℂ => ((expU (p.2 * p.1) : ℂˣ) : ℂ) :=
    Complex.continuous_exp.comp (continuous_snd.mul continuous_fst)
  unfold stateTerm
  simp only [val_expU_mul_inv_zpow]
  refine Continuous.mul (Complex.continuous_exp.comp (by fun_prop)) ((h2.pow _).mul ?_)
  exact continuous_amp (t := fun p : ℂ × ℂ => expU p.2) (q := fun p : ℂ × ℂ => expU (p.2 * p.1))
    h1 h2 w s s

/-- On a compact set of values of `θ` the term of a labelling at `x = 1 / N` converges
uniformly to its value at `x = 0`. -/
theorem tendstoUniformlyOn_stateTerm (k : ℤ) (w : List (Crossing ι)) (s : ι → ℕ) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun (N : ℕ) (θ : ℂ) => stateTerm k w s (N : ℂ)⁻¹ θ)
      (fun θ => stateTerm k w s 0 θ) atTop K :=
  tendstoUniformlyOn_comp_inv_natCast (continuous_stateTerm k w s) hK

/-- The bound for the term of a labelling of the box at `x = 1 / N`, for `‖θ‖ ≤ ε ≤ 1`: a
constant times the diagonal coefficient of the cut matrix
`cutLinMatrix (2 * ε) ((exp ε) ^ 2) w o`. -/
theorem norm_stateTerm_le (k : ℤ) (w : List (Crossing ι)) (o : ι) {ε : ℝ} (hε1 : ε ≤ 1) {θ : ℂ}
    (hθ : ‖θ‖ ≤ ε) {N : ℕ} (hN : 1 ≤ N) (s : ι → ℕ) (hs : s ∈ box o (N - 1)) :
    ‖stateTerm k w s (N : ℂ)⁻¹ θ‖ ≤ Real.exp (|(k : ℝ)| * ε) *
      (Real.exp ε ^ Fintype.card ι *
        Matrix.symCoeff (cutLinMatrix (2 * ε) (Real.exp ε ^ 2) w o) (expo s)) := by
  obtain ⟨hQ, hQ', hα, hα'⟩ := expU_bounds hθ hε1 (N := N) (by omega)
  have hε0 : 0 ≤ ε := (norm_nonneg θ).trans hθ
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  rw [box, Finset.mem_filter, Fintype.mem_piFinset] at hs
  have hsN : ∀ x, s x < N := fun x => by
    have := Finset.mem_range.mp (hs.1 x)
    omega
  have hQN := expU_mul_inv_natCast_pow θ (N := N) (by omega)
  unfold stateTerm
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_nonneg _)
  · rw [val_expU_mul_inv_zpow]
    refine norm_exp_le_of_norm_le ?_
    rw [norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : θ * (N : ℂ)⁻¹ - θ = -(((N - 1 : ℕ) : ℂ) * (θ * (N : ℂ)⁻¹)) := by
      rw [Nat.cast_sub hN]
      field_simp
      ring
    rw [h1, norm_neg]
    exact (norm_natCast_mul_mul_inv_le θ (by omega) (Nat.sub_le _ _)).trans hθ
  · have h := norm_pow_mul_amp_le (expU (θ * (N : ℂ)⁻¹)) N (Real.exp ε) (2 * ε) hA hQ hQ' hα hα'
      w o s hsN hs.2
    rw [hQN] at h
    exact h

/-- **The analytic limit of the state sum.** For a word whose permutation is a single cycle
through all positions there is `ε > 0` such that, on the disc `‖θ‖ < ε`, the determinant
`det (1 - cutMatrix (exp θ) w o)` does not vanish and the normalised state sums at
`t = exp θ`, `Q = exp (θ / N)` with box size `N - 1` converge uniformly, as `N → ∞`, to the
normalising factor `(exp θ) ^ (-k)` times the inverse of this determinant. -/
theorem exists_tendstoUniformlyOn_normalisedStateSum (w : List (Crossing ι))
    (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) (o : ι) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ θ : ℂ, ‖θ‖ < ε → Matrix.det (1 - cutMatrix (expU θ) w o) ≠ 0) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (θ : ℂ) => normalisedStateSum (expU θ) (expU (θ / N)) w o (N - 1))
        (fun θ => ((expU θ ^ (-(((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2)) : ℂˣ) : ℂ) *
          (Matrix.det (1 - cutMatrix (expU θ) w o))⁻¹)
        atTop (Metric.ball 0 ε) := by
  obtain ⟨ε, hε0, hε1, v, hv, hcontr⟩ := exists_cutLinMatrix_contraction w hw o
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2 := ⟨_, rfl⟩
  rw [← hk]
  have hA0 : 0 ≤ Real.exp ε := (Real.exp_pos ε).le
  have hPle : ∀ a : ι →₀ ℕ, Matrix.symCoeff (cutLinMatrix (2 * ε) (Real.exp ε ^ 2) w o) a
      ≤ (3 / 4 : ℝ) ^ Finsupp.degree a :=
    Matrix.symCoeff_le_pow _ (cutLinMatrix_nonneg (by positivity) (by positivity) w o) v hv
      (3 / 4) hcontr
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.exp (|(k : ℝ)| * ε) * Real.exp ε ^ Fintype.card ι :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have hKc : IsCompact (Metric.closedBall (0 : ℂ) ε) := isCompact_closedBall 0 ε
  -- the terms, their limits and the bound
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ → (ι → ℕ) → ℂ, ∀ N θ s, F N θ s =
      if s ∈ box o (N - 1) then stateTerm k w s (N : ℂ)⁻¹ θ else 0 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℂ → (ι → ℕ) → ℂ, ∀ θ s, g θ s =
      ((expU θ ^ (-k) : ℂˣ) : ℂ) * Matrix.symCoeff (cutMatrix (expU θ) w o) (expo s) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨bound, hbound⟩ : ∃ bound : (ι → ℕ) → ℝ, ∀ s, bound s =
      C * (3 / 4 : ℝ) ^ Finsupp.degree (expo s) := ⟨_, fun _ => rfl⟩
  have h_sum : Summable bound := by
    have h := (Finsupp.summable_pow_degree (n := ι) (r := 3 / 4) (by norm_num)
      (by norm_num)).mul_left C
    have h' := (Finsupp.equivFunOnFinite.symm.summable_iff).mpr h
    exact h'.congr fun s => (hbound s).symm
  -- the state sum is the sum of the terms
  have h_eq : ∀ (N : ℕ) (θ : ℂ),
      normalisedStateSum (expU θ) (expU (θ / N)) w o (N - 1) = ∑' s, F N θ s := by
    intro N θ
    rw [div_eq_mul_inv, normalisedStateSum_eq_sum_stateTerm, ← hk,
      tsum_eq_sum (s := box o (N - 1)) (fun s hs => by rw [hF, if_neg hs])]
    exact Finset.sum_congr rfl fun s hs => by rw [hF, if_pos hs]
  -- the bound
  have h_bound : ∀ᶠ N in atTop, ∀ θ ∈ Metric.closedBall (0 : ℂ) ε, ∀ s, ‖F N θ s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop 1] with N hN θ hθ s
    have hθ' : ‖θ‖ ≤ ε := mem_closedBall_zero_iff.mp hθ
    rw [hF, hbound]
    split_ifs with hs
    · refine (norm_stateTerm_le k w o hε1 hθ' hN s hs).trans ?_
      rw [← mul_assoc, ← hC]
      exact mul_le_mul_of_nonneg_left (hPle (expo s)) hC0
    · rw [norm_zero]
      exact mul_nonneg hC0 (by positivity)
  -- the termwise limits
  have h_lim : ∀ s, TendstoUniformlyOn (fun N θ => F N θ s) (fun θ => g θ s) atTop
      (Metric.closedBall (0 : ℂ) ε) := by
    intro s
    by_cases hso : s o = 0
    · refine ((tendstoUniformlyOn_stateTerm k w s hKc).congr ?_).congr_right ?_
      · filter_upwards [eventually_ge_atTop (Finsupp.degree (expo s) + 1)] with N hN θ _
        have hs : s ∈ box o (N - 1) := by
          rw [box, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => Finset.mem_range.mpr ?_, hso⟩
          have h1 : (expo s) i ≤ Finsupp.degree (expo s) := Finsupp.le_degree i (expo s)
          have h2 : (expo s) i = s i := rfl
          omega
        change stateTerm k w s (N : ℂ)⁻¹ θ = F N θ s
        rw [hF, if_pos hs]
      · intro θ _
        change stateTerm k w s 0 θ = g θ s
        rw [hg, stateTerm_zero, symCoeff_cutMatrix, if_pos hso]
    · have hF0 : ∀ (N : ℕ) (θ : ℂ), F N θ s = 0 := by
        intro N θ
        rw [hF, if_neg]
        intro hs
        exact hso (Finset.mem_filter.mp hs).2
      have hg0 : ∀ θ : ℂ, g θ s = 0 := by
        intro θ
        rw [hg, symCoeff_cutMatrix, if_neg hso, mul_zero]
      simp only [hF0, hg0]
      exact fun u hu => Eventually.of_forall fun N θ _ => refl_mem_uniformity hu
  have h_tan := tendstoUniformlyOn_tsum_of_dominated h_sum h_bound h_lim
  -- the limit series
  have hg_bound : ∀ θ ∈ Metric.closedBall (0 : ℂ) ε, ∀ s, ‖g θ s‖ ≤ bound s := fun θ hθ s =>
    le_of_tendsto (tendsto_norm.comp ((h_lim s).tendsto_at hθ))
      (h_bound.mono fun N hN => hN θ hθ s)
  have hB : ∀ θ ∈ Metric.closedBall (0 : ℂ) ε,
      Summable fun a : ι →₀ ℕ => ‖Matrix.symCoeff (cutMatrix (expU θ) w o) a‖ := by
    intro θ hθ
    rw [← Finsupp.equivFunOnFinite.symm.summable_iff]
    refine Summable.of_nonneg_of_le (fun s => norm_nonneg _) (fun s => ?_)
      (h_sum.mul_left ‖((expU θ ^ k : ℂˣ) : ℂ)‖)
    have h1 : Matrix.symCoeff (cutMatrix (expU θ) w o) (expo s)
        = ((expU θ ^ k : ℂˣ) : ℂ) * g θ s := by
      rw [hg, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul]
    change ‖Matrix.symCoeff (cutMatrix (expU θ) w o) (expo s)‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_left (hg_bound θ hθ s) (norm_nonneg _)
  have h_sumg : Set.EqOn (fun θ => ∑' s, g θ s)
      (fun θ => ((expU θ ^ (-k) : ℂˣ) : ℂ) * (Matrix.det (1 - cutMatrix (expU θ) w o))⁻¹)
      (Metric.closedBall (0 : ℂ) ε) := by
    intro θ hθ
    change ∑' s, g θ s = _
    simp only [hg]
    rw [tsum_mul_left, ← Matrix.tsum_symCoeff_eq_inv_det _ (hB θ hθ)]
    congr 1
    exact Finsupp.equivFunOnFinite.symm.tsum_eq
      (fun a => Matrix.symCoeff (cutMatrix (expU θ) w o) a)
  have hball : Metric.ball (0 : ℂ) ε ⊆ Metric.closedBall (0 : ℂ) ε :=
    Metric.ball_subset_closedBall
  refine ⟨ε, hε0, fun θ hθ => Matrix.det_one_sub_ne_zero_of_summable _
    (hB θ (hball (mem_ball_zero_iff.mpr hθ))), ?_⟩
  exact ((h_tan.congr_right h_sumg).mono hball).congr
    (Eventually.of_forall fun N θ _ => (h_eq N θ).symm)

end Limit

end MelvinMorton

end StateSumLimit

section KnotLimit

/-!
## The limit for a braid word whose closure is a knot

The limit of the state sum is joined with the state-sum form of the coloured Jones polynomial
(`Canon.Lemmas.ColoredJones.Closure`) and of the Alexander polynomial
(`Canon.Lemmas.Burau.StateSum`).
-/

open scoped Manifold

namespace MelvinMorton

/-- The value at `T = u` sends the unit `Q = T⁴` to `u ^ 4`. -/
theorem map_eval₂_Q {R : Type*} [CommRing R] (u : Rˣ) :
    Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom R) u : LaurentPolynomial ℤ →+* R) :
      LaurentPolynomial ℤ →* R) (ColoredJones.v ^ 2) = u ^ 4 := by
  apply Units.ext
  change LaurentPolynomial.eval₂ (Int.castRingHom R) u
    ((ColoredJones.v ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = _
  rw [ColoredJones.val_Q, LaurentPolynomial.eval₂_T]
  rfl

/-- The fourth power of `exp (θ / (4 * N))` is `exp (θ / N)`. -/
theorem mk0_exp_pow_four (θ : ℂ) (N : ℕ) :
    (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N)))) ^ 4 =
      expU (θ / N) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, val_expU, ← Complex.exp_nat_mul]
  congr 1
  by_cases hN : (N : ℂ) = 0
  · simp [hN]
  · field_simp
    ring

/-- The value at `q = exp (θ / N)`, that is `T = exp (θ / (4 * N))`, of the coloured Jones
polynomial of a braid word whose closure is a knot is the normalised state sum of the
reversed word at `t = exp θ`, `Q = exp (θ / N)`. -/
theorem eval₂_normalized_of_isClosure (N : ℕ) (hN : 1 ≤ N) {m : ℕ}
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (hm : 0 < m) (θ : ℂ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
        (ColoredJones.normalized N m w) =
      normalisedStateSum (expU θ) (expU (θ / N)) (w.reverse.map ColoredJones.toCrossing)
        (⟨0, hm⟩ : Fin m) (N - 1) := by
  obtain ⟨_, -, hJ⟩ := ColoredJones.normalized_eq_of_isClosure N hN w K h
  have hQN : expU (θ / N) ^ N = expU θ := by
    rw [div_eq_mul_inv]
    exact expU_mul_inv_natCast_pow θ (by omega)
  rw [hJ]
  change (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N)))) :
      LaurentPolynomial ℤ →+* ℂ) _ = _
  rw [map_normalisedStateSum, map_pow, map_eval₂_Q, mk0_exp_pow_four, hQN]

/-- The value at `t = exp θ` of the Alexander polynomial of the braid of a word: a power of
`exp θ` times the determinant of the classical limit of the state sum of the reversed word. -/
theorem eval₂_alexander_eq_det {m : ℕ} (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) (θ : ℂ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
        (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) =
      ((expU θ ^ (((Fintype.card (Fin m) : ℤ) - 1 -
          exponentSum (w.reverse.map ColoredJones.toCrossing)) / 2) : ℂˣ) : ℂ) *
        (1 - cutMatrix (expU θ) (w.reverse.map ColoredJones.toCrossing)
          (⟨0, hm⟩ : Fin m)).det := by
  rw [ColoredJones.exponentSum_map_toCrossing, ColoredJones.wordExponent_reverse,
    Fintype.card_fin, Burau.det_one_sub_cutMatrix, ← Burau.toAdd_exponentSum_mk_eq_wordExponent,
    ← Nat.cast_pred hm]
  exact Burau.eval₂_alexander (Int.castRingHom ℂ) (expU θ) _

/-- **The analytic Melvin–Morton–Rozansky limit for a braid word whose closure is a knot.**
There is `ε > 0` such that for `‖θ‖ < ε` the value at `t = exp θ` of the Alexander polynomial
of the braid does not vanish and the values at `q = exp (θ / N)` of the coloured Jones
polynomials `J_N` of the word tend to its inverse as `N → ∞`, uniformly on the disc
`‖θ‖ < ε`. -/
theorem exists_tendstoUniformlyOn_normalized_of_isClosure {m : ℕ}
    (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ θ : ℂ, ‖θ‖ < ε →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ≠ 0) ∧
      (∀ θ : ℂ, ‖θ‖ < ε →
        Filter.Tendsto
          (fun N : ℕ =>
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
              (ColoredJones.normalized N m w))
          Filter.atTop
          (nhds
            (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
              (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (θ : ℂ) =>
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
            (ColoredJones.normalized N m w))
        (fun θ : ℂ =>
          (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
            (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)
        Filter.atTop (Metric.ball 0 ε) := by
  obtain ⟨hm, hcyc, -⟩ := ColoredJones.normalized_eq_of_isClosure 1 le_rfl w K h
  obtain ⟨ε, hε, hdet, hlim⟩ := exists_tendstoUniformlyOn_normalisedStateSum
    (w.reverse.map ColoredJones.toCrossing) hcyc (⟨0, hm⟩ : Fin m)
  have hunif : TendstoUniformlyOn
      (fun (N : ℕ) (θ : ℂ) =>
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (θ / (4 * N))) (Complex.exp_ne_zero (θ / (4 * N))))
          (ColoredJones.normalized N m w))
      (fun θ : ℂ =>
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp θ) (Complex.exp_ne_zero θ))
          (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))))⁻¹)
      Filter.atTop (Metric.ball 0 ε) := by
    refine (hlim.congr ?_).congr_right ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN θ _
      exact (eval₂_normalized_of_isClosure N hN w K h hm θ).symm
    · intro θ _
      beta_reduce
      rw [eval₂_alexander_eq_det hm w θ, mul_inv, zpow_neg, Units.val_inv_eq_inv_val]
  refine ⟨ε, hε, fun θ hθ => ?_, fun θ hθ => ?_, hunif⟩
  · rw [eval₂_alexander_eq_det hm w θ]
    exact mul_ne_zero (Units.ne_zero _) (hdet θ hθ)
  · exact hunif.tendsto_at (mem_ball_zero_iff.mpr hθ)

end MelvinMorton

end KnotLimit
