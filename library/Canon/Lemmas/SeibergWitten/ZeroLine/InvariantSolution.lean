/-
Small invariant solutions of quadratic systems of Dirac type on a space of dimension three.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.InvariantCompactness

/-!
# Small invariant solutions of quadratic systems

On a space of dimension three let `D` be a symmetric operator of Dirac type that commutes with an
involution of the fields, and let the function `L⁻¹` be its local scale: an invariant field `V` is
at most `C B L` if `D V` is at most `B L²`. If `F` is at most `δ L²` for a small `δ`, and the linear
term `S` is small compared with `L`, then the quadratic system `D V + F + S V + q (V, V) = 0` has an
invariant solution which is at most `2 C δ L`. So invariant solutions exist near every invariant
field which solves the equations up to an error that is small in units of the local scale.

## Main result

* `SeibergWitten.ZeroLine.IsInvariantSystem.exists_solution`.
-/

open Filter MeasureTheory Module
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.ZeroLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {b : Basis (Fin 3) ℝ E} {σ : Fin 3 → P →L[ℝ] P} {Z : E → P →L[ℝ] P} {R : E →L[ℝ] E}
  {T : P →L[ℝ] P}

section Contraction

variable (h : IsInvariantSystem b σ Z R T) {S : E → P →L[ℝ] P} (hS : ContDiff ℝ ∞ S)
  (hSR : ∀ x p, S (R x) (T p) = T (S x p)) (q : P →L[ℝ] P →L[ℝ] P)
  (hq : ∀ p p', q (T p) (T p') = T (q p p')) {C₀ : ℝ}
  (h₀ : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport V →
    ∫ x, ‖V x‖ ^ 2 ∂μ ≤ C₀ * ∫ x, ‖systemOperator b σ Z V x‖ ^ 2 ∂μ)
  {L : E → ℝ} (hL0 : ∀ x, 0 ≤ L x) {C : ℝ} (hC : 0 ≤ C)
  (h₁ : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport (systemOperator b σ Z V) →
    ∀ B, (∀ x, ‖systemOperator b σ Z V x‖ ≤ B * L x ^ 2) → ∀ x, ‖V x‖ ≤ C * B * L x)
  {F : E → P} (hF : ContDiff ℝ ∞ F) (hFR : ∀ x, F (R x) = T (F x)) {ε δ : ℝ} (hε0 : 0 ≤ ε)
  (hδ0 : 0 ≤ δ) (hSε : ∀ x p, ‖S x p‖ ≤ ε * L x * ‖p‖) (hFδ : ∀ x, ‖F x‖ ≤ δ * L x ^ 2)
  (hδ : 2 * C * (ε + 4 * ‖q‖ * C * δ) ≤ 1)
  {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ1 : ∀ x, |χ x| ≤ 1)
  (hχR : ∀ x, χ (R x) = χ x)

include h hS hSR hq h₀ hL0 hC h₁ hF hFR hε0 hδ0 hSε hFδ hδ hχ hχc hχ1 hχR

/-- **Approximate solutions** of the system that is cut off by `χ`. -/
private theorem exists_approximate (k : ℕ) : ∃ V W : E → P, IsInvariantField μ R T V ∧
    IsInvariantField μ R T W ∧ (∀ x, ‖V x‖ ≤ 2 * C * δ * L x) ∧ (∀ x, ‖W x‖ ≤ 2 * C * δ * L x) ∧
      (∀ x, ‖V x - W x‖ ≤ 2 * C * δ / 2 ^ k * L x) ∧
      ∀ x, systemOperator b σ Z W x = -(χ x • (F x + S x (V x) + q (V x) (V x))) := by
  set s := 2 * C * δ
  have hs : 0 ≤ s := by positivity
  have hsq : 2 * C * (ε + 2 * ‖q‖ * s) ≤ 1 := le_of_eq_of_le (by ring) hδ
  -- one step
  have step (V : E → P) (hV : IsInvariantField μ R T V) (hVs : ∀ x, ‖V x‖ ≤ s * L x) :
      ∃ W : E → P, IsInvariantField μ R T W ∧ (∀ x, ‖W x‖ ≤ s * L x) ∧
        systemOperator b σ Z W = fun x => -(χ x • (F x + S x (V x) + q (V x) (V x))) := by
    have h1 : ContDiff ℝ ∞ fun x => -(χ x • (F x + S x (V x) + q (V x) (V x))) :=
      (hχ.smul ((hF.add (hS.clm_apply hV.contDiff)).add
        ((q.contDiff.comp hV.contDiff).clm_apply hV.contDiff))).neg
    have h2 : HasCompactSupport fun x => -(χ x • (F x + S x (V x) + q (V x) (V x))) :=
      hχc.smul_right.neg
    obtain ⟨W, hW, hWD⟩ := h.exists_eq h₀ ⟨h1, h1.continuous.memLp_of_hasCompactSupport h2,
      fun x => by rw [hχR, hFR, hV.map_turn, hSR, hq, ← map_add, ← map_add, ← map_smul, ← map_neg]⟩
    refine ⟨W, hW, fun x => (h₁ W hW (hWD ▸ h2) (δ + ε * s + ‖q‖ * s ^ 2) (fun x => ?_) x).trans
      (mul_le_mul_of_nonneg_right ?_ (hL0 x)), hWD⟩
    · rw [hWD, norm_neg, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans (norm_add₃_le.trans ?_)
      rw [add_mul, add_mul]
      refine add_le_add (add_le_add (hFδ x) ((hSε x _).trans ?_)) ((q.le_opNorm₂ _ _).trans ?_)
      · rw [sq, mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left (hVs x) (mul_nonneg hε0 (hL0 x))
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg q)
      rw [← mul_pow, sq]
      exact mul_le_mul (hVs x) (hVs x) (norm_nonneg _) (mul_nonneg hs (hL0 x))
    · have h3 : C * δ = s / 2 := by ring
      have h4 : 0 ≤ C * ‖q‖ * s ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right hsq hs]
  induction k with
  | zero =>
    obtain ⟨W, hW, hWs, hWD⟩ := step (fun _ => 0) ⟨contDiff_const, .zero, fun _ => by simp⟩
      fun x => by simpa using mul_nonneg hs (hL0 x)
    exact ⟨fun _ => 0, W, ⟨contDiff_const, .zero, fun _ => by simp⟩, hW,
      fun x => by simpa using mul_nonneg hs (hL0 x), hWs, fun x => by simpa using hWs x,
      fun x => congrFun hWD x⟩
  | succ k ih =>
    obtain ⟨V, W, hV, hW, hVs, hWs, hVW, hWD⟩ := ih
    obtain ⟨W', hW', hWs', hWD'⟩ := step W hW hWs
    refine ⟨W, W', hW, hW', hWs, hWs', fun x => ?_, congrFun hWD'⟩
    have h1 (x : E) : systemOperator b σ Z (fun x => W x - W' x) x =
        χ x • (S x (W x - V x) + q (W x) (W x - V x) + q (W x - V x) (V x)) := by
      rw [systemOperator_sub hW.contDiff hW'.contDiff, hWD, hWD']
      simp only [map_sub, _root_.sub_apply]
      module
    set d := s / 2 ^ k
    have hd0 : 0 ≤ d := by positivity
    refine (h₁ _ (hW.sub hW') ?_ (ε * d + 2 * ‖q‖ * s * d) (fun x => ?_) x).trans
      (mul_le_mul_of_nonneg_right ?_ (hL0 x))
    · rw [funext h1]
      exact hχc.smul_right
    · rw [h1, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans (norm_add₃_le.trans ?_)
      have h2 : ‖W x - V x‖ ≤ d * L x := norm_sub_rev (V x) (W x) ▸ hVW x
      have h3 := (q.le_opNorm₂ (W x) (W x - V x)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (hWs x) (norm_nonneg q)) h2 (norm_nonneg _) (mul_nonneg (norm_nonneg q)
          (mul_nonneg hs (hL0 x))))
      have h4 := (q.le_opNorm₂ (W x - V x) (V x)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        h2 (norm_nonneg q)) (hVs x) (norm_nonneg _) (mul_nonneg (norm_nonneg q)
          (mul_nonneg hd0 (hL0 x))))
      have h5 := (hSε x (W x - V x)).trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hε0 (hL0 x)))
      linarith
    · rw [pow_succ, ← div_div]
      linarith [mul_le_mul_of_nonneg_right hsq hd0]

end Contraction

/-- **Small solutions** of quadratic systems. -/
theorem IsInvariantSystem.exists_solution (h : IsInvariantSystem b σ Z R T) {S : E → P →L[ℝ] P}
    (hS : ContDiff ℝ ∞ S) (hSR : ∀ x p, S (R x) (T p) = T (S x p)) (q : P →L[ℝ] P →L[ℝ] P)
    (hq : ∀ p p', q (T p) (T p') = T (q p p')) {C₀ : ℝ}
    (h₀ : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport V →
      ∫ x, ‖V x‖ ^ 2 ∂μ ≤ C₀ * ∫ x, ‖systemOperator b σ Z V x‖ ^ 2 ∂μ)
    {L : E → ℝ} (hL : Continuous L) (hL0 : ∀ x, 0 ≤ L x) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport (systemOperator b σ Z V) →
      ∀ B, (∀ x, ‖systemOperator b σ Z V x‖ ≤ B * L x ^ 2) → ∀ x, ‖V x‖ ≤ C * B * L x)
    {F : E → P} (hF : ContDiff ℝ ∞ F) (hFR : ∀ x, F (R x) = T (F x)) {ε δ : ℝ} (hε0 : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hSε : ∀ x p, ‖S x p‖ ≤ ε * L x * ‖p‖) (hFδ : ∀ x, ‖F x‖ ≤ δ * L x ^ 2)
    (hδ : 2 * C * (ε + 4 * ‖q‖ * C * δ) ≤ 1) :
    ∃ V : E → P, ContDiff ℝ ∞ V ∧ (∀ x, V (R x) = T (V x)) ∧
      (∀ x, systemOperator b σ Z V x + (F x + S x (V x) + q (V x) (V x)) = 0) ∧
      ∀ x, ‖V x‖ ≤ 2 * C * δ * L x := by
  -- the cut-offs
  set θ : ℕ → ContDiffBump (0 : E) := fun n => ⟨n + 1, n + 2, by positivity, by linarith⟩
  set χ : ℕ → E → ℝ := fun n x => θ n x * θ n (R x)
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) := (θ n).contDiff.mul ((θ n).contDiff.comp R.contDiff)
  have hχ1 (n : ℕ) (x : E) : |χ n x| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (θ n).nonneg (θ n).nonneg)]
    exact mul_le_one₀ (θ n).le_one (θ n).nonneg (θ n).le_one
  choose V W hV hW hVs hWs hVW hWD using fun n : ℕ => exists_approximate h hS hSR q hq h₀ hL0 hC h₁
    hF hFR hε0 hδ0 hSε hFδ hδ (hχ n) (θ n).hasCompactSupport.mul_right (hχ1 n)
      (fun x => by simp only [χ, h.turn_turn, mul_comm]) n
  have hχ' (x : E) : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ ‖R x‖)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
    have h1 : max ‖x‖ ‖R x‖ ≤ n + 1 := hN.trans ((Nat.cast_le.2 hn).trans (lt_add_one _).le)
    have h2 (y : E) (hy : ‖y‖ ≤ n + 1) : θ n y = 1 :=
      (θ n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
    simp only [χ]
    rw [h2 x ((le_max_left _ _).trans h1), h2 _ ((le_max_right _ _).trans h1), one_mul]
  have hVW' (x : E) : Tendsto (fun n => V n x - W n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hVW n x) ?_
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul (2 * C * δ * L x)
    rw [mul_zero] at h1
    exact h1.congr fun n => by rw [inv_pow]; ring
  obtain ⟨φ, U, hφ, hU, hUD, hWU⟩ := h.exists_limit hS q hF (fun n => (hχ n).continuous) hχ1 hχ'
    (fun n => (hV n).contDiff.continuous) (fun n => (hW n).contDiff) (L := fun x => 2 * C * δ * L x)
    (continuous_const.mul hL) hVs hWs hVW' hWD μ
  refine ⟨U, hU, congrFun ((Continuous.ae_eq_iff_eq μ (hU.continuous.comp R.continuous)
    (T.continuous.comp hU.continuous)).1 ?_), hUD, fun x => ?_⟩
  · filter_upwards [hWU, h.measurePreserving.quasiMeasurePreserving.ae hWU] with x h1 h2
    exact tendsto_nhds_unique h2 (((T.continuous.tendsto _).comp h1).congr fun n =>
      ((hW (φ n)).map_turn x).symm)
  · have h1 : Dense {x | ‖U x‖ ≤ 2 * C * δ * L x} := Measure.dense_of_ae (μ := μ)
      (hWU.mono fun x hx => le_of_tendsto hx.norm (.of_forall fun n => hWs (φ n) x))
    have h2 := (isClosed_le hU.continuous.norm (continuous_const.mul hL)).closure_eq.symm.trans
      h1.closure_eq
    exact h2.ge (Set.mem_univ x)

end SeibergWitten.ZeroLine
