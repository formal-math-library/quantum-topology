/-
The limits of the connections and spinors of an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetLimit
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeForm

/-!
# The limits of the solutions in a tube

At an end with many sheets, the solutions of the curvature equation converge to the vortex with all
its zeros on the core.  In a linear tube the one-form and the spinor of such a solution converge
exponentially to those of this vortex.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_isEndVortex_tube`.
-/

open Complex Polynomial SeibergWitten.PlaneVortex SeibergWitten.VortexSurface Set
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ} {m : ℕ}

/-- A polynomial with small zeros is near to the power with the same degree. -/
theorem norm_prod_sub_pow_le {r : Fin m → ℂ} {w : ℂ} {δ M : ℝ} (hM : 1 ≤ M)
    (hr : ∀ i, ‖r i‖ ≤ δ) (hw : ‖w‖ + δ ≤ M) : ‖∏ i, (w - r i) - w ^ m‖ ≤ m * δ * M ^ m := by
  have key (s : Finset (Fin m)) : ‖∏ i ∈ s, (w - r i) - w ^ s.card‖ ≤ s.card * δ * M ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hδ : 0 ≤ δ := (norm_nonneg _).trans (hr i)
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have h1 : (w - r i) * ∏ j ∈ s, (w - r j) - w ^ (s.card + 1) =
          (w - r i) * (∏ j ∈ s, (w - r j) - w ^ s.card) - r i * w ^ s.card := by ring
      have h2 : ‖w - r i‖ ≤ M := (norm_sub_le _ _).trans (by linarith [hr i])
      have h3 : ‖w‖ ^ s.card ≤ M ^ s.card := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      have h4 : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM (Nat.le_succ _)
      rw [h1]
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul h2 ih (norm_nonneg _) (by linarith))) ((norm_mul_le _ _).trans
          (mul_le_mul (hr i) ((norm_pow w _).trans_le (h3.trans h4)) (norm_nonneg _) hδ))).trans ?_)
      push_cast
      exact le_of_eq (by ring)
  simpa using key Finset.univ

/-- The potential of a power is bounded from above. -/
private theorem exists_exp_potential_le (hκ : 0 < κ) (m : ℕ) :
    ∃ K : ℝ, ∀ w, Real.exp (potential κ (X ^ m) w) ≤ K := by
  obtain ⟨h1, h2⟩ := potential_spec hκ (monic_X_pow m)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun w => Real.exp (potential κ (X ^ m) w)) h1.continuous.rexp.continuousOn
  refine ⟨max K 1, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact ((le_abs_self _).trans (hK w (mem_closedBall_zero_iff.2 hw))).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h3 := h2.norm_le_one w
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, eval_pow, eval_X,
      norm_pow] at h3
    exact (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (not_le.1 hw).le)).trans h3

/-- The spinor of a section depends additively on the section. -/
private theorem orbitSpinor_sub (z z' : ℂ) :
    orbitSpinor z - orbitSpinor z' = orbitSpinor (z - z') := by
  have h (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
      (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [h]
  ring

/-- Sections of bounded norm are near to each other if their factors are. -/
private theorem norm_mul_exp_sub_le {z z' : ℂ} {x y y' ε K : ℝ} (h : ‖z‖ * Real.exp y' ≤ 1)
    (hx : |x - y'| ≤ ε) (h' : ‖z'‖ * Real.exp y ≤ 1) (hK : Real.exp y ≤ K) :
    ‖z * Real.exp x - z' * Real.exp y‖ ≤
      Real.exp 1 * K * ‖z - z'‖ + (3 + Real.exp ε) * |x - y| := by
  have h0 (t : ℝ) : ‖(Real.exp t : ℂ)‖ = Real.exp t := by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 : 0 ≤ Real.exp 1 * K * ‖z - z'‖ := mul_nonneg
    (mul_nonneg (Real.exp_pos 1).le ((Real.exp_pos y).le.trans hK)) (norm_nonneg _)
  by_cases hxy : |x - y| ≤ 1
  · have h1 : z * Real.exp x - z' * Real.exp y =
        (z - z') * Real.exp x + z' * Real.exp y * ((Real.exp (x - y) - 1 : ℝ) : ℂ) := by
      have h2 : (Real.exp x : ℂ) = Real.exp y * Real.exp (x - y) := by
        rw [← ofReal_mul, ← Real.exp_add, add_sub_cancel]
      rw [ofReal_sub, ofReal_one]
      linear_combination z' * h2
    have h2 : Real.exp x ≤ Real.exp 1 * K := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hK (Real.exp_pos 1).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [le_of_abs_le hxy])
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, h0, h0, norm_real, Real.norm_eq_abs]
    have h4 := Real.abs_exp_sub_one_le hxy
    have h5 := mul_le_mul h' h4 (abs_nonneg _) zero_le_one
    have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (z - z'))
    have h7 := mul_nonneg (Real.exp_pos ε).le (abs_nonneg (x - y))
    linarith [abs_nonneg (x - y)]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, h0, h0]
    have h1 : ‖z‖ * Real.exp x ≤ Real.exp ε := by
      have h2 : Real.exp x ≤ Real.exp ε * Real.exp y' := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [le_of_abs_le hx])
      have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg z)
      have h5 := mul_le_mul_of_nonneg_left h (Real.exp_pos ε).le
      linarith
    have h2 := mul_le_mul_of_nonneg_left (not_le.1 hxy).le (Real.exp_pos ε).le
    linarith

/-- **Solutions in a tube and their limits**: exponential decay of the difference of the fields. -/
theorem IsSheets.exists_isEndVortex_tube {τ φ S ε : ℝ} (hκ : 0 < κ) (hτ : 0 < τ)
    {a : Fin m → ℂ → ℂ} (ha : IsSheets τ φ S a) (hε : 0 < ε) (ν : ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (r : ℝ) : ∃ (S₀ C c : ℝ) (N : ℕ), S ≤ S₀ ∧ 0 < c ∧ ∀ ρ, 1 ≤ ρ → ∃ g : ℂ → ℂ → ℝ,
      IsNearPotential κ ρ τ φ S₀ ε (sheetPolynomial ρ a) g ∧
      IsEndVortex κ ρ S₀ (sheetPolynomial ρ a) g ∧ ∀ (k s : ℝ) (p : ℝ × ℂ), S₀ < ς * s →
        ‖p.2‖ ≤ r →
        ‖tubeForm ν k ρ (fun b => g (ς * b)) s p -
          tubeForm ν k ρ (fun _ => potential κ (X ^ m)) s p‖ ≤
            C * ρ ^ N * Real.exp (-(c * (ς * s))) ∧
        ‖tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
          tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p‖ ≤
            C * ρ ^ N * Real.exp (-(c * (ς * s))) := by
  obtain ⟨μ, K, S₁, hμ, hK, hS₁, haK⟩ := ha.exists_norm_le hτ
  obtain ⟨S₀, C, c, hS₀, hc, h⟩ := (ha.mono (hS₁.trans (le_max_left S₁ 0))).exists_isEndVortex hτ
    hκ hε
  obtain ⟨K', hK'⟩ := exists_exp_potential_le hκ m
  obtain ⟨K₀, hK₀, hrK⟩ : ∃ K₀, 1 ≤ K₀ ∧ |r| + K + 1 ≤ K₀ :=
    ⟨_, by linarith [abs_nonneg r], le_rfl⟩
  have hmin : min c μ ≤ c ∧ min c μ ≤ μ := ⟨min_le_left _ _, min_le_right _ _⟩
  refine ⟨S₀, 4 * |C| + √(2 * κ) * (Real.exp 1 * K' * (m * K * K₀ ^ m) + (3 + Real.exp ε) * |C|),
    min c μ, m + 3, hS₁.trans ((le_max_left _ _).trans hS₀), lt_min hc hμ, fun ρ hρ => ?_⟩
  obtain ⟨g, hg, hge, hlim⟩ := h ρ hρ
  refine ⟨g, ⟨hg.contDiffOn, hg.apply_add, hg.norm_le⟩, hge, fun k s p hs hp => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hs0 : 0 ≤ ς * s := ((le_max_right _ _).trans hS₀).trans hs.le
  set b : ℂ := ς * ⟨s, p.1⟩
  set w := (flatPoint ν ρ s p).2
  have hb : b.re = ς * s := by simp [b]
  obtain ⟨h1, h2⟩ := hlim b w (hb.symm ▸ hs)
  rw [hb] at h1 h2
  set E := Real.exp (-(min c μ * (ς * s)))
  have hE {t : ℝ} (ht : min c μ ≤ t) : Real.exp (-(t * (ς * s))) ≤ E :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ht hs0))
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (lt_min hc hμ).le hs0))
  have hpow {n : ℕ} (hn : n ≤ m + 3) : ρ ^ n ≤ ρ ^ (m + 3) := pow_le_pow_right₀ hρ hn
  have hK'0 : 0 ≤ K' := (Real.exp_pos _).le.trans (hK' 0)
  constructor
  · let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ (ς : ℂ) ∘L .fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)
    have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun q => by
      rw [one_mul]
      refine max_le ?_ (norm_snd_le q)
      have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
      exact (norm_mul _ _).trans_le (by rw [norm_real, Real.norm_eq_abs, hς1, one_mul]
                                        exact norm_fst_le q)
    have hd : DifferentiableAt ℝ (fun q : ℂ × ℂ => g q.1 q.2) (L (flatPoint ν ρ s p)) :=
      (hg.contDiffOn.contDiffAt ((isOpen_lt continuous_const
        (continuous_re.comp continuous_fst)).mem_nhds
          (show S₀ < b.re from hs.trans_eq hb.symm))).differentiableAt (by simp)
    have hd' (q : ℂ × ℂ) : DifferentiableAt ℝ (fun q : ℂ × ℂ => potential κ (X ^ m) q.2) q :=
      ((potential_spec hκ (monic_X_pow m)).1.differentiable (by simp) q.2).comp q
        differentiableAt_snd
    refine (norm_tubeForm_sub_le hρ (hd.comp _ L.differentiableAt) (hd' _)).trans ?_
    have h3 : ‖fderiv ℝ (fun c : ℂ × ℂ => g (ς * c.1) c.2 - potential κ (X ^ m) c.2)
        (flatPoint ν ρ s p)‖ ≤ |C| * ρ ^ 2 * E := by
      have h4 := (hd.fun_sub (hd' _)).hasFDerivAt.comp (flatPoint ν ρ s p) L.hasFDerivAt
      refine (congrArg norm h4.fderiv).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (h2.trans ?_)))
      gcongr
      exacts [le_abs_self C, hE hmin.1]
    have h4 := mul_le_mul_of_nonneg_left (hpow (by omega : 3 ≤ m + 3))
      (by positivity : 0 ≤ 4 * |C| * E)
    have h5 : 0 ≤ √(2 * κ) * (Real.exp 1 * K' * (m * K * K₀ ^ m) + (3 + Real.exp ε) * |C|) *
      ρ ^ (m + 3) * E := by positivity
    calc _ ≤ 4 * ρ * (|C| * ρ ^ 2 * E) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * |C| * E * ρ ^ 3 := by ring
      _ ≤ _ := by linarith
  · have hP : (sheetPolynomial ρ a b).eval w = ∏ i, (w - ρ * a i b) := by
      simp [sheetPolynomial, eval_prod]
    have hw : ‖w‖ ≤ ρ * |r| := by
      have h3 : ‖w‖ = ρ * ‖p.2‖ := by
        simp only [w, flatPoint, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
        rw [← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
      rw [h3]
      exact mul_le_mul_of_nonneg_left (hp.trans (le_abs_self r)) hρ0.le
    have haE (i : Fin m) : ‖ρ * a i b‖ ≤ ρ * (K * E) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      refine mul_le_mul_of_nonneg_left ((haK i b ?_).trans (mul_le_mul_of_nonneg_left
        (hb.symm ▸ hE hmin.2) hK)) hρ0.le
      rw [hb]
      exact ((le_max_left _ _).trans hS₀).trans_lt hs
    have h3 : ‖(sheetPolynomial ρ a b).eval w - w ^ m‖ ≤ m * (ρ * (K * E)) * (ρ * K₀) ^ m := by
      rw [hP]
      refine norm_prod_sub_pow_le (one_le_mul_of_one_le_of_one_le hρ hK₀) haE ?_
      have h4 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hK hE1) hρ0.le
      have h5 := mul_le_mul_of_nonneg_left hrK hρ0.le
      linarith
    have h4 (P : ℂ[X]) (hP : P.Monic) :
        ‖P.eval w‖ * Real.exp (potential κ P w) ≤ 1 := by
      have h5 := (potential_spec hκ hP).2.norm_le_one w
      rwa [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h5
    have h5 : |g b w - potential κ (sheetPolynomial ρ a b) w| ≤ ε := by
      have h6 := hg.norm_le 0 b w zero_le_two (hs.trans_eq hb.symm)
      rwa [norm_iteratedFDeriv_zero, mul_div_cancel_left₀ b (ofReal_ne_zero.2 hρ0.ne')] at h6
    have h6 := norm_mul_exp_sub_le (h4 _ (monic_sheetPolynomial ρ a b).1) h5
      (h4 _ (monic_X_pow m)) (hK' w)
    rw [eval_pow, eval_X] at h6
    have h7 : tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p -
        tubeSpinor κ ν k ρ (fun _ => X ^ m) (fun _ => potential κ (X ^ m)) s p =
          (ρ * √(2 * κ)) • orbitSpinor (exp (k * p.1 * I) * ((sheetPolynomial ρ a b).eval w *
            Real.exp (g b w) - w ^ m * Real.exp (potential κ (X ^ m) w))) := by
      rw [mul_sub, ← orbitSpinor_sub, smul_sub, ← eval_X (x := w), ← eval_pow, eval_X]
      rfl
    rw [h7, norm_smul, norm_orbitSpinor, Real.norm_of_nonneg (by positivity : 0 ≤ ρ * √(2 * κ)),
      norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
    have h8 : |g b w - potential κ (X ^ m) w| ≤ |C| * ρ * E := h1.trans (by
      gcongr
      exacts [le_abs_self C, hE hmin.1])
    have h9 := mul_le_mul_of_nonneg_left (hpow (by omega : m + 2 ≤ m + 3))
      (by positivity : 0 ≤ √(2 * κ) * (Real.exp 1 * K' * (m * K * K₀ ^ m)) * E)
    have h10 := mul_le_mul_of_nonneg_left (hpow (by omega : 2 ≤ m + 3))
      (by positivity : 0 ≤ √(2 * κ) * ((3 + Real.exp ε) * |C|) * E)
    have h11 : 0 ≤ 4 * |C| * ρ ^ (m + 3) * E := by positivity
    calc _ ≤ ρ * √(2 * κ) * (Real.exp 1 * K' * (m * (ρ * (K * E)) * (ρ * K₀) ^ m) +
          (3 + Real.exp ε) * (|C| * ρ * E)) := by
          refine mul_le_mul_of_nonneg_left (h6.trans ?_) (by positivity)
          gcongr
      _ = √(2 * κ) * (Real.exp 1 * K' * (m * K * K₀ ^ m)) * E * ρ ^ (m + 2) +
          √(2 * κ) * ((3 + Real.exp ε) * |C|) * E * ρ ^ 2 := by ring
      _ ≤ _ := by linarith

end SeibergWitten.VortexEnd
