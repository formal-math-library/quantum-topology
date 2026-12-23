/-
Solutions of the curvature equation near a multiple core of an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetBound
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetComparison
import Canon.Lemmas.SeibergWitten.VortexEnd.Start

/-!
# Solutions near a multiple core

Several sheets of an end can lie on its core. Near the core, and at a distance from the other
sheets, the solutions of the curvature equation are close to the vortex with its zeros on the core.
The other sheets contribute the logarithm of the norm of a holomorphic factor. Without sheets on the
core this describes the solutions far from all sheets.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_abs_sub_core_le`.
-/

open Complex InnerProductSpace Laplacian Polynomial SeibergWitten.PlaneVortex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The sheets are uniformly continuous at a distance from the boundary. -/
private theorem IsSheets.exists_norm_sub_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) {d ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) :
    ∃ r > 0, ∀ i b c, S + d < b.re → ‖c - b‖ ≤ r → ‖a i c - a i b‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := ha.exists_norm_le_of_le hτ (half_pos hd)
  refine ⟨min (d / 2) (ε / (K + 1)), lt_min (by positivity) (by positivity),
    fun i b c hb hc => ?_⟩
  obtain ⟨hc1, hc2⟩ := le_min_iff.1 hc
  have h1 := (abs_le.1 ((abs_re_le_norm (c - b)).trans hc1)).1
  rw [sub_re] at h1
  refine ((convex_halfSpace_re_ge (S + d / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha.differentiableOn i).differentiableAt ((isOpen_lt continuous_const
      continuous_re).mem_nhds ?_)) (fun x hx => (hK i x hx).2) ?_ ?_).trans ?_
  · have h2 : S + d / 2 ≤ x.re := hx
    show S < x.re
    linarith
  · show S + d / 2 ≤ b.re
    linarith
  · show S + d / 2 ≤ c.re
    linarith
  · calc K * ‖c - b‖ ≤ (K + 1) * (ε / (K + 1)) := by
          gcongr
          linarith
      _ = ε := by field_simp

/-- Logarithms of products over some of the indices. -/
private theorem abs_log_prod_le {J : Finset (Fin m)} {x : Fin m → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hJ : ∀ i ∈ J, x i = y) (hx : ∀ i ∉ J, 1 ≤ x i) :
    |Real.log (∏ i ∈ Jᶜ, x i) - Real.log (∏ i, (1 + x i)) + Real.log (∏ _i : Fin J.card, (1 + y))| ≤
      m := by
  have h1 (i : Fin m) : 0 ≤ x i := by
    by_cases hi : i ∈ J
    · exact (hJ i hi).symm ▸ hy
    · exact zero_le_one.trans (hx i hi)
  have h2 : Real.log (∏ i, (1 + x i)) =
      Real.log (∏ _i : Fin J.card, (1 + y)) + ∑ i ∈ Jᶜ, Real.log (1 + x i) := by
    rw [Real.log_prod fun i _ => by linarith [h1 i], Real.log_prod fun i _ => by linarith,
      ← Finset.sum_add_sum_compl J, Finset.sum_congr rfl fun i hi => by rw [hJ i hi]]
    simp
  have h3 : Real.log (∏ i ∈ Jᶜ, x i) = ∑ i ∈ Jᶜ, Real.log (x i) :=
    Real.log_prod fun i hi => by linarith [hx i (Finset.mem_compl.1 hi)]
  rw [h2, h3, add_comm (Real.log _), ← sub_sub, sub_add_cancel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun i hi => ?_).trans ?_)
  · have h4 := hx i (Finset.mem_compl.1 hi)
    have h5 : Real.log (x i) ≤ Real.log (1 + x i) := Real.log_le_log (by linarith) (by linarith)
    have h6 : Real.log (1 + x i) - Real.log (x i) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self (by linarith)]
      linarith [div_le_one_of_le₀ h4 (by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The product over some of the sheets is holomorphic. -/
theorem IsSheets.contDiffAt_prod (ha : IsSheets τ φ S a) {x : ℂ} (hx : S < x.re) (w : ℂ) (ρ : ℝ)
    (K : Finset (Fin m)) :
    ContDiffAt ℂ 2 (fun p : ℂ × ℂ => ∏ i ∈ K, (p.2 - ρ * a i p.1)) (x, w) := by
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  exact _root_.contDiffAt_prod fun i _ => contDiffAt_snd.sub (contDiffAt_const.mul
    ((((ha.differentiableOn i).contDiffOn hU).contDiffAt (hU.mem_nhds hx)).comp (x, w)
      contDiffAt_fst))

/-- Sheets on the core give a power of the coordinate. -/
theorem eval_sheetPolynomial_eq_mul {x : ℂ} {J : Finset (Fin m)} (hJ : ∀ i ∈ J, a i x = 0) (ρ : ℝ)
    (w : ℂ) :
    (sheetPolynomial ρ a x).eval w = w ^ J.card * ∏ i ∈ Jᶜ, (w - ρ * a i x) := by
  simp only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.prod_mul_prod_compl J, Finset.prod_congr rfl fun i hi => by
    rw [hJ i hi, mul_zero, sub_zero], Finset.prod_const]

/-- The equation for the product of a solution and a holomorphic factor. -/
private theorem exists_core_equation (hκ : 0 < κ) (ha : IsSheets τ φ S a) {J : Finset (Fin m)}
    (hJ : ∀ i ∈ J, ∀ b, S < b.re → a i b = 0) : ∃ M : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), 0 < ρ →
      IsNearPotential κ ρ τ φ S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ x w : ℂ, S < x.re →
      (∀ i ∉ J, 1 ≤ ‖w - ρ * a i x‖) →
        let G (x w : ℂ) : ℝ := g x w + Real.log ‖∏ i ∈ Jᶜ, (w - ρ * a i x)‖
        ContDiffAt ℝ 2 (fun p : ℂ × ℂ => G p.1 p.2) (x, w) ∧
          |G x w - potential κ (X ^ J.card) w| ≤ M ∧
          Δ (fun c => G c w) x + ρ ^ 2 * Δ (G x) w =
            κ * ρ ^ 2 * (‖w ^ J.card * Real.exp (G x w)‖ ^ 2 - 1) := by
  obtain ⟨H, hH⟩ := exists_abs_potential_add_log_le hκ m
  obtain ⟨H', hH'⟩ := exists_abs_potential_add_log_le hκ J.card
  refine ⟨1 + H + H' + m, fun ρ g hρ hg hgv x w hx hw => ?_⟩
  intro G
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have h1 : ∏ i ∈ Jᶜ, (w - ρ * a i x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
    norm_pos_iff.1 (one_pos.trans_le (hw i (Finset.mem_compl.1 hi)))
  have h2 : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => g p.1 p.2) (x, w) :=
    (contDiffOn_infty.1 hg.contDiffOn 2).contDiffAt ((hU.preimage continuous_fst).mem_nhds hx)
  have h3 : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => Real.log ‖∏ i ∈ Jᶜ, (p.2 - ρ * a i p.1)‖) (x, w) :=
    (((ha.contDiffAt_prod hx w ρ Jᶜ).restrict_scalars ℝ).norm ℝ h1).log (norm_ne_zero_iff.2 h1)
  refine ⟨h2.add h3, ?_, ?_⟩
  · have h4 := hg.norm_le 0 x w zero_le_two hx
    rw [norm_iteratedFDeriv_zero, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ.ne'),
      Real.norm_eq_abs] at h4
    have h5 := hH (fun i => ρ * a i x) w
    have h6 := hH' (fun _ => 0) w
    have h7 := abs_log_prod_le (norm_nonneg w) (x := fun i => ‖w - ρ * a i x‖)
      (fun i hi => by rw [hJ i hi x hx, mul_zero, sub_zero]) hw
    rw [← norm_prod] at h7
    simp only [sub_zero, map_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h6 h7
    rw [sheetPolynomial] at h4
    obtain ⟨h8, h9⟩ := abs_le.1 h4
    obtain ⟨h10, h11⟩ := abs_le.1 h5
    obtain ⟨h12, h13⟩ := abs_le.1 h6
    obtain ⟨h14, h15⟩ := abs_le.1 h7
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [G] <;> linarith
  · have h4 : Δ (fun c => G c w) x = Δ (fun c => g c w) x := by
      refine (ContDiffAt.laplacian_add (h2.comp x (f := fun c => (c, w))
        (contDiffAt_id.prodMk contDiffAt_const)) (h3.comp x (f := fun c => (c, w))
        (contDiffAt_id.prodMk contDiffAt_const))).trans (add_eq_left.2 ?_)
      have h5 : AnalyticAt ℂ (fun c => ∏ i ∈ Jᶜ, (w - ρ * a i c)) x :=
        Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.sub (analyticAt_const.mul
          ((ha.differentiableOn i).analyticAt (hU.mem_nhds hx)))
      exact (h5.harmonicAt_log_norm h1).2.self_of_nhds
    have h5 : Δ (G x) w = Δ (g x) w := by
      refine (ContDiffAt.laplacian_add (h2.comp w (f := fun c => (x, c))
        (contDiffAt_const.prodMk contDiffAt_id)) (h3.comp w (f := fun c => (x, c))
        (contDiffAt_const.prodMk contDiffAt_id))).trans (add_eq_left.2 ?_)
      have h6 : AnalyticAt ℂ (fun c => ∏ i ∈ Jᶜ, (c - ρ * a i x)) w :=
        Finset.analyticAt_fun_prod _ fun i _ => analyticAt_id.sub analyticAt_const
      exact (h6.harmonicAt_log_norm h1).2.self_of_nhds
    have h6 : Real.exp (G x w) = Real.exp (g x w) * ‖∏ i ∈ Jᶜ, (w - ρ * a i x)‖ := by
      rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 h1)]
    rw [h4, h5, hgv x w hx, endSection, eval_sheetPolynomial_eq_mul (fun i hi => hJ i hi x hx), h6]
    simp only [norm_mul, norm_real, norm_norm]
    ring

/-- **Near a multiple core**, with the other sheets at a distance, the solutions are close to the
vortex with its zeros on the core, up to the factor given by the other sheets. -/
theorem IsSheets.exists_abs_sub_core_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) (hκ : 0 < κ)
    {J : Finset (Fin m)} (hJ : ∀ i ∈ J, ∀ b, S < b.re → a i b = 0) {d : ℝ} (hd : 0 < d) :
    ∃ C ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ τ φ S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ b z : ℂ, S + d < b.re →
      (∀ i ∉ J, d ≤ ‖z - a i b‖) →
        |g b (ρ * z) - (potential κ (X ^ J.card) (ρ * z) -
          Real.log ‖∏ i ∈ Jᶜ, (ρ * z - ρ * a i b)‖)| ≤ C / ρ ^ 2 ∧
        ‖fderiv ℝ (fun p : ℂ × ℂ => g p.1 p.2 - (potential κ (X ^ J.card) p.2 -
          Real.log ‖∏ i ∈ Jᶜ, (p.2 - ρ * a i p.1)‖)) (b, ρ * z)‖ ≤ C / ρ ^ 2 := by
  obtain ⟨r, hr, hrd⟩ := ha.exists_norm_sub_le hτ hd (ε := d / 4) (by positivity)
  obtain ⟨r', hr'⟩ : ∃ r', r' = min r (d / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r' := hr' ▸ lt_min hr (by positivity)
  obtain ⟨hr1, hr2⟩ : r' ≤ r ∧ r' ≤ d / 4 := le_min_iff.1 hr'.le
  have h0 : IsSheets 1 0 0 fun _ : Fin J.card => (0 : ℂ → ℂ) := ⟨fun _ => differentiableOn_const 0,
    ⟨1, fun _ _ _ => by simp⟩, fun _ => tendsto_const_nhds, 1, one_pos, fun _ _ _ _ _ => by simp⟩
  obtain ⟨S₀, -, h⟩ := h0.exists_abs_sub_le one_pos hκ
  obtain ⟨M, hM⟩ := exists_core_equation hκ ha hJ
  obtain ⟨c, C, hc, h⟩ := h (max M 0)
  refine ⟨|C| * (6 / (c * r') ^ 3), max 1 (max (2 / r') (4 / d)), le_max_left _ _,
    fun ρ g hρ hg hgv b z hb hz => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ : 1 ≤ ρ ∧ 2 / r' ≤ ρ ∧ 4 / d ≤ ρ := by simpa only [max_le_iff] using hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  -- the base point is moved to the height of the comparison
  set b₁ : ℂ := ((S₀ + r' + 1 : ℝ) : ℂ) with hb₁
  set t := b - b₁ with ht
  let G (x w : ℂ) : ℝ := g x w + Real.log ‖∏ i ∈ Jᶜ, (w - ρ * a i x)‖
  have h1 := h ρ (r' * ρ) 0 ![fun x => G (t + x), fun _ => potential κ (X ^ J.card)] b₁ (ρ * z)
    hρ1 (by
      rw [div_le_iff₀ hr0] at hρ2
      linarith) fun x w hxw => ?_
  · have h2 : ρ ^ 3 * Real.exp (-(c * (r' * ρ))) ≤ 6 / (c * r') ^ 3 := by
      have h3 := Real.pow_div_factorial_le_exp (c * (r' * ρ)) (by positivity) 3
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
      simp [Nat.factorial]
      field_simp
    simp only [zero_add] at h1
    have h3 : t + b₁ = b := sub_add_cancel b b₁
    have h4 : ρ ^ 2 ≤ ρ ^ 3 := pow_le_pow_right₀ hρ1 (by norm_num)
    have h5 : C * ρ * Real.exp (-(c * (r' * ρ))) ≤ |C| * (6 / (c * r') ^ 3) / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C))
      ring
    have h6 : C * Real.exp (-(c * (r' * ρ))) ≤ |C| * (6 / (c * r') ^ 3) / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_right_comm, mul_assoc]
      exact mul_le_mul (le_abs_self C) ((mul_le_mul_of_nonneg_right h4
        (Real.exp_pos _).le).trans h2) (by positivity) (abs_nonneg C)
    obtain ⟨h7, h8, -⟩ := h1
    constructor
    · refine le_trans (le_of_eq (congrArg abs ?_)) (h7.trans h6)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h3, G]
      ring
    · obtain ⟨D, hD⟩ : ∃ D : ℂ × ℂ → ℝ, D = fun p => g p.1 p.2 - (potential κ (X ^ J.card) p.2 -
        Real.log ‖∏ i ∈ Jᶜ, (p.2 - ρ * a i p.1)‖) := ⟨_, rfl⟩
      have h9 : (fun p : ℂ × ℂ =>
          ![fun x => G (t + x), fun _ => potential κ (X ^ J.card)] 0 p.1 p.2 -
            ![fun x => G (t + x), fun _ => potential κ (X ^ J.card)] 1 p.1 p.2) =
              fun p => D ((t, 0) + p) := by
        funext p
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, G, hD, Prod.fst_add, Prod.snd_add,
          zero_add]
        ring
      rw [h9, fderiv_comp_add_left, Prod.mk_add_mk, h3, zero_add] at h8
      exact hD ▸ h8.trans h5
  · have h2 : (ρ * ‖x - b₁‖) ^ 2 + ‖w - ρ * z‖ ^ 2 ≤ (r' * ρ) ^ 2 := by rwa [mul_pow]
    have h3 : ‖x - b₁‖ ≤ r' := le_of_mul_le_mul_left ((((sq_le_sq₀ (by positivity)
      (by positivity)).1 (by linarith [sq_nonneg ‖w - ρ * z‖])).trans_eq (mul_comm r' ρ))) hρ0
    have h4 : ‖w - ρ * z‖ ≤ r' * ρ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      (by linarith [sq_nonneg (ρ * ‖x - b₁‖)])
    have h5 : t + x - b = x - b₁ := by
      rw [ht]
      ring
    have h6 := abs_le.1 ((abs_re_le_norm (x - b₁)).trans h3)
    have h7 : S < (t + x).re := by
      have h8 := h6.1
      rw [← h5, sub_re] at h8
      linarith
    have h8 (i : Fin m) (hi : i ∉ J) : 1 ≤ ‖w - ρ * a i (t + x)‖ := by
      have h9 := hrd i b (t + x) hb (by rw [h5]; exact h3.trans hr1)
      have h10 : ρ * (z - a i b) =
          w - ρ * a i (t + x) - (w - ρ * z) + ρ * (a i (t + x) - a i b) := by ring
      have h11 := (congrArg norm h10).trans_le
        ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le] at h11
      have h12 := mul_le_mul_of_nonneg_left (hz i hi) hρ0.le
      have h13 := mul_le_mul_of_nonneg_left h9 hρ0.le
      have h14 := mul_le_mul_of_nonneg_left hr2 hρ0.le
      rw [div_le_iff₀ hd] at hρ3
      linarith
    obtain ⟨h9, h10, h11⟩ := hM ρ g hρ0 hg hgv (t + x) w h7 h8
    refine ⟨?_, fun j => ?_⟩
    · have h8 := h6.1
      rw [hb₁, sub_re, ofReal_re] at h8
      linarith
    have h12 : sheetPolynomial ρ (fun _ : Fin J.card => (0 : ℂ → ℂ)) x = X ^ J.card := by
      simp [sheetPolynomial]
    rw [endSection, h12, eval_pow, eval_X, mul_zero]
    fin_cases j
    · refine ⟨?_, ?_, ?_⟩
      · exact h9.comp (x, w) (f := fun p : ℂ × ℂ => (t + p.1, p.2))
          ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
      · exact h10.trans (le_max_left _ _)
      · have h13 : Δ (fun c => G (t + c) w) x = Δ (fun c => G c w) (t + x) :=
          LaplacianDecay.laplacian_comp_isometry (.refl ℝ ℂ) (fun c => G c w) t x
        refine (abs_eq_zero.2 (sub_eq_zero.2 ?_)).le
        exact (congrArg (· + _) h13).trans h11
    · obtain ⟨h13, -⟩ := potential_spec hκ (monic_X_pow (R := ℂ) J.card)
      refine ⟨?_, ?_, ?_⟩
      · exact ((contDiff_infty.1 h13 2).comp contDiff_snd).contDiffAt
      · simp
      · refine (abs_eq_zero.2 (sub_eq_zero.2 ?_)).le
        have h14 := laplacian_potential hκ (monic_X_pow (R := ℂ) J.card) w
        rw [eval_pow, eval_X, ← norm_mul_exp_sq] at h14
        show Δ (fun _ : ℂ => potential κ (X ^ J.card) w) x +
          ρ ^ 2 * Δ (potential κ (X ^ J.card)) w =
            κ * ρ ^ 2 * (‖w ^ J.card * Real.exp (potential κ (X ^ J.card) w)‖ ^ 2 - 1)
        rw [h14, laplacian_const, Pi.zero_apply]
        ring

end SeibergWitten.VortexEnd
