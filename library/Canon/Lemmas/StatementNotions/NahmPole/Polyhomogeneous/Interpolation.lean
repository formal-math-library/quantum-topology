/-
Interpolation of conormal bounds.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Conormal
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interpolation of conormal bounds

A conormal function of any order that is `O(y ^ a)` is conormal of every order below `a`: along
the flow of each vector field `∂ₓ` or `y ∂_y` a first derivative is bounded by the function and
its second derivative, and the resulting loss in the exponent tends to zero on iteration.

## Main results

* `KapustinWitten.IsConormal.of_bound`: the improvement of the order.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set Coord} {f : Coord → E}

/-- A first derivative is bounded by the function and the second derivative on an interval. -/
theorem norm_deriv_le_of_second {F F' F'' : ℝ → E} {h A M : ℝ} (hh : 0 < h)
    (hd : ∀ s ∈ Icc 0 h, HasDerivWithinAt F (F' s) (Icc 0 h) s)
    (hd' : ∀ s ∈ Icc 0 h, HasDerivWithinAt F' (F'' s) (Icc 0 h) s)
    (hA : ∀ s ∈ Icc 0 h, ‖F s‖ ≤ A) (hM : ∀ s ∈ Icc 0 h, ‖F'' s‖ ≤ M) :
    ‖F' 0‖ ≤ 2 * A / h + M * h := by
  have h0 : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.2 hh.le
  have h1 : ∀ s ∈ Icc 0 h, ‖F' s - F' 0‖ ≤ M * h := fun s hs => by
    refine ((convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hM h0 hs).trans
      ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hs.2 ((norm_nonneg _).trans (hM 0 h0))
  have h2 := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => F s - s • F' 0)
    (fun s hs => (hd s hs).sub ((hasDerivWithinAt_id s _).smul_const (F' 0)))
    (C := M * h) (fun s hs => by simpa using h1 s hs) h0 (right_mem_Icc.2 hh.le)
  simp only [zero_smul, sub_zero, Real.norm_eq_abs, abs_of_pos hh] at h2
  have h3 : h * ‖F' 0‖ ≤ 2 * A + M * h * h := by
    calc h * ‖F' 0‖ = ‖h • F' 0‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      _ = ‖(F h - F 0) - (F h - h • F' 0 - F 0)‖ := by congr 1; abel
      _ ≤ ‖F h - F 0‖ + ‖F h - h • F' 0 - F 0‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_sub_le (F h) (F 0)
        linarith [hA h (right_mem_Icc.2 hh.le), hA 0 h0]
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith

/-- The flow of one of the vector fields `∂ₓ`, `y ∂_y`. -/
def edgeFlow (μ : Fin 4) (z : Coord) (s : ℝ) : Coord :=
  if μ = 3 then Function.update z 3 (z 3 * Real.exp s) else Function.update z μ (z μ + s)

/-- The derivative along the flow is the conormal derivative. -/
theorem hasDerivAt_comp_edgeFlow (μ : Fin 4) (z : Coord) (s : ℝ)
    (hf : DifferentiableAt ℝ f (edgeFlow μ z s)) :
    HasDerivAt (fun r => f (edgeFlow μ z r)) (conormalDeriv [μ] f (edgeFlow μ z s)) s := by
  by_cases hμ : μ = 3
  · subst hμ
    simp only [edgeFlow, if_true] at hf ⊢
    have hγ := (hasDerivAt_update z 3 (z 3 * Real.exp s)).scomp s
      ((Real.hasDerivAt_exp s).const_mul (z 3))
    simpa [conormalDeriv, Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt s hγ
  · simp only [edgeFlow, if_neg hμ] at hf ⊢
    have hγ := (hasDerivAt_update z μ (z μ + s)).scomp s ((hasDerivAt_id s).const_add (z μ))
    simpa [conormalDeriv, hμ, Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt s hγ

/-- The height along the flow. -/
theorem edgeFlow_height (μ : Fin 4) (z : Coord) (s : ℝ) :
    edgeFlow μ z s 3 = if μ = 3 then z 3 * Real.exp s else z 3 := by
  by_cases hμ : μ = 3
  · simp [edgeFlow, hμ]
  · simp [edgeFlow, hμ, Ne.symm hμ]

/-- **One step of interpolation.** -/
theorem IsConormalUpTo.deriv_of_bound {a c : ℝ} (hca : c ≤ a) (hf0 : IsConormalUpTo 0 a W f)
    (hf2 : IsConormalUpTo 2 c W f) (hW : IsOpen W) (μ : Fin 4) :
    IsConormalUpTo 0 ((a + c) / 2) W (conormalDeriv [μ] f) := by
  refine ⟨fun z hz => contDiffAt_conormalDeriv (hf2.1 z hz) [μ], fun l hl K hK hKW => ?_⟩
  obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨A₀, hA₀⟩ := hf0.2 [] le_rfl _ hK.cthickening hrW
  obtain ⟨M₀, hM₀⟩ := hf2.2 ([] ++ [μ] ++ [μ]) le_rfl _ hK.cthickening hrW
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
  set B₁ := max B 1
  have hB₁ : 0 < B₁ := lt_max_of_lt_right one_pos
  set h₀ := min 1 (r / (3 * B₁))
  have hh₀ : 0 < h₀ := lt_min one_pos (by positivity)
  set κ := h₀ / B₁ ^ ((a - c) / 2)
  have hκ : 0 < κ := by positivity
  refine ⟨2 * (max A₀ 0 * Real.exp |a|) / κ + max M₀ 0 * Real.exp |c| * κ, fun z hz => ?_⟩
  have hy : 0 < z 3 := hz.2
  have hyB : z 3 ≤ B₁ := ((le_abs_self _).trans (hB z hz.1)).trans (le_max_left _ _)
  set h := κ * z 3 ^ ((a - c) / 2)
  have hh : 0 < h := by positivity
  have hle : h ≤ h₀ := by
    simp only [h, κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hyB (by linarith)) hh₀.le
  have hh1 : h ≤ 1 := hle.trans (min_le_left _ _)
  have hmem : ∀ s ∈ Icc 0 h, edgeFlow μ z s ∈ Metric.cthickening r K ∩ upperPart := by
    intro s hs
    have hy' : 0 < edgeFlow μ z s 3 := by rw [edgeFlow_height]; split_ifs <;> positivity
    refine ⟨Metric.mem_cthickening_of_dist_le _ z _ _ hz.1 ?_, hy'⟩
    have hs' : s * (3 * B₁) ≤ r :=
      (le_div_iff₀ (by positivity)).1 (hs.2.trans (hle.trans (min_le_right _ _)))
    refine (dist_pi_le_iff hr.le).2 fun ν => ?_
    by_cases hμ : μ = 3
    · rcases eq_or_ne ν 3 with rfl | hν
      · have hexp : Real.exp s - 1 ≤ 3 * s := by
          have hs1 : s ≤ 1 := hs.2.trans hh1
          have := abs_le.1 (Real.abs_exp_sub_one_le (x := s)
            (by rw [abs_of_nonneg hs.1]; exact hs1))
          rw [abs_of_nonneg hs.1] at this
          linarith [hs.1]
        have h1 : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs.1]
        simp only [edgeFlow, if_pos hμ, Function.update_self, Real.dist_eq]
        rw [show z 3 * Real.exp s - z 3 = z 3 * (Real.exp s - 1) by ring, abs_mul,
          abs_of_pos hy, abs_of_nonneg h1]
        calc z 3 * (Real.exp s - 1) ≤ B₁ * (3 * s) := mul_le_mul hyB hexp h1 hB₁.le
          _ ≤ r := by linarith
      · simp [edgeFlow, hμ, hν, hr.le]
    · rcases eq_or_ne ν μ with rfl | hν
      · simp only [edgeFlow, if_neg hμ, Function.update_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_nonneg hs.1]
        nlinarith [hs.1, le_max_right B 1]
      · simp [edgeFlow, hμ, hν, hr.le]
  have hpow : ∀ (p : ℝ), ∀ s ∈ Icc 0 h,
      edgeFlow μ z s 3 ^ p ≤ Real.exp |p| * z 3 ^ p := by
    intro p s hs
    rw [edgeFlow_height]
    split_ifs
    · rw [Real.mul_rpow hy.le (Real.exp_pos s).le, ← Real.exp_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hy.le _)
      nlinarith [le_abs_self p, abs_nonneg p, hs.1, hs.2.trans hh1]
    · exact le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) (Real.one_le_exp (abs_nonneg _))
  have hO : ∀ s ∈ Icc 0 h, edgeFlow μ z s ∈ W ∩ upperPart := fun s hs =>
    ⟨hrW (hmem s hs).1, (hmem s hs).2⟩
  have key := norm_deriv_le_of_second (F := fun s => f (edgeFlow μ z s))
    (F' := fun s => conormalDeriv [μ] f (edgeFlow μ z s))
    (F'' := fun s => conormalDeriv [μ] (conormalDeriv [μ] f) (edgeFlow μ z s))
    (A := max A₀ 0 * Real.exp |a| * z 3 ^ a) (M := max M₀ 0 * Real.exp |c| * z 3 ^ c) hh
    (fun s hs => (hasDerivAt_comp_edgeFlow μ z s
      ((hf2.1 _ (hO s hs)).differentiableAt (by simp))).hasDerivWithinAt)
    (fun s hs => (hasDerivAt_comp_edgeFlow μ z s
      ((contDiffAt_conormalDeriv (hf2.1 _ (hO s hs)) [μ]).differentiableAt
        (by simp))).hasDerivWithinAt)
    (fun s hs => by
      refine (hA₀ _ (hmem s hs)).trans ((mul_le_mul_of_nonneg_right (le_max_left A₀ 0)
        (Real.rpow_nonneg (hmem s hs).2.le _)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow a s hs) (le_max_right _ _))
    (fun s hs => by
      rw [← conormalDeriv_append]
      refine (hM₀ _ (hmem s hs)).trans ((mul_le_mul_of_nonneg_right (le_max_left M₀ 0)
        (Real.rpow_nonneg (hmem s hs).2.le _)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow c s hs) (le_max_right _ _))
  have e1 : z 3 ^ a / z 3 ^ ((a - c) / 2) = z 3 ^ ((a + c) / 2) := by
    rw [← Real.rpow_sub hy]; ring_nf
  have e2 : z 3 ^ c * z 3 ^ ((a - c) / 2) = z 3 ^ ((a + c) / 2) := by
    rw [← Real.rpow_add hy]; ring_nf
  have hz0 : edgeFlow μ z 0 = z := by by_cases hμ : μ = 3 <;> simp [edgeFlow, hμ]
  simp only [hz0, h] at key
  refine (le_of_eq (by simp [conormalDeriv])).trans (key.trans (le_of_eq ?_))
  have hp : z 3 ^ ((a - c) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  calc 2 * (max A₀ 0 * Real.exp |a| * z 3 ^ a) / (κ * z 3 ^ ((a - c) / 2)) +
        max M₀ 0 * Real.exp |c| * z 3 ^ c * (κ * z 3 ^ ((a - c) / 2))
      = 2 * (max A₀ 0 * Real.exp |a|) / κ * (z 3 ^ a / z 3 ^ ((a - c) / 2)) +
          max M₀ 0 * Real.exp |c| * κ * (z 3 ^ c * z 3 ^ ((a - c) / 2)) := by
        field_simp
    _ = _ := by rw [e1, e2]; ring

/-- The loss in the exponent after each round of interpolation. -/
def interpolationLoss : ℕ → ℝ
  | 0 => 1
  | k + 1 => interpolationLoss k - interpolationLoss k ^ 2 / 2

/-- It lies in `(0, 1]` and tends to zero. -/
theorem tendsto_interpolationLoss :
    (∀ k, interpolationLoss k ∈ Ioc (0 : ℝ) 1) ∧ Tendsto interpolationLoss atTop (𝓝 0) := by
  have hmem : ∀ k, interpolationLoss k ∈ Ioc (0 : ℝ) 1 := fun k => by
    induction k with
    | zero => simp [interpolationLoss]
    | succ k ih => constructor <;> simp only [interpolationLoss] <;> nlinarith [ih.1, ih.2]
  have hanti : Antitone interpolationLoss := antitone_nat_of_succ_le fun k => by
    simp only [interpolationLoss]; nlinarith [sq_nonneg (interpolationLoss k)]
  have hbdd : BddBelow (range interpolationLoss) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hmem k).1.le⟩
  have h1 := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ k, interpolationLoss k
  have h2 : Tendsto (fun k => interpolationLoss (k + 1)) atTop (𝓝 (L - L ^ 2 / 2)) :=
    h1.sub ((h1.pow 2).div_const 2)
  have h3 := tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat 1)) h2
  have hL : L = 0 := by nlinarith [sq_nonneg L]
  exact ⟨hmem, hL ▸ h1⟩

/-- **Interpolation.**  A conormal function of order `b` that is `O(y ^ a)` is conormal of every
order below `a`. -/
theorem IsConormal.of_bound (hW : IsOpen W) {a b : ℝ} (hf : IsConormal b W f)
    (hf0 : IsConormalUpTo 0 a W f) {δ : ℝ} (hδ : 0 < δ) : IsConormal (a - δ) W f := by
  rcases le_or_gt a b with hab | hab
  · exact hf.mono (by linarith)
  obtain ⟨hmem, hlim⟩ := tendsto_interpolationLoss
  -- Every round lowers the loss in one derivative.
  have one : ∀ (k : ℕ) {f : Coord → E} {a : ℝ}, b ≤ a → IsConormal b W f →
      IsConormalUpTo 0 a W f → ∀ μ, IsConormalUpTo 0 (a - (a - b) * interpolationLoss k) W
        (conormalDeriv [μ] f) := by
    intro k
    induction k with
    | zero => exact fun _ hf _ μ => (hf.deriv μ 0).mono (by simp [interpolationLoss])
    | succ k ih =>
      intro f a hab hf hf0 μ
      obtain ⟨hk, hk'⟩ := hmem k
      set a' := a - (a - b) * interpolationLoss k
      have ha' : b ≤ a' := by simp only [a']; nlinarith
      set c := a' - (a' - b) * interpolationLoss k
      have h1 : ∀ ν, IsConormalUpTo 0 a' W (conormalDeriv [ν] f) := fun ν => ih hab hf hf0 ν
      have hca : c ≤ a := by simp only [c, a']; nlinarith
      have hca' : c ≤ a' := by simp only [c]; nlinarith
      have h2 : IsConormalUpTo 2 c W f :=
        isConormalUpTo_succ.2 ⟨hf0.mono hca, fun ν => isConormalUpTo_succ.2
          ⟨(h1 ν).mono hca', fun ρ => ih ha' (hf.deriv ν) (h1 ν) ρ⟩⟩
      refine (hf0.deriv_of_bound hca h2 hW μ).mono (le_of_eq ?_)
      simp only [c, a', interpolationLoss]
      ring
  intro n
  induction n generalizing f a δ with
  | zero => exact hf0.mono (by linarith)
  | succ n ih =>
    refine isConormalUpTo_succ.2 ⟨hf0.mono (by linarith), fun μ => ?_⟩
    obtain ⟨k, hk⟩ :=
      (hlim.eventually (gt_mem_nhds (show 0 < δ / 2 / (a - b) from div_pos (by linarith)
        (by linarith)))).exists
    have hd := one k hab.le hf hf0 μ
    have hk' : (a - b) * interpolationLoss k ≤ δ / 2 := by
      rw [mul_comm]; exact ((lt_div_iff₀ (by linarith)).1 hk).le
    rcases le_or_gt (a - δ / 2) b with hb | hb
    · exact ((hf.deriv μ) n).mono (by linarith)
    · exact (ih (δ := δ / 2) (hf.deriv μ) (hd.mono (by linarith : a - δ / 2 ≤ _)) (by linarith)
        hb).mono (by linarith)

end KapustinWitten
