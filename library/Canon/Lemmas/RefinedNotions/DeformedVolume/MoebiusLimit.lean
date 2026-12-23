/-
Limits of Möbius transformations given by the images of three points.
-/
import Canon.Lemmas.Hyperbolic.IsometryConvergence
import Canon.Lemmas.Kleinian.Deformation.Moebius

/-!
# Limits of Möbius transformations

A Möbius transformation depends continuously on the images of three points.

## Main results

* `RefinedNotions.tendsto_moebius_of_three`.
-/

noncomputable section

open Filter Topology Hyperbolic Kleinian.Deformation
open scoped MatrixGroups OnePoint

namespace RefinedNotions

variable {T : Type*} {l : Filter T}

/-- If squares of complex numbers converge, so do the numbers, up to signs. -/
theorem exists_sign_tendsto {f : T → ℂ} {w : ℂ}
    (h : Tendsto (fun t => f t ^ 2) l (𝓝 (w ^ 2))) :
    ∃ ε : T → ℂ, (∀ t, ε t = 1 ∨ ε t = -1) ∧ Tendsto (fun t => ε t * f t) l (𝓝 w) := by
  classical
  refine ⟨fun t => if ‖f t - w‖ ≤ ‖f t + w‖ then 1 else -1, fun t => by
    simp only
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl], ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => Real.le_sqrt_of_sq_le ?_) h1
  have h2 : ‖f t ^ 2 - w ^ 2‖ = ‖f t - w‖ * ‖f t + w‖ := by
    rw [← norm_mul]; congr 1; ring
  rw [h2]
  simp only
  split_ifs with h3
  · rw [one_mul, sq]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  · rw [show -1 * f t - w = -(f t + w) by ring, norm_neg, sq]
    exact mul_le_mul_of_nonneg_right (not_le.1 h3).le (norm_nonneg _)

/-- The factor by which a matrix multiplies the vector of a point. -/
theorem entries_of_moebiusAtInfinity_eq {A : SL(2, ℂ)} {z u : ℂ}
    (h : moebiusAtInfinity A (z : OnePoint ℂ) = (u : OnePoint ℂ)) :
    A 1 0 * z + A 1 1 ≠ 0 ∧ A 0 0 * z + A 0 1 = (A 1 0 * z + A 1 1) * u := by
  have h1 := denom_ne_zero_of_ne_infty (h ▸ OnePoint.coe_ne_infty u)
  refine ⟨h1, ?_⟩
  rw [moebiusAtInfinity_coe_of_ne h1, OnePoint.coe_eq_coe, moebiusMap, div_eq_iff h1] at h
  rw [h, mul_comm]

/-- The factors of two points. -/
theorem factor_mul_factor {A : SL(2, ℂ)} {z u z' u' : ℂ}
    (h : moebiusAtInfinity A (z : OnePoint ℂ) = (u : OnePoint ℂ))
    (h' : moebiusAtInfinity A (z' : OnePoint ℂ) = (u' : OnePoint ℂ)) :
    (A 1 0 * z + A 1 1) * (A 1 0 * z' + A 1 1) * (u - u') = z - z' := by
  have h1 := (entries_of_moebiusAtInfinity_eq h).2
  have h2 := (entries_of_moebiusAtInfinity_eq h').2
  linear_combination (z - z') * det_entries A - (A 1 0 * z' + A 1 1) * h1 +
    (A 1 0 * z + A 1 1) * h2

/-- **A Möbius transformation depends continuously on the images of three points.** -/
theorem tendsto_moebius_of_three {P : T → SL(2, ℂ)} {G : SL(2, ℂ)} {z u : Fin 3 → T → ℂ}
    {z₀ u₀ : Fin 3 → ℂ}
    (hP : ∀ i, ∀ᶠ t in l, moebiusAtInfinity (P t) (z i t : OnePoint ℂ) = (u i t : OnePoint ℂ))
    (hG : ∀ i, moebiusAtInfinity G (z₀ i : OnePoint ℂ) = (u₀ i : OnePoint ℂ))
    (hz : ∀ i, Tendsto (z i) l (𝓝 (z₀ i))) (hu : ∀ i, Tendsto (u i) l (𝓝 (u₀ i)))
    (hz₀ : Function.Injective z₀) (x : Hyperbolic.UpperHalfSpace) :
    Tendsto (fun t => moebius (P t) x) l (𝓝 (moebius G x)) := by
  have hu₀ : Function.Injective u₀ := fun i j e => hz₀ (OnePoint.coe_injective
    ((moebiusHomeomorph G).injective ((hG i).trans ((congrArg _ e).trans (hG j).symm))))
  set f : Fin 3 → T → ℂ := fun i t => P t 1 0 * z i t + P t 1 1
  set f₀ : Fin 3 → ℂ := fun i => G 1 0 * z₀ i + G 1 1
  have hf₀ : ∀ i, f₀ i ≠ 0 := fun i => (entries_of_moebiusAtInfinity_eq (hG i)).1
  have hf : ∀ i, ∀ᶠ t in l, f i t ≠ 0 := fun i => (hP i).mono fun t ht =>
    (entries_of_moebiusAtInfinity_eq ht).1
  have hprod : ∀ i j, i ≠ j → Tendsto (fun t => f i t * f j t) l (𝓝 (f₀ i * f₀ j)) :=
    fun i j hij => by
      have h0 : u₀ i - u₀ j ≠ 0 := sub_ne_zero.2 (hu₀.ne hij)
      have h1 := ((hz i).sub (hz j)).div ((hu i).sub (hu j)) h0
      rw [← factor_mul_factor (hG i) (hG j), mul_div_cancel_right₀ _ h0] at h1
      refine h1.congr' ?_
      filter_upwards [hP i, hP j, ((hu i).sub (hu j)).eventually_ne h0] with t h2 h3 h4
      rw [Pi.div_apply, ← factor_mul_factor h2 h3, mul_div_cancel_right₀ _ h4]
  have hsq : Tendsto (fun t => f 0 t ^ 2) l (𝓝 (f₀ 0 ^ 2)) := by
    have h1 := ((hprod 0 1 (by decide)).mul (hprod 0 2 (by decide))).div (hprod 1 2 (by decide))
      (mul_ne_zero (hf₀ 1) (hf₀ 2))
    have e : ∀ a b c : ℂ, b ≠ 0 → c ≠ 0 → a * b * (a * c) / (b * c) = a ^ 2 := fun a b c hb hc => by
      field_simp
    rw [e _ _ _ (hf₀ 1) (hf₀ 2)] at h1
    refine h1.congr' ?_
    filter_upwards [hf 1, hf 2] with t h2 h3
    exact e _ _ _ h2 h3
  obtain ⟨ε, hε, h0⟩ := exists_sign_tendsto hsq
  have h1 : Tendsto (fun t => ε t * f 1 t) l (𝓝 (f₀ 1)) := by
    have h2 := (hprod 0 1 (by decide)).div h0 (hf₀ 0)
    rw [mul_div_cancel_left₀ _ (hf₀ 0)] at h2
    refine h2.congr' ?_
    filter_upwards [hf 0] with t h3
    rw [Pi.div_apply]
    rcases hε t with h4 | h4 <;> rw [h4] <;> field_simp
  -- the entries
  have hd0 : z₀ 0 - z₀ 1 ≠ 0 := sub_ne_zero.2 (hz₀.ne (by decide))
  have hd := (hz 0).sub (hz 1)
  have hc : Tendsto (fun t => ε t * P t 1 0) l (𝓝 (G 1 0)) := by
    have h2 := (h0.sub h1).div hd hd0
    rw [show f₀ 0 - f₀ 1 = G 1 0 * (z₀ 0 - z₀ 1) by simp only [f₀]; ring,
      mul_div_cancel_right₀ _ hd0] at h2
    refine h2.congr' ?_
    filter_upwards [hd.eventually_ne hd0] with t h3
    rw [Pi.div_apply, div_eq_iff h3]
    simp only [f]
    ring
  have ha : Tendsto (fun t => ε t * P t 0 0) l (𝓝 (G 0 0)) := by
    have h2 := ((h0.mul (hu 0)).sub (h1.mul (hu 1))).div hd hd0
    rw [← (entries_of_moebiusAtInfinity_eq (hG 0)).2, ← (entries_of_moebiusAtInfinity_eq (hG 1)).2,
      add_sub_add_right_eq_sub, ← mul_sub, mul_div_cancel_right₀ _ hd0] at h2
    refine h2.congr' ?_
    filter_upwards [hd.eventually_ne hd0, hP 0, hP 1] with t h3 h4 h5
    rw [Pi.div_apply, div_eq_iff h3]
    linear_combination -ε t * (entries_of_moebiusAtInfinity_eq h4).2 +
      ε t * (entries_of_moebiusAtInfinity_eq h5).2
  have hd' : Tendsto (fun t => ε t * P t 1 1) l (𝓝 (G 1 1)) := by
    have h2 := h0.sub (hc.mul (hz 0))
    rw [show f₀ 0 - G 1 0 * z₀ 0 = G 1 1 by simp only [f₀]; ring] at h2
    refine h2.congr fun t => ?_
    simp only [f]
    ring
  have hb : Tendsto (fun t => ε t * P t 0 1) l (𝓝 (G 0 1)) := by
    have h2 := (h0.mul (hu 0)).sub (ha.mul (hz 0))
    rw [← (entries_of_moebiusAtInfinity_eq (hG 0)).2, add_sub_cancel_left] at h2
    refine h2.congr' ?_
    filter_upwards [hP 0] with t h4
    linear_combination -ε t * (entries_of_moebiusAtInfinity_eq h4).2
  have hex : ∀ t, ∃ Q : SL(2, ℂ), moebius Q = moebius (P t) ∧ ∀ i j, Q i j = ε t * P t i j :=
    fun t => by
      rcases hε t with e | e
      · exact ⟨P t, rfl, fun i j => by rw [e, one_mul]⟩
      · refine ⟨-P t, ?_, fun i j => by
          rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_one_mul]⟩
        rw [← neg_one_mul, map_mul, (moebius_eq_one_iff (-1)).2 (Or.inr rfl), one_mul]
  choose Q hQ hQe using hex
  have h2 := tendsto_moebius_apply (l := l) (A := Q) (A₀ := G) (fun i j => by
    simp only [hQe]
    fin_cases i <;> fin_cases j
    exacts [ha, hb, hc, hd']) x
  simpa only [hQ] using h2

end RefinedNotions
