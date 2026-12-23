/-
Solutions of the Seiberg-Witten equations whose parts along the field have the same length.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Boxes
import Canon.Lemmas.SeibergWitten.MovingField.HasPhase
import Canon.Lemmas.SeibergWitten.VortexPosition.SectionPhase

/-!
# Phases from lengths

For a large field without zeros let the parts of two solutions along the field have nearly the same
length near a point. Then the solutions are near each other up to a phase, in the unit of length
that belongs to the field.

## Main results

* `SeibergWitten.MovingField.exists_hasPhase_of_norm_firstPart`
-/

open Complex EmbeddedContact Filter Metric Set SeibergWitten.ZeroLine Topology
open SeibergWitten.VortexPosition
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- A spinor with the parts `u` and `v`, up to a phase. -/
private theorem norm_mul_sub_le {g u₀ u₁ v₀ v₁ x y : ℂ} {D ε δ : ℝ} (hg : ‖g‖ = 1) (hx : ‖x‖ ≤ D)
    (hy : ‖y‖ ≤ D ^ 2) (hu : ‖g * u₀ - u₁‖ ≤ ε) (h₀ : ‖v₀‖ ≤ δ) (h₁ : ‖v₁‖ ≤ δ) :
    ‖g * (x * u₀ + y * v₀) - (x * u₁ + y * v₁)‖ ≤ D * ε + D ^ 2 * (2 * δ) := by
  have h1 : g * (x * u₀ + y * v₀) - (x * u₁ + y * v₁) =
    x * (g * u₀ - u₁) + y * (g * v₀ - v₁) := by ring
  rw [h1]
  have h2 : ‖g * v₀ - v₁‖ ≤ 2 * δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hg, one_mul]
    linarith
  have hD := (norm_nonneg _).trans hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  gcongr

private theorem norm_smul_turn_le {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {l : ℝ} (hl : 0 ≤ l)
    (x : ℂ × ℂ) : ‖l • turn a b x‖ ≤ 2 * l * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg hl, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((turn a b).le_of_opNorm_le (norm_turn_le hab) x) hl

/-- Phases in other linear coordinates. -/
private theorem exists_phase_of_turn {l ε ρ ρ' m : ℝ} {a b : ℂ} {p : ℂ × ℂ} (hl : 0 < l)
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hm : 0 ≤ m) (hρ : 2 * ρ ≤ l * ρ') {u : Fin 2 → ℂ × ℂ → ℂ}
    {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {g : ℂ × ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 ρ'))
    (h : ∀ x ∈ ball 0 ρ', ‖g x‖ = 1 ∧
      ‖g x * u 0 (p + l • turn a b x) - u 1 (p + l • turn a b x)‖ ≤ ε ∧ ∀ y,
        |(l • (A 0 (p + l • turn a b x)).comp (turn a b)) y - (conj (g x) * fderiv ℝ g x y).im -
          (l • (A 1 (p + l • turn a b x)).comp (turn a b)) y| ≤ m * ‖y‖) :
    ∃ g : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ g (ball p ρ) ∧ ∀ q ∈ ball p ρ, ‖g q‖ = 1 ∧
      ‖g q * u 0 q - u 1 q‖ ≤ ε ∧ ∀ x,
        |A 0 q x - (conj (g q) * fderiv ℝ g q x).im - A 1 q x| ≤ 2 * m / l * ‖x‖ := by
  have hab' : ‖conj a‖ ^ 2 + ‖-b‖ ^ 2 = 1 := by simpa using hab
  let T : ℂ × ℂ →L[ℝ] ℂ × ℂ := l⁻¹ • turn (conj a) (-b)
  have hT (x : ℂ × ℂ) : ‖T x‖ ≤ 2 * l⁻¹ * ‖x‖ := norm_smul_turn_le hab' (by positivity) x
  have hTφ (x : ℂ × ℂ) : l • turn a b (T x) = x := by
    have h5 := turn_turn hab' x
    simp only [conj_conj, neg_neg] at h5
    change l • turn a b (l⁻¹ • turn (conj a) (-b) x) = x
    rw [map_smul, smul_inv_smul₀ hl.ne', h5]
  have hTb (q : ℂ × ℂ) (hq : q ∈ ball p ρ) : T (q - p) ∈ ball 0 ρ' := by
    rw [mem_ball_iff_norm] at hq
    rw [mem_ball_zero_iff]
    refine (hT _).trans_lt ?_
    rw [mul_right_comm, ← div_eq_mul_inv, div_lt_iff₀' hl]
    linarith
  refine ⟨fun q => g (T (q - p)), hg.comp (by fun_prop) hTb, fun q hq => ?_⟩
  obtain ⟨h5, h6, h7⟩ := h _ (hTb q hq)
  have hq2 : p + l • turn a b (T (q - p)) = q := by rw [hTφ, add_sub_cancel]
  rw [hq2] at h6 h7
  refine ⟨h5, h6, fun x => ?_⟩
  have h8 (i) : (l • (A i q).comp (turn a b)) (T x) = A i q x := by
    rw [smul_apply, ContinuousLinearMap.comp_apply, ← map_smul, hTφ]
  have h9 : fderiv ℝ (fun q => g (T (q - p))) q x = fderiv ℝ g (T (q - p)) (T x) := by
    have h13 : HasFDerivAt (fun q => T (q - p)) T q := by
      simp only [map_sub]
      exact T.hasFDerivAt.sub_const (T p)
    have h14 : DifferentiableAt ℝ g (T (q - p)) :=
      (hg.contDiffAt (isOpen_ball.mem_nhds (hTb q hq))).differentiableAt (by simp)
    exact congrArg (fun L => L x) (h14.hasFDerivAt.comp q h13).fderiv
  have h10 := h7 (T x)
  rw [h8, h8] at h10
  rw [h9]
  refine h10.trans ((mul_le_mul_of_nonneg_left (hT x) hm).trans_eq ?_)
  ring

/-- **Solutions of the same length** near a vacuum are near each other up to a phase. -/
theorem exists_hasPhase_of_norm_firstPart (D R : ℝ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ} {α β : Fin 2 → ℂ × ℂ → ℂ}
      {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      (∀ i, IsThickSolution s t (α i) (β i) (A i) D κ U) → closedBall p r ⊆ U →
      (∀ q ∈ closedBall p r,
        |‖firstPart s t (α 0) (β 0) q‖ - ‖firstPart s t (α 1) (β 1) q‖| ≤ 1 / K) →
        HasPhase ε R κ 1 A α β p := by
  have hD := le_max_left 1 D
  obtain ⟨l, hl, hl1, hlr, hlD⟩ :
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ 4 * l ≤ r ∧ 84 * l * max 1 D ^ 2 ≤ 1 := by
    have h0 : 0 < 84 * max 1 D ^ 2 := by positivity
    refine ⟨min (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · linarith [(min_le_left (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2))).trans (min_le_right _ _)]
    · linarith [(le_div_iff₀ h0).1 (min_le_right (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2)))]
  obtain ⟨D', hD'⟩ := exists_isThickSolution_comp_turn D hl
  obtain ⟨K, hK, h⟩ := exists_isVortexSection D' one_pos
  obtain ⟨K₁, hK₁, h1⟩ := exists_phase_of_isVortexSection K (t := 1) (R := 4 * |R|)
    (ε := ε / (4 * max 1 D)) one_pos (by positivity)
  obtain ⟨K₂, hK₂, h2⟩ := exists_isBoundedAt D (half_pos hr)
  have hl2 : 0 < l ^ 2 := by positivity
  let δ : ℝ := ε / (4 * max 1 D ^ 2)
  have hδ : 0 < δ := by positivity
  refine ⟨max (max (K / l ^ 2) K₁) (max (K₁ / l ^ 2) (max (max K₂ (K₂ * D))
    (max (4 * K₂ * D ^ 2 / δ ^ 2) ((2 * R / r) ^ 2)))), hK₁.trans_le ((le_max_right _ _).trans
      (le_max_left _ _)), fun κ hκ U s t α β A p hs hU hlen => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3, ⟨k4, k5⟩, k6, k7⟩ := (max_le_iff.1 hκ).imp max_le_iff.1
    fun h => (max_le_iff.1 h).imp id fun h => (max_le_iff.1 h).imp max_le_iff.1 max_le_iff.1
  have hκ0 : 0 < κ := hK₁.trans_le k2
  rw [div_le_iff₀' hl2] at k1 k3
  obtain ⟨a, b, hab, hst⟩ := (hs 0).isVacuumOn.exists_turn hU hl hlr (le_max_right 1 D) hD hlD
  have h3 := fun i => h (l ^ 2 * κ) k1 (hD' p hab (hs i)) isOpen_ball isBounded_ball
    (fun x hx y hy => hU (by
      have h3 := norm_le_norm_add_norm_sub' y x
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      refine (norm_smul_turn_le hab hl.le y).trans ?_
      nlinarith [mem_ball_zero_iff.1 hx, mem_closedBall_iff_norm.1 hy])) hst
  have h4 (i) := funext fun x => (firstPart_comp_turn (l := l) (α := α i) (β := β i) (s := s)
    (t := t) hab p x 0).1
  simp only [h4] at h3
  obtain ⟨g, hg, hg1⟩ := h1 _ (2 * (l ^ 2 * κ)) (ball 0 1) _ _ 0 (by linarith) isOpen_ball (h3 0).1
    (fun i => (h3 i).2.1) subset_rfl (h3 0).2.2.2.2 fun x hx => by
      refine (hlen _ ?_).trans (one_div_le_one_div_of_le hK₁
        ((le_max_right _ _).trans (le_max_left _ _)))
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      refine (norm_smul_turn_le hab hl.le x).trans ?_
      nlinarith [mem_ball_zero_iff.1 hx]
  have hs2 : √(2 * (l ^ 2 * κ)) ≤ 2 * l * √κ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ0.le]
    nlinarith [mul_pos hl2 hκ0]
  obtain ⟨g, hg, hg1⟩ := exists_phase_of_turn (p := p) (ρ := R / √(κ * 1))
    (u := fun i => firstPart s t (α i) (β i)) (A := A) hl hab (by positivity) (by
      rw [mul_one]
      calc 2 * (R / √κ) ≤ 2 * (|R| / √κ) := by gcongr; exact le_abs_self R
        _ = l * (4 * |R| / (2 * l * √κ)) := by field_simp; ring
        _ ≤ _ := by gcongr) hg hg1
  refine ⟨g, hg, fun q hq => ?_⟩
  obtain ⟨h5, h6, h7⟩ := hg1 q hq
  have hqU : closedBall q (r / 2) ⊆ U := by
    refine (closedBall_subset_closedBall' ?_).trans hU
    rw [mem_ball_iff_norm, mul_one, lt_div_iff₀ (Real.sqrt_pos.2 hκ0)] at hq
    have h8 := (le_abs_self _).trans (Real.abs_le_sqrt k7)
    have h9 : 0 < R := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans_lt hq
    have h10 := (mul_le_mul_of_nonneg_left h8 (norm_nonneg (q - p))).trans_lt hq
    rw [← mul_div_assoc, div_lt_iff₀ hr] at h10
    rw [dist_eq_norm]
    nlinarith
  have hqU' := hqU (mem_closedBall_self (by positivity))
  have hm := (hs 0).isVacuumOn.norm_sq_pos hqU'
  have hst0 := (hs 0).isVacuumOn.norm_iteratedFDeriv_le q hqU' 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at hst0
  have hm1 : ‖((‖s q‖ ^ 2 + ‖t q‖ ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ max 1 D := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hm.le, inv_le_iff_one_le_mul₀ hm]
    exact ((hs 0).isVacuumOn.one_le q hqU').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le)
  have h8 (i) : ‖secondPart s t (α i) (β i) q‖ ≤ δ := by
    obtain ⟨-, -, -, -, h9, -⟩ := (h2 κ k4 (hs i) hqU).sizes (hs i).isVacuumOn hqU' hκ0 k5
    rw [div_le_iff₀ (by positivity)] at k6
    exact (sq_le_sq₀ (norm_nonneg _) hδ.le).1 (le_of_mul_le_mul_left (h9.trans k6) hκ0)
  have h9 : max 1 D * (ε / (4 * max 1 D)) + max 1 D ^ 2 * (2 * δ) ≤ ε * √1 := by
    have h10 : max 1 D ≠ 0 := by positivity
    simp only [δ, Real.sqrt_one]
    field_simp
    norm_num
  have h10 (i) := eq_firstPart_add_secondPart (α := α i) (β := β i) hm.ne'
  refine ⟨h5, ?_, ?_, fun x => ?_⟩
  · rw [(h10 0).1, (h10 1).1]
    refine (norm_mul_sub_le h5 (hst0.1.trans (le_max_right _ _)) ?_ h6 (h8 0) (h8 1)).trans h9
    rw [norm_neg, norm_mul, norm_conj, sq (max 1 D)]
    exact mul_le_mul (hst0.2.trans (le_max_right _ _)) hm1 (norm_nonneg _) (by positivity)
  · rw [(h10 0).2, (h10 1).2]
    refine (norm_mul_sub_le h5 (hst0.2.trans (le_max_right _ _)) ?_ h6 (h8 0) (h8 1)).trans h9
    rw [norm_mul, norm_conj, sq (max 1 D)]
    exact mul_le_mul (hst0.1.trans (le_max_right _ _)) hm1 (norm_nonneg _) (by positivity)
  · refine (h7 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    rw [mul_one, div_le_iff₀ hl]
    calc 2 * (ε / (4 * max 1 D) * √(2 * (l ^ 2 * κ)))
        ≤ 2 * (ε / (4 * 1) * (2 * l * √κ)) := by gcongr
      _ = ε * √κ * l := by ring

end SeibergWitten.MovingField
