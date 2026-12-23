/-
Normalised solutions of a gluing system depend holomorphically on the parameter.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.GlueSystem

/-!
# Holomorphic dependence on the parameter

If for the parameter zero a solution of a gluing system is determined by a linear normalisation
of its values at the centres, and normalised solutions exist for the nearby parameters, then
these are complex differentiable in the point and the parameter jointly: the difference quotients
in the parameter are bounded, as otherwise their rescaled limit would be a solution with
normalisation zero, and their limits are the unique solutions of the differentiated relations.

## Main results

* `StableMappingClass.Moduli.GlueSystem.exists_differentiableOn`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli.GlueSystem

variable {ι : Type*} {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S : GlueSystem ι P) (L : (ι → ℂ) →ₗ[ℂ] Y)

/-- The only solution on the discs of radius `ρ` with normalisation zero vanishes on the discs of
radius `1/2`. -/
def IsDetermined (ρ : ℝ) (b : P) : Prop :=
  ∀ H, S.Solves ρ b H → L (fun α => H α 0) = 0 → ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), H α z = 0

variable {S L}

/-- Uniform limits of functions of maximum one on the half discs do not vanish there. -/
theorem not_eventually_norm_one [Finite ι] {Hn : ℕ → ι → ℂ → ℂ} {G : ι → ℂ → ℂ} {r : ℝ}
    (hr : 1 / 2 ≤ r) (hG : ∀ α, TendstoUniformlyOn (fun n => Hn n α) (G α) atTop (closedBall 0 r))
    (hG0 : ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), G α z = 0)
    (h1 : ∀ n, ∃ α, ∃ z ∈ closedBall (0 : ℂ) (1 / 2), ‖Hn n α z‖ = 1) : False := by
  have h : ∀ᶠ n in atTop, ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖Hn n α z‖ < 1 / 2 := by
    refine eventually_all.2 fun α => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hG α) (1 / 2) (by norm_num)] with n hn z hz
    simpa [hG0 α z hz] using hn z (closedBall_subset_closedBall hr hz)
  obtain ⟨n, hn⟩ := h.exists
  obtain ⟨α, z, hz, hz1⟩ := h1 n
  have := hn α z hz
  linarith

/-- The maximum on the half discs is attained. -/
theorem exists_max_halfDiscs [Finite ι] [Nonempty ι] {H : ι → ℂ → ℂ}
    (hH : ∀ α, ContinuousOn (H α) (closedBall 0 (1 / 2))) :
    ∃ α₀, ∃ z₀ ∈ closedBall (0 : ℂ) (1 / 2), ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖H α z‖ ≤ ‖H α₀ z₀‖ := by
  choose w hw hmax using fun α => (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num)) (hH α).norm
  obtain ⟨α₀, h₀⟩ := Finite.exists_max fun α => ‖H α (w α)‖
  exact ⟨α₀, w α₀, hw α₀, fun α z hz => (hmax α hz).trans (h₀ α)⟩

omit [FiniteDimensional ℂ P] in
/-- Solutions are bounded on the discs of radius `3/4` by their values on the half discs. -/
theorem norm_le_mul_of_solves {δ C M ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ' : ρ ≤ 3 / 4)
    (hcov : ∀ b ∈ closedBall (0 : P) δ,
      ∀ α, ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ∃ k, S.src k = α ∧ ∀ b' ∈ closedBall (0 : P) δ,
        (z, b') ∈ S.dom k ∧ S.map k (z, b') ∈ ball (0 : ℂ) (1 / 2) ∧ ‖S.coef k (z, b')‖ ≤ C ∧
        ‖S.map k (z, b') - S.map k (z, b)‖ ≤ C * ‖b' - b‖ ∧
        ‖S.coef k (z, b') - S.coef k (z, b)‖ ≤ C * ‖b' - b‖)
    (hC : 0 ≤ C) {b : P} (hb : b ∈ closedBall (0 : P) δ) {H : ι → ℂ → ℂ} (hH : S.Solves ρ b H)
    (hM : ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖H α z‖ ≤ M) :
    ∀ α, ∀ z ∈ ball (0 : ℂ) ρ, ‖H α z‖ ≤ C * M := by
  intro α z hz
  obtain ⟨k, rfl, hk⟩ := hcov b hb α z (ball_subset_closedBall (ball_subset_ball hρ' hz))
  obtain ⟨h1, h2, h3, -, -⟩ := hk b hb
  rw [hH.2 k z h1 hz (ball_subset_ball hρ h2), add_zero, norm_mul]
  exact mul_le_mul h3 (hM _ _ (ball_subset_closedBall h2)) (norm_nonneg _) hC

/-- Determinedness at zero on the discs of radius `9/16` gives it nearby on those of radius
`5/8`. -/
theorem exists_forall_isDetermined [Finite ι] (h0 : IsDetermined S L (9 / 16) 0) :
    ∃ δ > (0 : ℝ), ∀ b ∈ closedBall (0 : P) δ, IsDetermined S L (5 / 8) b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun b _ H _ _ α => isEmptyElim α⟩
  obtain ⟨δ, hδ, C, hC, hcov⟩ := S.exists_cover
  by_contra hcon
  push Not at hcon
  have hbad : ∀ n : ℕ, ∃ b ∈ closedBall (0 : P) (δ / (n + 1)), ∃ H : ι → ℂ → ℂ,
      S.Solves (5 / 8) b H ∧ L (fun α => H α 0) = 0 ∧
      (∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖H α z‖ ≤ 1) ∧
      ∃ α, ∃ z ∈ closedBall (0 : ℂ) (1 / 2), ‖H α z‖ = 1 := by
    intro n
    obtain ⟨b, hb, hnd⟩ := hcon (δ / (n + 1)) (by positivity)
    simp only [IsDetermined, not_forall] at hnd
    obtain ⟨H, hH, hL, β, w, hw, hne⟩ := hnd
    obtain ⟨α₀, z₀, hz₀, hmax⟩ := exists_max_halfDiscs fun α =>
      (hH.1 α).continuousOn.mono (closedBall_subset_ball (by norm_num))
    have hpos : 0 < ‖H α₀ z₀‖ := (norm_pos_iff.2 hne).trans_le (hmax β w hw)
    set a : ℂ := ((‖H α₀ z₀‖⁻¹ : ℝ) : ℂ)
    have ha : ‖a‖ = ‖H α₀ z₀‖⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨b, hb, fun α z => a * H α z, ?_, ?_, fun α z hz => ?_, α₀, z₀, hz₀, ?_⟩
    · have := hH.const_mul a
      simpa [Solves] using this
    · have : (fun α => a * H α 0) = a • fun α => H α 0 := rfl
      rw [this, map_smul, hL, smul_zero]
    · rw [norm_mul, ha, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax α z hz
    · rw [norm_mul, ha, inv_mul_cancel₀ hpos.ne']
  choose bn hbn Hn hHn hLn hle hone using hbad
  have hbn0 : Tendsto bn atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => mem_closedBall_zero_iff.1 (hbn n)) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ)
  have hbδ : ∀ n, bn n ∈ closedBall (0 : P) δ := fun n =>
    closedBall_subset_closedBall (div_le_self hδ.le (by simp)) (hbn n)
  have hbig : ∀ n α, ∀ z ∈ ball (0 : ℂ) (5 / 8), ‖Hn n α z‖ ≤ C * 1 := fun n =>
    norm_le_mul_of_solves (by norm_num) (by norm_num) hcov hC (hbδ n) (hHn n) (hle n)
  obtain ⟨σ, G, hσ, hG, hlim⟩ := S.exists_limit (e := fun _ _ => 0) hbn0
    (r := 9 / 16) (ρ := 5 / 8) (by norm_num) (fun n => (hHn n).1) hbig fun k z hk hz hm => by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      have hev : ∀ᶠ n in atTop, (z, bn n) ∈ S.dom k ∧ S.map k (z, bn n) ∈ ball (0 : ℂ) (5 / 8) := by
        have ht : Tendsto (fun n => ((z, bn n) : ℂ × P)) atTop (𝓝 (z, 0)) :=
          tendsto_const_nhds.prodMk_nhds hbn0
        exact ht.eventually (((S.differentiableOn_map k).continuousOn.isOpen_inter_preimage
          (S.isOpen_dom k) isOpen_ball).mem_nhds ⟨hk, ball_subset_ball (by norm_num) hm⟩)
      filter_upwards [hev] with n hn
      rw [(hHn n).2 k z hn.1 (ball_subset_ball (by norm_num) hz) hn.2]
      ring
  have hcentre : L (fun α => G α 0) = 0 := by
    have ht : Tendsto (fun n => fun α => Hn (σ n) α 0) atTop (𝓝 fun α => G α 0) :=
      tendsto_pi_nhds.2 fun α => (hlim α).2.tendsto_at (mem_closedBall_self (by norm_num))
    exact tendsto_nhds_unique ((L.continuous_of_finiteDimensional.tendsto _).comp ht)
      (by simp [Function.comp_def, hLn])
  exact not_eventually_norm_one (r := 9 / 16) (by norm_num) (fun α => (hlim α).2)
    (h0 G hG hcentre) fun n => hone (σ n)

section Derivative

variable {b : P} {F : P → ι → ℂ → ℂ} {y₀ : Y}

/-- The right side of the relation differentiated in the direction `v` at `b`. -/
def derivRhs (S : GlueSystem ι P) (H : ι → ℂ → ℂ) (b v : P) (k : S.rel) (z : ℂ) : ℂ :=
  fderiv ℂ (fun b' => S.coef k (z, b') * H (S.tgt k) (S.map k (z, b'))) b v

omit [FiniteDimensional ℂ P] in
/-- The Lipschitz bound in the parameter at one parameter. -/
theorem exists_norm_sub_le [Finite ι] {δ : ℝ} (hdet : IsDetermined S L (5 / 8) b)
    (hb : b ∈ ball (0 : P) δ)
    (hF : ∀ b' ∈ closedBall (0 : P) δ, S.Solves 1 b' (F b') ∧ L (fun α => F b' α 0) = y₀)
    {C : ℝ} (hC : 0 ≤ C) (hcov : ∀ b ∈ closedBall (0 : P) δ,
      ∀ α, ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ∃ k, S.src k = α ∧ ∀ b' ∈ closedBall (0 : P) δ,
        (z, b') ∈ S.dom k ∧ S.map k (z, b') ∈ ball (0 : ℂ) (1 / 2) ∧ ‖S.coef k (z, b')‖ ≤ C ∧
        ‖S.map k (z, b') - S.map k (z, b)‖ ≤ C * ‖b' - b‖ ∧
        ‖S.coef k (z, b') - S.coef k (z, b)‖ ≤ C * ‖b' - b‖) :
    ∃ ε > (0 : ℝ), ∃ K, ∀ h : P, ‖h‖ < ε →
      ∀ α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖F (b + h) α z - F b α z‖ ≤ K * ‖h‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, 0, fun _ _ α => isEmptyElim α⟩
  have hbδ : b ∈ closedBall (0 : P) δ := ball_subset_closedBall hb
  obtain ⟨η, hη, hηδ⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds hb)
  have hadd : ∀ h : P, ‖h‖ < η → b + h ∈ closedBall (0 : P) δ := fun h hh =>
    ball_subset_closedBall (hηδ (by simpa [dist_eq_norm] using hh))
  -- bounds on the solution at `b`
  obtain ⟨α₀, z₀, -, hmax⟩ := exists_max_halfDiscs fun α => ((hF b hbδ).1.1 α).continuousOn.mono
    (closedBall_subset_ball (by norm_num))
  set M₀ := ‖F b α₀ z₀‖
  have hM₀ : ∀ α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖F b α z‖ ≤ C * M₀ :=
    norm_le_mul_of_solves (by norm_num) le_rfl hcov hC hbδ ((hF b hbδ).1.mono (by norm_num)) hmax
  set Λ := 2 * (C * M₀) / (3 / 4 - 1 / 2)
  have hΛ : 0 ≤ Λ := by positivity
  set K₀ := C * M₀ + C * (Λ * C)
  -- the difference quotient is bounded by its maximum on the half discs
  have hstep : ∀ h : P, ‖h‖ < η → ∀ M : ℝ,
      (∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖F (b + h) α z - F b α z‖ ≤ M * ‖h‖) →
      ∀ α, ∀ z ∈ ball (0 : ℂ) (3 / 4),
        ‖F (b + h) α z - F b α z‖ ≤ (C * M + K₀) * ‖h‖ := by
    intro h hh M hM α z hz
    obtain ⟨k, rfl, hk⟩ := hcov b hbδ α z (ball_subset_closedBall hz)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk _ (hadd h hh)
    obtain ⟨g1, g2, g3, -, -⟩ := hk b hbδ
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    rw [(hF _ (hadd h hh)).1.2 k z h1 hz1 (ball_subset_ball (by norm_num) h2),
      (hF b hbδ).1.2 k z g1 hz1 (ball_subset_ball (by norm_num) g2), add_zero, add_zero]
    rw [add_sub_cancel_left] at h4 h5
    set Hb := F b (S.tgt k)
    set x := S.map k (z, b + h)
    set x₀ := S.map k (z, b)
    have hsplit : S.coef k (z, b + h) * F (b + h) (S.tgt k) x - S.coef k (z, b) * Hb x₀ =
        S.coef k (z, b + h) * (F (b + h) (S.tgt k) x - Hb x) +
          ((S.coef k (z, b + h) - S.coef k (z, b)) * Hb x + S.coef k (z, b) * (Hb x - Hb x₀)) := by
      ring
    rw [hsplit, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul h3 (hM _ _ (ball_subset_closedBall h2)) (norm_nonneg _) hC
    · have hd : ‖Hb x - Hb x₀‖ ≤ Λ * ‖x - x₀‖ := by
        exact norm_sub_le_of_bounded (by norm_num)
          (((hF b hbδ).1.1 _).mono (ball_subset_ball (by norm_num))) (hM₀ _)
          (ball_subset_closedBall h2) (ball_subset_closedBall g2)
      rw [norm_mul, norm_mul]
      calc ‖S.coef k (z, b + h) - S.coef k (z, b)‖ * ‖Hb x‖ + ‖S.coef k (z, b)‖ * ‖Hb x - Hb x₀‖
          ≤ C * ‖h‖ * M₀ + C * (Λ * (C * ‖h‖)) := by
            refine add_le_add
              (mul_le_mul h5 (hmax _ _ (ball_subset_closedBall h2)) (norm_nonneg _) (by positivity))
              (mul_le_mul g3 (hd.trans ?_) (norm_nonneg _) hC)
            gcongr
        _ = K₀ * ‖h‖ := by simp only [K₀]; ring
  suffices ∃ ε > (0 : ℝ), ∃ M, ∀ h : P, ‖h‖ < ε →
      ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖F (b + h) α z - F b α z‖ ≤ M * ‖h‖ by
    obtain ⟨ε, hε, M, hM⟩ := this
    exact ⟨min ε η, lt_min hε hη, C * M + K₀, fun h hh =>
      hstep h (hh.trans_le (min_le_right _ _)) M (hM h (hh.trans_le (min_le_left _ _)))⟩
  by_contra hcon
  push Not at hcon
  have hbad : ∀ n : ℕ, ∃ h : P, ‖h‖ < η / (n + 1) ∧ ∃ M : ℝ, (n : ℝ) + 1 ≤ M ∧ h ≠ 0 ∧
      (∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), ‖F (b + h) α z - F b α z‖ ≤ M * ‖h‖) ∧
      ∃ α, ∃ z ∈ closedBall (0 : ℂ) (1 / 2), ‖F (b + h) α z - F b α z‖ = M * ‖h‖ := by
    intro n
    obtain ⟨h, hh, α, z, hz, hlt⟩ := hcon (η / (n + 1)) (by positivity) (n + 1)
    have hhη : ‖h‖ < η := hh.trans_le (div_le_self hη.le (by simp))
    have hne : h ≠ 0 := by
      rintro rfl
      simp at hlt
    obtain ⟨α₁, z₁, hz₁, hmax₁⟩ := exists_max_halfDiscs fun α =>
      ((((hF _ (hadd h hhη)).1.1 α).continuousOn.sub ((hF b hbδ).1.1 α).continuousOn)).mono
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
    have hn0 : (0 : ℝ) < ‖h‖ := norm_pos_iff.2 hne
    refine ⟨h, hh, ‖F (b + h) α₁ z₁ - F b α₁ z₁‖ / ‖h‖, ?_, hne, fun β w hw => ?_,
      α₁, z₁, hz₁, (div_mul_cancel₀ _ hn0.ne').symm⟩
    · rw [le_div_iff₀ hn0]
      exact hlt.le.trans (hmax₁ α z hz)
    · rw [div_mul_cancel₀ _ hn0.ne']
      exact hmax₁ β w hw
  choose hn hhn Mn hMn hne hle hone using hbad
  have hh0 : Tendsto hn atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hhn n).le) ?_
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η
  have hhη : ∀ n, ‖hn n‖ < η := fun n => (hhn n).trans_le (div_le_self hη.le (by simp))
  have hMpos : ∀ n, 0 < Mn n := fun n => lt_of_lt_of_le (by positivity) (hMn n)
  let D : ℕ → ι → ℂ → ℂ := fun n α z =>
    (((Mn n * ‖hn n‖)⁻¹ : ℝ) : ℂ) * (F (b + hn n) α z - F b α z)
  have hDd : ∀ n α, DifferentiableOn ℂ (D n α) (ball 0 (3 / 4)) := fun n α =>
    ((((hF _ (hadd _ (hhη n))).1.1 α).sub ((hF b hbδ).1.1 α)).const_mul _).mono
      (ball_subset_ball (by norm_num))
  have hscale : ∀ n, 0 < Mn n * ‖hn n‖ := fun n => mul_pos (hMpos n) (norm_pos_iff.2 (hne n))
  have hDnorm : ∀ n α z, ‖D n α z‖ = ‖F (b + hn n) α z - F b α z‖ / (Mn n * ‖hn n‖) := by
    intro n α z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hscale n).le),
      div_eq_inv_mul]
  have hDM : ∀ n α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖D n α z‖ ≤ C + K₀ := by
    intro n α z hz
    rw [hDnorm, div_le_iff₀ (hscale n)]
    refine (hstep _ (hhη n) (Mn n) (hle n) α z hz).trans ?_
    rw [add_mul, add_mul, mul_assoc]
    have h1 : ‖hn n‖ ≤ Mn n * ‖hn n‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_trans (by simp) (hMn n))
    have hK₀ : 0 ≤ K₀ := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 hK₀]
  obtain ⟨σ, G, hσ, hG, hlim⟩ := S.exists_limit (e := fun _ _ => 0)
    (bn := fun n => b + hn n) (by simpa using hh0.const_add b) (r := 5 / 8) (by norm_num) hDd hDM
    fun k z hk hz hm => by
      have ht : Tendsto (fun n => ((z, b + hn n) : ℂ × P)) atTop (𝓝 (z, b)) :=
        tendsto_const_nhds.prodMk_nhds (by simpa using hh0.const_add b)
      have hev := ht.eventually (((S.differentiableOn_map k).continuousOn.isOpen_inter_preimage
        (S.isOpen_dom k) isOpen_ball).mem_nhds ⟨hk, hm⟩)
      have hHb := ((hF b hbδ).1.1 (S.tgt k))
      let ψ : P → ℂ := fun b' => S.coef k (z, b') * F b (S.tgt k) (S.map k (z, b'))
      have hψ : DifferentiableAt ℂ ψ b := by
        have hp : DifferentiableAt ℂ (fun b' : P => ((z, b') : ℂ × P)) b := by fun_prop
        exact ((((S.differentiableOn_coef k) _ hk).differentiableAt
          ((S.isOpen_dom k).mem_nhds hk)).comp b hp).mul
          ((((hHb _ (ball_subset_ball (by norm_num) hm)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hm)))).comp b
            ((((S.differentiableOn_map k) _ hk).differentiableAt
              ((S.isOpen_dom k).mem_nhds hk)).comp b hp))
      have hO : (fun n => ψ (b + hn n) - ψ b) =O[atTop] fun n => hn n := by
        have h := hψ.isBigO_sub.comp_tendsto
          (show Tendsto (fun n => b + hn n) atTop (𝓝 b) by simpa using hh0.const_add b)
        simpa [Function.comp_def] using h
      have hlimψ : Tendsto (fun n => (((Mn n * ‖hn n‖)⁻¹ : ℝ) : ℂ) * (ψ (b + hn n) - ψ b))
          atTop (𝓝 0) := by
        obtain ⟨c, hc⟩ := hO.bound
        refine squeeze_zero_norm' (a := fun n : ℕ => c * (1 / (n + 1 : ℝ))) ?_
          (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
        filter_upwards [hc] with n hn'
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hscale n).le)]
        have hpos := norm_pos_iff.2 (hne n)
        have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn') hpos
        calc (Mn n * ‖hn n‖)⁻¹ * ‖ψ (b + hn n) - ψ b‖ ≤ (Mn n * ‖hn n‖)⁻¹ * (c * ‖hn n‖) := by
              gcongr; exact inv_nonneg.2 (hscale n).le
          _ = c * (1 / Mn n) := by field_simp
          _ ≤ c * (1 / (n + 1 : ℝ)) := by gcongr; exact hMn n
      refine hlimψ.congr' ?_
      filter_upwards [hev] with n hn'
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
      simp only [D, ψ]
      rw [(hF _ (hadd _ (hhη n))).1.2 k z hn'.1 hz1 (ball_subset_ball (by norm_num) hn'.2),
        (hF b hbδ).1.2 k z hk hz1 (ball_subset_ball (by norm_num) hm)]
      ring
  have hcentre : L (fun α => G α 0) = 0 := by
    have ht : Tendsto (fun n => fun α => D (σ n) α 0) atTop (𝓝 fun α => G α 0) :=
      tendsto_pi_nhds.2 fun α => (hlim α).2.tendsto_at (mem_closedBall_self (by norm_num))
    refine tendsto_nhds_unique ((L.continuous_of_finiteDimensional.tendsto _).comp ht) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    have : (fun α => D (σ n) α 0) = (((Mn (σ n) * ‖hn (σ n)‖)⁻¹ : ℝ) : ℂ) •
        ((fun α => F (b + hn (σ n)) α 0) - fun α => F b α 0) := rfl
    rw [Function.comp_apply, this, map_smul, map_sub, (hF _ (hadd _ (hhη _))).2, (hF b hbδ).2,
      sub_self, smul_zero]
  refine not_eventually_norm_one (r := 5 / 8) (by norm_num) (fun α => (hlim α).2)
    (hdet G hG hcentre) fun n => ?_
  obtain ⟨α, z, hz, h1⟩ := hone (σ n)
  exact ⟨α, z, hz, by rw [hDnorm, h1, div_self (hscale _).ne']⟩

omit [FiniteDimensional ℂ P] in
/-- A product with a composite is differentiable in the parameter. -/
theorem differentiableAt_relation {H : ι → ℂ → ℂ} {k : S.rel} {z : ℂ} {ρ : ℝ}
    (hk : (z, b) ∈ S.dom k) (hm : S.map k (z, b) ∈ ball (0 : ℂ) ρ)
    (hH : DifferentiableOn ℂ (H (S.tgt k)) (ball 0 ρ)) :
    DifferentiableAt ℂ (fun b' => S.coef k (z, b') * H (S.tgt k) (S.map k (z, b'))) b := by
  have hp : DifferentiableAt ℂ (fun b' : P => ((z, b') : ℂ × P)) b := by fun_prop
  exact ((((S.differentiableOn_coef k) _ hk).differentiableAt
    ((S.isOpen_dom k).mem_nhds hk)).comp b hp).mul
    (((hH _ hm).differentiableAt (isOpen_ball.mem_nhds hm)).comp b
      ((((S.differentiableOn_map k) _ hk).differentiableAt
        ((S.isOpen_dom k).mem_nhds hk)).comp b hp))

omit [FiniteDimensional ℂ P] in
/-- Difference quotients along a direction tend, along a subsequence, to solutions of the
differentiated relations. -/
theorem exists_holds_derivRhs [Finite ι] {δ ε K : ℝ} (hb : b ∈ ball (0 : P) δ)
    (hF : ∀ b' ∈ closedBall (0 : P) δ, S.Solves 1 b' (F b') ∧ L (fun α => F b' α 0) = y₀)
    (hε : 0 < ε) (hlip : ∀ h : P, ‖h‖ < ε →
      ∀ α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖F (b + h) α z - F b α z‖ ≤ K * ‖h‖)
    {t : ℕ → ℝ} {hn : ℕ → P} {v : P} (h0 : Tendsto hn atTop (𝓝 0))
    (hv : Tendsto (fun n => ((t n)⁻¹ : ℂ) • hn n) atTop (𝓝 v)) :
    ∃ (σ : ℕ → ℕ) (G : ι → ℂ → ℂ), StrictMono σ ∧
      S.Holds (5 / 8) b G (derivRhs S (F b) b v) ∧ L (fun α => G α 0) = 0 ∧
      ∀ α, ContinuousOn (G α) (closedBall 0 (5 / 8)) ∧
        TendstoUniformlyOn
          (fun n z => ((t (σ n))⁻¹ : ℂ) * (F (b + hn (σ n)) α z - F b α z)) (G α) atTop
          (closedBall 0 (5 / 8)) := by
  have hbδ : b ∈ closedBall (0 : P) δ := ball_subset_closedBall hb
  obtain ⟨η, hη, hηδ⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds hb)
  obtain ⟨R, hR⟩ : ∃ R, ∀ n, ‖((t n)⁻¹ : ℂ) • hn n‖ ≤ R := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hv).exists_norm_le
    exact ⟨R, fun n => hR _ (mem_range_self n)⟩
  -- only the late terms are small enough
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h0.norm.eventually (gt_mem_nhds (show ‖(0 : P)‖ < min ε η by simpa using lt_min hε hη)))
  have hs : ∀ n, ‖hn (n + N)‖ < ε ∧ b + hn (n + N) ∈ closedBall (0 : P) δ := fun n =>
    have h := hN (n + N) (Nat.le_add_left N n)
    ⟨h.trans_le (min_le_left _ _), ball_subset_closedBall
      (hηδ (by simpa [dist_eq_norm] using h.trans_le (min_le_right _ _)))⟩
  let D : ℕ → ι → ℂ → ℂ := fun n α z =>
    ((t (n + N))⁻¹ : ℂ) * (F (b + hn (n + N)) α z - F b α z)
  have hDd : ∀ n α, DifferentiableOn ℂ (D n α) (ball 0 (3 / 4)) := fun n α =>
    ((((hF _ (hs n).2).1.1 α).sub ((hF b hbδ).1.1 α)).const_mul _).mono
      (ball_subset_ball (by norm_num))
  have hDM : ∀ n α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖D n α z‖ ≤ |K| * R := by
    intro n α z hz
    calc ‖D n α z‖ ≤ ‖((t (n + N))⁻¹ : ℂ)‖ * (|K| * ‖hn (n + N)‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hlip _ (hs n).1 α z hz).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))) (norm_nonneg _)
      _ = |K| * ‖((t (n + N))⁻¹ : ℂ) • hn (n + N)‖ := by rw [norm_smul]; ring
      _ ≤ |K| * R := by gcongr; exact hR _
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hbn : Tendsto (fun n => b + hn (n + N)) atTop (𝓝 b) := by
    simpa using (h0.comp hshift).const_add b
  obtain ⟨σ, G, hσ, hG, hlim⟩ := S.exists_limit (e := derivRhs S (F b) b v) hbn (r := 5 / 8)
    (by norm_num) hDd hDM fun k z hk hz hm => by
      have hψ := (differentiableAt_relation hk hm
        (((hF b hbδ).1.1 (S.tgt k)).mono (ball_subset_ball (by norm_num)))).hasFDerivAt
      refine (hψ.hasFDerivWithinAt.lim (s := univ) (c := fun n => ((t (n + N))⁻¹ : ℂ))
        (d := fun n => hn (n + N)) (h0.comp hshift) (Eventually.of_forall fun _ => mem_univ _)
        (hv.comp hshift)).congr' ?_
      have htd : Tendsto (fun n => ((z, b + hn (n + N)) : ℂ × P)) atTop (𝓝 (z, b)) :=
        tendsto_const_nhds.prodMk_nhds hbn
      filter_upwards [htd.eventually
        (((S.differentiableOn_map k).continuousOn.isOpen_inter_preimage
          (S.isOpen_dom k) isOpen_ball).mem_nhds ⟨hk, hm⟩)] with n hn'
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
      simp only [D, smul_eq_mul]
      rw [(hF _ (hs n).2).1.2 k z hn'.1 hz1 (ball_subset_ball (by norm_num) hn'.2),
        (hF b hbδ).1.2 k z hk hz1 (ball_subset_ball (by norm_num) hm)]
      ring
  refine ⟨fun n => σ n + N, G, fun m n h => Nat.add_lt_add_right (hσ h) N, hG, ?_,
    fun α => hlim α⟩
  have htt : Tendsto (fun n => fun α => D (σ n) α 0) atTop (𝓝 fun α => G α 0) :=
    tendsto_pi_nhds.2 fun α => (hlim α).2.tendsto_at (mem_closedBall_self (by norm_num))
  refine tendsto_nhds_unique ((L.continuous_of_finiteDimensional.tendsto _).comp htt) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have : (fun α => D (σ n) α 0) = ((t (σ n + N))⁻¹ : ℂ) •
      ((fun α => F (b + hn (σ n + N)) α 0) - fun α => F b α 0) := rfl
  rw [Function.comp_apply, this, map_smul, map_sub, (hF _ (hs _).2).2, (hF b hbδ).2, sub_self,
    smul_zero]

/-- The normalised solutions are jointly complex differentiable at a determined parameter. -/
theorem differentiableAt_solution [Finite ι] {δ ε K : ℝ} (hdet : IsDetermined S L (5 / 8) b)
    (hb : b ∈ ball (0 : P) δ)
    (hF : ∀ b' ∈ closedBall (0 : P) δ, S.Solves 1 b' (F b') ∧ L (fun α => F b' α 0) = y₀)
    (hε : 0 < ε) (hlip : ∀ h : P, ‖h‖ < ε →
      ∀ α, ∀ z ∈ ball (0 : ℂ) (3 / 4), ‖F (b + h) α z - F b α z‖ ≤ K * ‖h‖)
    (α : ι) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 2)) :
    DifferentiableAt ℂ (fun p : ℂ × P => F p.2 α p.1) (z, b) := by
  have hproper := FiniteDimensional.proper ℂ P
  have hbδ : b ∈ closedBall (0 : P) δ := ball_subset_closedBall hb
  set e := derivRhs S (F b) b
  have hex : ∀ v : P, ∃ G, S.Holds (5 / 8) b G (e v) ∧ L (fun α => G α 0) = 0 := fun v => by
    obtain ⟨-, G, -, hG, hL, -⟩ := exists_holds_derivRhs hb hF hε hlip
      (t := fun n => 1 / ((n : ℝ) + 1)) (hn := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • v) (v := v)
      (by simpa using ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).smul_const v)
      (tendsto_const_nhds.congr fun n => by
        rw [smul_smul, inv_mul_cancel₀, one_smul]
        exact Complex.ofReal_ne_zero.2 (by positivity))
    exact ⟨G, hG, hL⟩
  choose G hG hGL using hex
  have huniq : ∀ {H : ι → ℂ → ℂ} {v : P}, S.Holds (5 / 8) b H (e v) → L (fun α => H α 0) = 0 →
      ∀ w ∈ closedBall (0 : ℂ) (1 / 2), H α w = G v α w := fun {H v} hH hL w hw => by
    refine sub_eq_zero.1 (hdet _ (hH.solves_sub (hG v)) ?_ α w hw)
    rw [show (fun α => H α 0 - G v α 0) = (fun α => H α 0) - fun α => G v α 0 from rfl,
      map_sub, hL, hGL, sub_zero]
  have hzc : z ∈ closedBall (0 : ℂ) (1 / 2) := ball_subset_closedBall hz
  let Λl : P →ₗ[ℂ] ℂ :=
    { toFun := fun v => G v α z
      map_add' := fun v w => by
        refine (huniq (H := fun β u => G v β u + G w β u) ?_ ?_ z hzc).symm
        · convert (hG v).add (hG w) using 1
          funext k u
          simp [e, derivRhs, map_add]
        · rw [show (fun β => G v β 0 + G w β 0) = (fun β => G v β 0) + fun β => G w β 0 from rfl,
            map_add, hGL, hGL, add_zero]
      map_smul' := fun a v => by
        refine (huniq (H := fun β u => a * G v β u) ?_ ?_ z hzc).symm
        · convert (hG v).const_mul a using 1
          funext k u
          simp [e, derivRhs, map_smul]
        · rw [show (fun β => a * G v β 0) = a • fun β => G v β 0 from rfl, map_smul, hGL,
            smul_zero] }
  set Λ : P →L[ℂ] ℂ := LinearMap.toContinuousLinearMap Λl
  have hsec : DifferentiableAt ℂ (F b α) z :=
    ((hF b hbδ).1.1 α z (ball_subset_ball (by norm_num) hz)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz))
  have hrest : (fun d : ℂ × P => F (b + d.2) α (z + d.1) - F b α (z + d.1) - Λ d.2)
      =o[𝓝 0] fun d => d := by
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    by_contra hcon
    rw [not_eventually] at hcon
    have hseq : ∀ n : ℕ, ∃ d : ℂ × P, ‖d‖ < 1 / (n + 1 : ℝ) ∧
        c * ‖d‖ < ‖F (b + d.2) α (z + d.1) - F b α (z + d.1) - Λ d.2‖ := fun n => by
      obtain ⟨d, hd1, hd2⟩ := (hcon.and_eventually
        (ball_mem_nhds (0 : ℂ × P) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))).exists
      exact ⟨d, by simpa [dist_eq_norm] using hd2, not_le.1 hd1⟩
    choose d hdn hdc using hseq
    have hd0 : Tendsto d atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hdn n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hne : ∀ n, (d n).2 ≠ 0 := fun n h => by
      have := hdc n
      rw [h, add_zero, sub_self, map_zero, sub_zero, norm_zero] at this
      nlinarith [norm_nonneg (d n)]
    have hnp : ∀ n, 0 < ‖(d n).2‖ := fun n => norm_pos_iff.2 (hne n)
    obtain ⟨v, -, τ, hτ, hv⟩ := (isCompact_closedBall (0 : P) 1).tendsto_subseq
      (x := fun n => ((‖(d n).2‖)⁻¹ : ℂ) • (d n).2) fun n => by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hnp n).ne']
    have hd0' : Tendsto (fun n => d (τ n)) atTop (𝓝 0) := hd0.comp hτ.tendsto_atTop
    obtain ⟨σ, H, hσ, hH, hHL, hlim⟩ := exists_holds_derivRhs hb hF hε hlip
      (t := fun n => ‖(d (τ n)).2‖) (hn := fun n => (d (τ n)).2)
      (by simpa using hd0'.snd_nhds) hv
    have hzt : Tendsto (fun n => z + (d (τ (σ n))).1) atTop (𝓝[closedBall 0 (5 / 8)] z) := by
      have h : Tendsto (fun n => z + (d (τ (σ n))).1) atTop (𝓝 z) := by
        simpa using ((hd0'.comp hσ.tendsto_atTop).fst_nhds).const_add z
      exact tendsto_nhdsWithin_iff.2 ⟨h, (h.eventually (isOpen_ball.mem_nhds
        (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8) hz))).mono fun n hn =>
          ball_subset_closedBall hn⟩
    have h1 := (hlim α).2.tendsto_comp ((hlim α).1 z (closedBall_subset_closedBall
      (by norm_num) hzc)) hzt
    have h2 : Tendsto (fun n => Λ (((‖(d (τ (σ n))).2‖)⁻¹ : ℂ) • (d (τ (σ n))).2)) atTop
        (𝓝 (Λ v)) := (Λ.continuous.tendsto v).comp (hv.comp hσ.tendsto_atTop)
    have h3 := h1.sub h2
    rw [huniq hH hHL z hzc, show G v α z = Λ v from rfl, sub_self] at h3
    obtain ⟨n, hn⟩ := (h3.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < c by simpa))).exists
    rw [map_smul, smul_eq_mul, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_lt_iff₀ (hnp _)] at hn
    have := hdc (τ (σ n))
    nlinarith [norm_snd_le (d (τ (σ n)))]
  refine HasFDerivAt.differentiableAt (f' := (fderiv ℂ (F b α) z).comp
    (ContinuousLinearMap.fst ℂ ℂ P) + Λ.comp (ContinuousLinearMap.snd ℂ ℂ P)) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hfst := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hsec.hasFDerivAt).comp_tendsto
    (show Tendsto (Prod.fst : ℂ × P → ℂ) (𝓝 0) (𝓝 0) from continuous_fst.tendsto' _ _ rfl)
  have hfst' : (fun d : ℂ × P => F b α (z + d.1) - F b α z - fderiv ℂ (F b α) z d.1)
      =o[𝓝 0] fun d => d :=
    hfst.trans_isBigO (Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun d => norm_fst_le d))
  refine (hrest.add hfst').congr_left fun d => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.snd_add]
  ring

end Derivative

/-- **Normalised solutions depend holomorphically on the parameter.** -/
theorem exists_differentiableOn [Finite ι] (hdet : IsDetermined S L (9 / 16) 0) {y₀ : Y}
    (hex : ∀ᶠ b in 𝓝 (0 : P), ∃ H, S.Solves 1 b H ∧ L (fun α => H α 0) = y₀) :
    ∃ δ > (0 : ℝ), ∃ F : P → ι → ℂ → ℂ,
      (∀ b ∈ ball (0 : P) δ, S.Solves 1 b (F b) ∧ L (fun α => F b α 0) = y₀) ∧
      (∀ b ∈ ball (0 : P) δ, ∀ H, S.Solves 1 b H → L (fun α => H α 0) = y₀ →
        ∀ α, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), H α z = F b α z) ∧
      ∀ α, DifferentiableOn ℂ (fun p : ℂ × P => F p.2 α p.1)
        (ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : P) δ) := by
  obtain ⟨δ₁, hδ₁, hdet'⟩ := exists_forall_isDetermined hdet
  obtain ⟨δ₂, hδ₂, C, hC, hcov⟩ := S.exists_cover
  obtain ⟨δ₃, hδ₃, hex'⟩ := nhds_basis_closedBall.mem_iff.1 hex
  choose! F hF using fun b (hb : b ∈ closedBall (0 : P) δ₃) => hex' hb
  set δ := min δ₁ (min δ₂ δ₃)
  have h1 : closedBall (0 : P) δ ⊆ closedBall 0 δ₁ := closedBall_subset_closedBall (min_le_left _ _)
  have h2 : closedBall (0 : P) δ ⊆ closedBall 0 δ₂ :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : closedBall (0 : P) δ ⊆ closedBall 0 δ₃ :=
    closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), F, fun b hb => hF b (h3 (ball_subset_closedBall hb)),
    fun b hb H hH hL α z hz => ?_, fun α p hp => ?_⟩
  · have hb' := ball_subset_closedBall hb
    refine sub_eq_zero.1 (hdet' b (h1 hb') _
      ((hH.solves_sub (hF b (h3 hb')).1).mono (by norm_num)) ?_ α z hz)
    rw [show (fun α => H α 0 - F b α 0) = (fun α => H α 0) - fun α => F b α 0 from rfl,
      map_sub, hL, (hF b (h3 hb')).2, sub_self]
  · obtain ⟨z, b⟩ := p
    obtain ⟨hz, hb⟩ := hp
    obtain ⟨ε, hε, K, hK⟩ := exists_norm_sub_le (hdet' b (h1 (ball_subset_closedBall hb))) hb
      (fun b' hb' => hF b' (h3 hb')) hC fun b' hb' α z hz => by
        obtain ⟨k, hk, hkb⟩ := hcov b' (h2 hb') α z hz
        exact ⟨k, hk, fun b'' hb'' => hkb b'' (h2 hb'')⟩
    exact (differentiableAt_solution (hdet' b (h1 (ball_subset_closedBall hb))) hb
      (fun b' hb' => hF b' (h3 hb')) hε hK α hz).differentiableWithinAt

end StableMappingClass.Moduli.GlueSystem
