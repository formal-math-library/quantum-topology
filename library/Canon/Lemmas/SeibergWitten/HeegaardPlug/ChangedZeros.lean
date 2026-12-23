/-
Functions that increase along an exact field, changed near its flat zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SaddleFunction

/-!
# Functions changed near flat zeros

Near the flat zeros of an exact field a function that increases along the field may be replaced by
any other one, up to a constant and a small factor.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.dirDeriv_field`: derivatives along the field.
* `SeibergWitten.HeegaardPlug.ExactField.exists_eq_add_near_zeros`: the new functions.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The field in the coordinates of a flat zero. -/
theorem ExactField.IsFlatZero.mfderiv_field {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) (hρ : ρ ≠ 0) {p : ℂ × ℝ}
    (hp : p ∈ f.source) : F.vector (F.field (f p)) (f p) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p ((σ / (2 * ρ)) • ((p.1, -2 * p.2) : ℂ × ℝ)) := by
  have h : σ / 2 = ρ * (σ / (2 * ρ)) := by field_simp
  rw [hf.mfderiv_apply p hp, hf.field_apply p hp, h]
  generalize σ / (2 * ρ) = s
  refine congrArg (F.vector · (f p)) (funext fun k => ?_)
  fin_cases k <;> simp [mul_assoc]

/-- The derivative along the field in the coordinates of a flat zero. -/
theorem ExactField.IsFlatZero.dirDeriv_field {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) (hρ : ρ ≠ 0) {p : ℂ × ℝ}
    (hp : p ∈ f.source) {φ : M → ℝ} (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) φ (f p)) :
    F.dirDeriv φ (f p) (F.field (f p)) =
      σ / (2 * ρ) * fderiv ℝ (φ ∘ f) p (p.1, -2 * p.2) := by
  have h := mfderiv_comp p hφ (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp)
  rw [mfderiv_eq_fderiv] at h
  rw [dirDeriv, hf.mfderiv_field hρ hp, h]
  exact map_smul (((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (f p)).comp (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p)) :
    ℂ × ℝ →L[ℝ] ℝ) _ _

/-- The distance from the centre in other units. -/
private theorem norm_sq_smul (s : ℝ) (p : ℂ × ℝ) :
    ‖(s • p).1‖ ^ 2 + (s • p).2 ^ 2 = s ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_eq_mul]
  ring

/-- The derivative along a linear field in other units. -/
private theorem fderiv_comp_smul {τ : ℂ × ℝ → ℝ} {s : ℝ} {p : ℂ × ℝ}
    (h : DifferentiableAt ℝ τ (s • p)) (c : ℝ) :
    fderiv ℝ (fun p => c * τ (s • p)) p (p.1, -2 * p.2) =
      c * fderiv ℝ τ (s • p) ((s • p).1, -2 * (s • p).2) := by
  have h1 := ((h.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul s)).const_mul c).fderiv
  refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (p.1, -2 * p.2)) h1).trans ?_
  exact congrArg (c * fderiv ℝ τ (s • p) ·) (Prod.ext rfl (mul_left_comm _ _ _))

/-- A function that increases along a linear field, changed in a small ball about its zero. -/
private theorem exists_add_near_saddle {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR1 : R ≤ 1)
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (hτ0 : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 →
      0 < σ * fderiv ℝ τ p (p.1, -2 * p.2)) :
    ∃ K > 0, ∃ r > 0, ∀ k, 0 < k → k ≤ K → ∀ h : ℂ × ℝ → ℝ, ContDiff ℝ ∞ h → (∀ p, |h p| ≤ 1) →
      (∀ p : ℂ × ℝ, p ≠ 0 → 0 < fderiv ℝ h p (p.1, -2 * p.2)) → ∃ φ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
        (∀ p ∉ closedBall (0 : ℂ × ℝ) R, φ p = 0) ∧
        (∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 → p ≠ 0 →
          0 < σ * fderiv ℝ (fun p => τ p + φ p) p (p.1, -2 * p.2)) ∧
        ∀ p ∈ closedBall (0 : ℂ × ℝ) r, τ p + φ p = τ 0 + σ * k * h p := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hU : IsOpen {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hs {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) : ‖(R • p).1‖ ^ 2 + (R • p).2 ^ 2 < 1 := by
    rw [norm_sq_smul]
    exact (mul_le_of_le_one_left (by positivity) hR2).trans_lt hp
  have hs' {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < R ^ 2) :
      ‖(R⁻¹ • p).1‖ ^ 2 + (R⁻¹ • p).2 ^ 2 < 1 := by
    rwa [norm_sq_smul, inv_pow, inv_mul_lt_one₀ (by positivity)]
  have hτd {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) : ContDiffAt ℝ ∞ τ p :=
    hτ.contDiffAt (hU.mem_nhds hp)
  obtain ⟨K, hK, r, hr, H⟩ := exists_eq_add_near_saddle (τ := fun p => σ * τ (R • p))
    (contDiffOn_const.mul (hτ.comp (by fun_prop) fun p hp => hs hp)) fun p hp hp0 => by
      rw [fderiv_comp_smul ((hτd (hs hp)).differentiableAt (by simp))]
      exact hτ0 _ (hs hp) (smul_ne_zero hR.ne' hp0)
  refine ⟨K, hK, R * min r 1 / 2, by positivity, fun k hk hkK h hh hh1 hh0 => ?_⟩
  have hk1 (p : ℂ × ℝ) : |k * h (R • p)| ≤ K := by
    rw [abs_mul, abs_of_pos hk]
    exact (mul_le_of_le_one_right hk.le (hh1 _)).trans hkK
  have hk2 (p : ℂ × ℝ) (hp0 : p ≠ 0) :
      0 < fderiv ℝ (fun p => k * h (R • p)) p (p.1, -2 * p.2) := by
    rw [fderiv_comp_smul (hh.differentiable (by simp) _)]
    exact mul_pos hk (hh0 _ (smul_ne_zero hR.ne' hp0))
  obtain ⟨τ', h1, h2, h3, h4⟩ := H _ (by fun_prop) (fun p _ => hk1 p) fun p _ => hk2 p
  have h5 (p : ℂ × ℝ) (hp : R ^ 2 / 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2) : σ * τ' (R⁻¹ • p) - τ p = 0 := by
    rw [h3, smul_inv_smul₀ hR.ne', ← mul_assoc, hσ2, one_mul, sub_self]
    rw [norm_sq_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  have h6 {p : ℂ × ℝ} (hp : R ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2) :
      (fun p => σ * τ' (R⁻¹ • p) - τ p) =ᶠ[𝓝 p] fun _ => 0 := by
    have h7 : IsOpen {p : ℂ × ℝ | R ^ 2 / 2 < ‖p.1‖ ^ 2 + p.2 ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h7.mem_nhds (show R ^ 2 / 2 < ‖p.1‖ ^ 2 + p.2 ^ 2 by linarith [pow_pos hR 2])]
      with q hq using h5 q hq.le
  refine ⟨fun p => σ * τ' (R⁻¹ • p) - τ p, contDiff_iff_contDiffAt.2 fun p => ?_, fun p hp => ?_,
    fun p hp hp0 => ?_, fun p hp => ?_⟩
  · rcases lt_or_ge (‖p.1‖ ^ 2 + p.2 ^ 2) (R ^ 2) with hp | hp
    · have h7 := h1.contDiffAt (hU.mem_nhds (hs' hp))
      exact (contDiffAt_const.mul (h7.comp p (by fun_prop))).sub (hτd (hp.trans_le hR2))
    · exact contDiffAt_const.congr_of_eventuallyEq (h6 hp)
  · refine h5 p ?_
    rw [mem_closedBall_zero_iff, not_le] at hp
    have h7 : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
      rcases max_choice ‖p.1‖ ‖p.2‖ with h8 | h8 <;> rw [Prod.norm_def, h8]
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [pow_le_pow_left₀ hR.le hp.le 2]
  · rcases lt_or_ge (‖p.1‖ ^ 2 + p.2 ^ 2) (R ^ 2) with hp' | hp'
    · simp only [add_sub_cancel]
      rw [fderiv_comp_smul ((h1.contDiffAt (hU.mem_nhds (hs' hp'))).differentiableAt (by simp)),
        ← mul_assoc, hσ2, one_mul]
      exact h2 _ (hs' hp') (smul_ne_zero (inv_ne_zero hR.ne') hp0)
    · have h7 : (fun p => τ p + (σ * τ' (R⁻¹ • p) - τ p)) =ᶠ[𝓝 p] τ :=
        (h6 hp').mono fun q hq => (congrArg (τ q + ·) hq).trans (add_zero _)
      rw [h7.fderiv_eq]
      exact hτ0 p hp hp0
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hp
    have h7 : ‖(R⁻¹ • p).1‖ ^ 2 + (R⁻¹ • p).2 ^ 2 ≤ r := by
      have h8 := pow_le_pow_left₀ (norm_nonneg _) hp.1 2
      have h9 := pow_le_pow_left₀ (abs_nonneg _) hp.2 2
      rw [sq_abs] at h9
      have h10 : min r 1 ^ 2 ≤ min r 1 :=
        pow_le_of_le_one (by positivity) (min_le_right r 1) two_ne_zero
      have h11 : 0 < min r 1 := by positivity
      rw [norm_sq_smul, inv_pow, inv_mul_le_iff₀ (by positivity)]
      calc ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ R ^ 2 * (min r 1 ^ 2 / 2) := by linarith
        _ ≤ R ^ 2 * r := by
          gcongr
          linarith [min_le_left r 1]
    rw [add_sub_cancel, h4 _ h7, smul_zero, smul_inv_smul₀ hR.ne']
    linear_combination τ 0 * hσ2

/-- A function that increases along the field in the flat balls about its zeros is changed near the
zeros, so that it becomes a given one there. -/
theorem ExactField.exists_eq_add_near_zeros [T2Space M] {F : ExactField o} {J : Type*} [Finite J]
    {σ : J → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {ρ : ℝ} (hρ : 0 < ρ)
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j))
    (hd : Pairwise fun i j => Disjoint (f i).target (f j).target) {A : Set M}
    (hA : ∀ j, A ∈ 𝓝 (f j 0)) {θ : M → ℝ} {τ : J → ℂ × ℝ → ℝ}
    (hτ : ∀ j, ContDiffOn ℝ ∞ (τ j) (f j).source)
    (hτ0 : ∀ j, ∀ p ∈ (f j).source, p ≠ 0 → 0 < σ j * fderiv ℝ (τ j) p (p.1, -2 * p.2))
    (hθ : ∀ j, ∀ p ∈ (f j).source,
      θ (f j p) = σ j / (2 * ρ) * fderiv ℝ (τ j) p (p.1, -2 * p.2)) :
    ∃ K > 0, ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ h : J → ℂ × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) →
      (∀ j p, |h j p| ≤ 1) →
      (∀ j, ∀ p : ℂ × ℝ, p ≠ 0 → 0 < fderiv ℝ (h j) p (p.1, -2 * p.2)) →
      ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x ∉ A, u x = 0) ∧
        (∀ x, 0 < θ x → 0 < θ x + F.dirDeriv u x (F.field x)) ∧
        ∀ j, ∀ p ∈ closedBall (0 : ℂ × ℝ) r, τ j p + u (f j p) = τ j 0 + σ j * K * h j p := by
  cases nonempty_fintype J
  have hs (j) : (0 : ℂ × ℝ) ∈ (f j).source := by simp [(hf j).source_eq]
  -- the balls
  have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ j, closedBall 0 R ⊆ f j ⁻¹' A :=
    eventually_all.2 fun j => nhdsWithin_le_nhds
      (eventually_closedBall_subset ((f j).continuousAt (hs j) (hA j)))
  obtain ⟨R, hRA, hR, hR1⟩ := (h1.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hRs (j) : closedBall 0 R ⊆ (f j).source :=
    (closedBall_subset_closedBall hR1).trans (hf j).closedBall_subset
  have hS (j) (p : ℂ × ℝ) : p ∈ (f j).source ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := by
    rw [(hf j).source_eq, mem_ofPred_eq]
  choose K hK r hr H using fun j => exists_add_near_saddle (hσ j) hR (by linarith)
    ((hf j).source_eq ▸ hτ j) fun p hp => hτ0 j p ((hS j p).2 hp)
  obtain ⟨k, hkK, hk⟩ := ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hK j)).and
    self_mem_nhdsWithin).exists
  obtain ⟨r₀, hr₀, hr₁⟩ := ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hr j)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨k, hk, r₀, hr₁, fun h hh hh1 hh0 => ?_⟩
  choose φ h2 h3 h4 h5 using fun j => H j k hk (hkK j).2 (h j) (hh j) (hh1 j) (hh0 j)
  -- their sum
  set u : M → ℝ := fun x => ∑ j, (f j).target.indicator (φ j ∘ (f j).symm) x
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_finsetSum fun j _ =>
    contMDiff_indicator (isCompact_closedBall 0 R) (hRs j) (h3 j) (hf j).isSmoothChart (h2 j)
  have h6 (j) (p) (hp : p ∈ (f j).source) : u (f j p) = φ j p := by
    refine (Finset.sum_eq_single j (fun i _ hi => indicator_of_notMem ?_ _) (by simp)).trans ?_
    · exact (hd hi).notMem_of_mem_right ((f j).map_source hp)
    · rw [indicator_of_mem ((f j).map_source hp), Function.comp_apply, (f j).left_inv hp]
  have h7 (x) (hx : ∀ j, x ∉ f j '' closedBall 0 R) : u =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_all.2 fun j => indicator_eventuallyEq (isCompact_closedBall 0 R)
      (hRs j) (h3 j) (hx j)] with y hy
    exact Finset.sum_eq_zero fun j _ => hy j
  refine ⟨u, hu, fun x hx => (h7 x fun j hj => ?_).eq_of_nhds, fun x hx => ?_, fun j p hp => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hj
    exact hx (hRA j hp)
  · by_cases h8 : ∃ j, x ∈ f j '' closedBall 0 R
    · obtain ⟨j, p, hp, rfl⟩ := h8
      have hp := hRs j hp
      have hp0 : p ≠ 0 := by
        rintro rfl
        rw [hθ j _ hp, Prod.fst_zero, Prod.snd_zero, mul_zero, Prod.mk_zero_zero, map_zero,
          mul_zero] at hx
        exact hx.false
      have h9 : u ∘ f j =ᶠ[𝓝 p] φ j := by
        filter_upwards [(f j).open_source.mem_nhds hp] with q hq using h6 j q hq
      have h10 := h4 j p ((hS j p).1 hp) hp0
      rw [fderiv_fun_add ((hτ j).differentiableOn (by simp) |>.differentiableAt
        ((f j).open_source.mem_nhds hp)) ((h2 j).differentiable (by simp) p)] at h10
      rw [(hf j).dirDeriv_field hρ.ne' hp (hu.mdifferentiableAt (by simp)), hθ j p hp,
        h9.fderiv_eq, ← mul_add, div_mul_eq_mul_div]
      exact div_pos h10 (by positivity)
    · have h9 : F.dirDeriv u x (F.field x) = 0 := by
        rw [dirDeriv, (h7 x fun j hj => h8 ⟨j, hj⟩).mfderiv_eq]
        exact F.dirDeriv_zero x _
      rwa [h9, add_zero]
  · rw [h6 j p ((hf j).closedBall_subset (closedBall_subset_closedBall hr₁.2.le hp))]
    exact h5 j p (closedBall_subset_closedBall (hr₀ j).2 hp)

end SeibergWitten.HeegaardPlug
