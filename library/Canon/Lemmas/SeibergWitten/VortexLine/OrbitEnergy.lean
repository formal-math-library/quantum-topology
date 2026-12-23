/-
The energy of a solution is the action of its orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.EnergyComparison
import Canon.Lemmas.SeibergWitten.LargeField.StableField
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.LargeField.WeakCurvature
import Canon.Lemmas.SeibergWitten.VortexLine.DiscEnergy
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexLine.TubeIntegral
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm

/-!
# The energy of solutions and the action of orbits

For a large perturbation the energy of a solution is near the sum of the periods of the closed
orbits about which the part `α` of its spinor turns, counted with the numbers of turns.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_abs_integral_cutoff_sub_le`: the energy near
  an orbit.
* `SeibergWitten.VortexLine.exists_abs_energy_sub_le`: the energy.
-/

open Complex Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} {κ : ℝ}

/-- The density of the energy is continuous. -/
theorem continuous_dotProduct_curvature
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hl : Continuous l)
    (hW : Continuous W) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Continuous fun y => l y ⬝ᵥ (W y - starCurvature he u x.1 y) :=
  continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hl).mul
    (((continuous_apply k).comp hW).sub
      ((isSmoothFunctionFamily_starCurvature hu
        (LargeField.isSmoothFunctionFamily_const hx.1) k).contMDiff 0).continuous)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The energy near an orbit** is `4 π` times its action. -/
theorem LinearTube.IsAdapted.exists_abs_integral_cutoff_sub_le {T : LinearTube e}
    (hT : T.IsAdapted he u v b) (hκ : 0 < κ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hl : Continuous l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : Continuous W) (K : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η (h0 : 0 < 3 * η) (h3 : 3 * η ≤ T.radius), η ≤ η₀ → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ x,
      IsPath he u v b (2 * κ * ρ ^ 2) (fun _ => x) →
      (∀ p : ℝ × ℂ, η ≤ ‖p.2‖ → ‖p.2‖ < T.radius →
        1 - ‖alphaPath he u v (fun _ => x) 0 (T p)‖ ^ 2 ≤ K / (2 * κ * ρ ^ 2)) →
      ∀ (d : ℕ) (w : ℝ → ℂ), d ≤ N → SmoothEulerStructure.HasTurns w d → (∀ t : ℝ,
        alphaPath he u v (fun _ => x) 0 (T (0, T.radius / 2 * exp (2 * Real.pi * t * I))) =
          orbitSpinor (w t)) →
      |(∫ y, (T.shrink h0 h3).extend (fun p => (T.shrink h0 h3).cutoff p.2) y *
          (l y ⬝ᵥ (W y - starCurvature he u x.1 y)) ∂frameVolume e) - 4 * Real.pi * d * T.period| ≤
        ε * T.period := by
  obtain ⟨C, hC, h1⟩ := hT.exists_abs_integral_disc_sub_le hκ hu hu0 hv hv1 hb K
  have hn (y : Y) := dotProduct_direction_self he u (hu0 y)
  set δ := min (1 / 2) (ε / (3 * (4 * Real.pi * N + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt one_half_lt_one
  obtain ⟨D, hD, h2⟩ := exists_abs_dotProduct_curvature_sub_le (he := he) hu hn hv hv1 hb hl hlv hW
    hδ0 hδ1
  obtain ⟨K₁, hK₁, h3⟩ := exists_isBoundedSolution (he := he) hu hn hv hv1 hb
  set M := 2 * (K₁ + |K|) + D
  have hM : 0 ≤ M := by positivity
  refine ⟨min (min 1 (T.radius / 4)) (min (min 1 (ε / 3) / (C + 1))
    (ε / 3 / (9 * Real.pi * (D + M) + 1))), by have := T.radius_pos; positivity,
      fun η h0 h4 hη => ?_⟩
  simp only [le_min_iff] at hη
  obtain ⟨⟨hη1, hηr⟩, hηC, hηM⟩ := hη
  have hη0 : 0 < η := by linarith
  obtain ⟨ρ₁, h1⟩ := h1 η hη0 hη1 (by linarith)
  refine ⟨max (max 1 ρ₁) (max (max D K₁ / (2 * κ)) (2 * |K| / (2 * κ))),
    fun ρ hρ x hx hxK d w hdN hw hxw => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  set r := 2 * κ * ρ ^ 2 with hr
  have hρr : 2 * κ * ρ ≤ r := by
    rw [hr]
    gcongr
    exact le_self_pow₀ hρ1 two_ne_zero
  have hr0 : 0 < r := by positivity
  have hrD : max D K₁ ≤ r := ((div_le_iff₀' (by positivity)).1 hρ3).trans hρr
  have hrK : 2 * |K| ≤ r := ((div_le_iff₀' (by positivity)).1 hρ4).trans hρr
  have hb := h3 r ((le_max_right _ _).trans hrD) x hx
  set f : Y → ℝ := fun y => l y ⬝ᵥ (W y - starCurvature he u x.1 y) with hf
  have hfc : Continuous f := continuous_dotProduct_curvature hu hl hW (isPath_const_iff.1 hx).1
  set m : Y → ℝ := fun y => r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) with hm
  have hfm (y : Y) : |f y - m y| ≤ δ * m y + D := h2 r ((le_max_left _ _).trans hrD) x hx y
  have hmc : Continuous m := continuous_const.mul (continuous_const.sub
    (((isSmoothFunctionFamily_alphaPath hu hv hx.smooth).contMDiff 0).continuous.norm.pow 2))
  have hmK (y : Y) : -K₁ ≤ m y := by
    have h5 := mul_le_mul_of_nonneg_left (hb.norm_alpha_sq_le y) hr0.le
    rw [mul_add, mul_div_cancel₀ _ hr0.ne'] at h5
    simp only [hm]
    linarith
  have hmK' (p : ℝ × ℂ) (h5 : η ≤ ‖p.2‖) (h6 : ‖p.2‖ < T.radius) : m (T p) ≤ |K| :=
    (mul_le_mul_of_nonneg_left (hxK p h5 h6) hr0.le).trans
      ((mul_div_cancel₀ _ hr0.ne').trans_le (le_abs_self K))
  set T' := T.shrink h0 h4 with hT'
  have hTc {g : Y → ℝ} (hg : Continuous g) (t : ℝ) :
      ContinuousOn (fun z => g (T (t, z))) (ball 0 T.radius) := fun z hz =>
    (hg.continuousAt.comp ((T.contMDiffAt (mem_ball_zero_iff.1 hz)).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  refine T'.abs_integral_cutoff_sub_le (he := he) hfc fun t => ?_
  have h5 := abs_integral_mul_sub_le (χ := T'.cutoff) (f := fun z => f (T (t, z)))
    (m := fun z => m (T (t, z))) (δ := δ) (C := D) (M := M) hη0.le
    T'.contDiff_cutoff.continuous.continuousOn ((hTc hfc t).mono (ball_subset_ball h4))
    ⟨B, fun z _ => ?_⟩ ((hTc hmc t).mono fun z hz => ?_) (fun z hz => ?_) (fun z hz hz' => ?_)
    hD.le hM
  · have h6 := h1 ρ hρ2 x hx (fun p h5 h6 => ?_) (fun p h5 h6 => hxK p h5 (by linarith)) d w hw
      hxw t
    · set I := ∫ z in ball (0 : ℂ) η, m (T (t, z))
      have h7 : |I - 4 * Real.pi * d| ≤ C * η := h6
      have h8 : |(∫ z in ball 0 (3 * η), T'.cutoff z * f (T (t, z))) - I| ≤
          δ * I + (D + M) * (Real.pi * (3 * η) ^ 2) := h5
      have h9 : C * η ≤ min 1 (ε / 3) := by
        have := (le_div_iff₀ (by positivity)).1 hηC
        linarith
      have h10 : (D + M) * (Real.pi * (3 * η) ^ 2) ≤ ε / 3 := by
        have h11 := (le_div_iff₀ (by positivity)).1 hηM
        have h12 : (D + M) * (Real.pi * (3 * η) ^ 2) = 9 * Real.pi * (D + M) * η * η := by ring
        rw [h12]
        refine (mul_le_of_le_one_right (by positivity) hη1).trans ?_
        linarith
      have h11 : δ * I ≤ ε / 3 := by
        have h12 := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 2) _ |>.trans' hδ.le)
        have h13 : I ≤ 4 * Real.pi * N + 1 := by
          have h14 : 4 * Real.pi * d ≤ 4 * Real.pi * N := by gcongr
          linarith [(abs_le.1 h7).2, min_le_left 1 (ε / 3)]
        linarith [mul_le_mul_of_nonneg_left h13 hδ0.le]
      have h12 := abs_sub_le (∫ z in ball 0 (3 * η), T'.cutoff z * f (T (t, z))) I (4 * Real.pi * d)
      refine h12.trans ?_
      linarith [min_le_right 1 (ε / 3)]
    · have h7 := hxK p h5 h6
      have h8 : K / r ≤ 1 / 2 := by
        rw [div_le_iff₀ hr0]
        linarith [le_abs_self K]
      linarith
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hB _ (Set.mem_univ _))
    rw [Real.norm_of_nonneg (T'.cutoff_mem_Icc z).1]
    exact (T'.cutoff_mem_Icc z).2
  · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith))
  · refine ⟨T'.cutoff_eq_one ?_, hfm _⟩
    have : T'.radius = 3 * η := rfl
    rw [this]
    linarith
  · have h5 := hfm (T (t, z))
    have h6 := hmK (T (t, z))
    have h7 := hmK' (t, z) hz (hz'.trans_le h4)
    have h8 : |m (T (t, z))| ≤ K₁ + |K| := abs_le.2 ⟨by linarith [abs_nonneg K], by linarith⟩
    have h9 : δ * m (T (t, z)) ≤ K₁ + |K| := by
      refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h8) hδ0.le).trans ?_
      exact mul_le_of_le_one_left (by positivity) hδ1.le
    have h10 : |f (T (t, z))| ≤ M := by
      have h11 := abs_add_le (f (T (t, z)) - m (T (t, z))) (m (T (t, z)))
      rw [sub_add_cancel] at h11
      linarith
    rw [abs_mul, abs_of_nonneg (T'.cutoff_mem_Icc z).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T'.cutoff_mem_Icc z).2).trans h10

/-- **The energy of a solution is the action of its orbits**, counted with the turns of `α`. -/
theorem exists_abs_energy_sub_le {ι : Type*} [Fintype ι] {T : ι → LinearTube e} (hκ : 0 < κ)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ η ρ₀ : ℝ, 0 < η ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ x,
      IsPath he u v b (2 * κ * ρ ^ 2) (fun _ => x) →
      (∀ y, (∀ i, y ∉ (T i).image η) → 1 / 2 ≤ ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) →
      ∀ d : ι → ℕ, (∀ i, d i ≤ N) → (∀ i, ∃ w : ℝ → ℂ, SmoothEulerStructure.HasTurns w (d i) ∧
        ∀ t : ℝ, alphaPath he u v (fun _ => x) 0
          (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I))) = orbitSpinor (w t)) →
      |energy he u l W x - ∑ i, d i * (T i).period| ≤ ε := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hdiv (y : Y) : ∑ i, (frameDeriv e i (fun y => v y i) y +
      frameDivergence he i y * v y i) = 0 := neg_eq_zero.1 (hv.codifferential_eq_zero y)
  have hWc : Continuous W := by
    obtain ⟨W', hW', h⟩ := exists_vacuumCurvature hdir hn hv.smooth hv.dotProduct_self hdiv
    refine hW'.continuous.congr fun y => ?_
    obtain ⟨U, hU, hy, x, hx⟩ := exists_isVacuum hdir hn hv.smooth hv.dotProduct_self hdiv y
    exact (h U hU x hx y hy).symm.trans (hW U hU x hx y hy)
  obtain ⟨K, hK, h1⟩ := exists_forall_one_sub_le (he := he) (b := b) hdir hn hv.smooth
    hv.dotProduct_self hb
  set P := ∑ i, (T i).period with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => (T i).period_pos.le
  set ε' := 2 * Real.pi * ε / (P + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  choose η₀ hη₀ h2 using fun i => (hT i).exists_abs_integral_cutoff_sub_le hκ hdir hu0 hv.smooth
    hv.dotProduct_self hb hl.continuous hlv hWc K N hε0
  obtain ⟨η, hη, hηm⟩ : ∃ η > 0, ∀ i, η ≤ min (η₀ i) ((T i).radius / 4) := by
    obtain ⟨R, hR⟩ := (Set.finite_range fun i => (min (η₀ i) ((T i).radius / 4))⁻¹).bddAbove
    refine ⟨(max 1 R)⁻¹, by positivity, fun i => inv_le_of_inv_le₀
      (lt_min (hη₀ i) (by have := (T i).radius_pos; positivity)) ?_⟩
    exact (hR ⟨i, rfl⟩).trans (le_max_right _ _)
  have h3 (i : ι) : 3 * η ≤ (T i).radius := by
    linarith [(hηm i).trans (min_le_right _ _), (T i).radius_pos]
  have h0 : 0 < 3 * η := by positivity
  choose ρ₁ h2 using fun i => h2 i η h0 (h3 i) ((hηm i).trans (min_le_left _ _))
  set T' : ι → LinearTube e := fun i => (T i).shrink h0 (h3 i) with hT'
  have hd' : Pairwise fun i j =>
      Disjoint ((T' i).image (T' i).radius) ((T' j).image (T' j).radius) := fun i j hij =>
    (hd hij).mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp (h3 i))
      (Set.image_mono fun _ hp => lt_of_lt_of_le hp (h3 j))
  set χ : ι → Y → ℝ := fun i => (T' i).extend fun p => (T' i).cutoff p.2 with hχ
  have hχs (i : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ i) := (T' i).contMDiff_extend_cutoff (he := he)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (1 - ∑ i, χ i y) • l y :=
    (contMDiff_const.sub (contMDiff_finsetSum fun i _ => hχs i)).smul hl
  set S : Set Y := ⋂ i, ((T i).image η)ᶜ with hS
  have hηr (i : ι) : η ≤ (T i).radius := by linarith [h3 i]
  have hSc : IsClosed S := isClosed_iInter fun i =>
    ((T i).isOpen_image he (hηr i)).isClosed_compl
  choose C hC hCη hCT using fun i => ((T i).shrink hη (hηr i)).exists_isCompact
    (show η / 2 < ((T i).shrink hη (hηr i)).radius from half_lt_self hη)
  set U : Set Y := ⋂ i, (C i)ᶜ with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun i => (hC i).isClosed.isOpen_compl
  have hSU : S ⊆ U := Set.iInter_mono fun i => Set.compl_subset_compl.2 (hCη i)
  have hφS (y : Y) (hy : y ∉ S) : (1 - ∑ i, χ i y) • l y = 0 := by
    simp only [hS, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not] at hy
    obtain ⟨i, p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < (T' i).radius := lt_of_lt_of_le hp (show η ≤ 3 * η by linarith)
    have h4 := sum_extend_apply (T := T') (F := fun i p => (T' i).cutoff p.2) hd' (i := i) (p := p)
      (fun _ _ => rfl) hp'
    have h5 : ∑ j, χ j (T i p) = 1 := h4.trans ((T' i).cutoff_eq_one (by
      have h6 : (T' i).radius = 3 * η := rfl
      rw [h6]
      exact (le_of_lt hp).trans_eq (by ring)))
    rw [h5, sub_self, zero_smul]
  obtain ⟨C₁, h4⟩ := exists_abs_integral_curvature_le (he := he) (b := b) hdir hn hv.smooth
    hv.dotProduct_self hb hdiv hW hUo hSc hSU hφ hφS
  obtain ⟨r₀, h5⟩ := h1 U S hUo hSc hSU
  obtain ⟨R₁, hR₁⟩ := (Set.finite_range ρ₁).bddAbove
  refine ⟨η / 2, max (max 1 R₁) (max (max C₁ r₀ / (2 * κ)) (|C₁| / (2 * Real.pi * ε) / √(2 * κ))),
    half_pos hη, fun ρ hρ x hx hα d hdN hdt => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  set r := 2 * κ * ρ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hρr : max C₁ r₀ ≤ r := by
    refine ((div_le_iff₀' (by positivity)).1 hρ3).trans ?_
    rw [hr]
    gcongr
    exact le_self_pow₀ hρ1 two_ne_zero
  have hαU (y : Y) (hy : y ∈ U) : 1 / 2 ≤ ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 := by
    refine hα y fun i h => Set.mem_iInter.1 hy i ?_
    obtain ⟨p, hp, rfl⟩ := h
    exact hCT i p (le_of_lt hp)
  have h6 := h4 r ((le_max_left _ _).trans hρr) x hx hαU
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (isPath_const_iff.1 hx).1.2.continuous.continuousOn
  have h7 := h5 r ((le_max_right _ _).trans hρr) (fun _ => x) B hx
    (fun _ y => hB y (Set.mem_univ y)) (fun _ => hαU) 0
  set f : Y → ℝ := fun y => l y ⬝ᵥ (W y - starCurvature he u x.1 y) with hf
  have hfc : Continuous f := continuous_dotProduct_curvature hdir hl.continuous hWc
    (isPath_const_iff.1 hx).1
  have h8 (i : ι) : |(∫ y, χ i y * f y ∂frameVolume e) - 4 * Real.pi * d i * (T i).period| ≤
      ε' * (T i).period := by
    obtain ⟨w, hw, hxw⟩ := hdt i
    refine h2 i ρ ((hR₁ ⟨i, rfl⟩).trans hρ2) x hx (fun p hp hp' => h7 _ ?_) (d i) w (hdN i) hw hxw
    exact Set.mem_iInter.2 fun j => notMem_image hd hp' hηr hp j
  have := isLocallyFiniteMeasure_frameVolume he
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hχf (i : ι) : Integrable (fun y => χ i y * f y) (frameVolume e) :=
    hi ((hχs i).continuous.mul hfc)
  have h9 : ∫ y, f y ∂frameVolume e = (∫ y, ((1 - ∑ i, χ i y) • l y) ⬝ᵥ
      (W y - starCurvature he u x.1 y) ∂frameVolume e) + ∑ i, ∫ y, χ i y * f y ∂frameVolume e := by
    rw [← integral_finsetSum _ fun i _ => hχf i]
    have h10 (y : Y) : ((1 - ∑ i, χ i y) • l y) ⬝ᵥ (W y - starCurvature he u x.1 y) =
        f y - ∑ i, χ i y * f y := by
      rw [smul_dotProduct, ← Finset.sum_mul, smul_eq_mul, sub_mul, one_mul]
    simp only [h10]
    rw [integral_sub (hi hfc) (integrable_finsetSum _ fun i _ => hχf i), sub_add_cancel]
  have h10 : |(∫ y, f y ∂frameVolume e) - ∑ i, 4 * Real.pi * d i * (T i).period| ≤
      C₁ / √r + ε' * P := by
    rw [h9, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans (add_le_add h6 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hP, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h8 i
  have h11 : C₁ / √r ≤ 2 * Real.pi * ε := by
    have h12 : √r = √(2 * κ) * ρ := by
      rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
    have h13 := (div_le_iff₀' (Real.sqrt_pos.2 (by positivity))).1 hρ4
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr0), h12]
    rw [div_le_iff₀ (by positivity)] at h13
    linarith [le_abs_self C₁]
  have h12 : ε' * P ≤ 2 * Real.pi * ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  have h13 : energy he u l W x - ∑ i, d i * (T i).period = (4 * Real.pi)⁻¹ *
      ((∫ y, f y ∂frameVolume e) - ∑ i, 4 * Real.pi * d i * (T i).period) := by
    have h14 : ∑ i, 4 * Real.pi * d i * (T i).period = 4 * Real.pi * ∑ i, d i * (T i).period := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h14, mul_sub, inv_mul_cancel_left₀ (by positivity)]
    rfl
  rw [h13, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

end SeibergWitten.VortexLine
