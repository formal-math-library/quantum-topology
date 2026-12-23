/-
The gap of the extended Hessian off the zero modes of vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.ApproximateCore
import Canon.Lemmas.SeibergWitten.SpinorFlow.ModeSystem
import Canon.Lemmas.SeibergWitten.VortexLine.GlobalEstimate

/-!
# The gap off the zero modes

At approximate solutions near vortices with small multiples of their cores the extended Hessian has
a large gap off the zero modes of the vortices.

## Main result

* `SeibergWitten.SpinorFlow.exists_eventually_gap`
-/

open Complex Filter MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open EmbeddedContact.Ends (loops contDiff_loop periodic_loop)
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e}

section Field

variable {ρ : ℝ} {n : ι → ℕ} {m : ∀ i, Fin (n i) → ℂ → EuclideanSpace ℂ (Fin 2)}
  {c : ∀ i, Fin (n i) → ℝ} {hm : ∀ i j, ContDiff ℝ ∞ (m i j)}

/-- The sum of the multiples of the fields, at a point. -/
theorem modeField_eq (f : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) (y : Y) :
    modeField he T ρ c hm f y = ∑ i, (T i).extend ((T i).firstField ρ fun t =>
      ∑ j, (c i j * (f ⟨i, j⟩ : ℝ → ℂ) (t / (T i).period)) • m i j) y := by
  let E : FrameFields he SpinorPair →+ SpinorPair :=
    { toFun := fun V => V y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change E _ = _
  rw [modeField_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  change ∑ j, c i j • (T i).loopField ρ he (hm i j) (f ⟨i, j⟩) y = _
  by_cases hy : ∃ p : ℝ × ℂ, ‖p.2‖ < (T i).radius ∧ T i p = y
  · have h1 (j) : (T i).loopField ρ he (hm i j) (f ⟨i, j⟩) y = firstPair ((ρ * (T i).cutoff
        hy.choose.2 : ℝ) • (f ⟨i, j⟩ : ℝ → ℂ) (hy.choose.1 / (T i).period) •
          m i j (ρ * hy.choose.2)) := by
      refine (dif_pos hy).trans ?_
      exact (T i).firstField_smul ρ _ _
    have h2 : (T i).extend ((T i).firstField ρ fun t => ∑ j, (c i j * (f ⟨i, j⟩ : ℝ → ℂ)
        (t / (T i).period)) • m i j) y = firstPair ((ρ * (T i).cutoff hy.choose.2 : ℝ) •
          (∑ j, (c i j * (f ⟨i, j⟩ : ℝ → ℂ) (hy.choose.1 / (T i).period)) • m i j)
            (ρ * hy.choose.2)) :=
      (dif_pos hy).trans (map_smul firstPair _ _).symm
    simp only [h1, h2, ← map_smul, ← map_sum, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    congr 2
    funext j
    rw [mul_smul (c i j : ℂ), coe_smul, smul_comm (c i j)]
  · have h1 (j) : (T i).loopField ρ he (hm i j) (f ⟨i, j⟩) y = 0 := dif_neg hy
    simp only [h1, smul_zero, Finset.sum_const_zero]
    rw [LinearTube.extend, dif_neg hy]

end Field

variable {κ : ℝ} {d : ι → ℕ} {g : ι → ℂ → ℝ} {x : MonopoleFloer.Field Y}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {u : (y : Y) → TangentSpace (𝓡 3) y}
  {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The connection of a vortex and the second part of its core are bounded. -/
theorem exists_norm_core_le {d : ℕ} {g : ℂ → ℝ} (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    (∃ C, ∀ z, ‖realConnection g z‖ ≤ C) ∧
      ∃ C, ∀ z, ‖(!₂[0, (Real.exp (g z) : ℂ)] : EuclideanSpace ℂ (Fin 2))‖ ≤ C := by
  obtain ⟨C, hC⟩ := (h.isHolomorphicPair hκ hg one_pos).exists_norm_le
  refine ⟨⟨C, fun z => (hC z).1⟩, C, fun z => (Eq.le ?_).trans (hC z).2.2.1⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq (Real.exp_pos _).le]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Near the orbits an approximate solution with small multiples of the cores is close to the
vortices. -/
theorem exists_eventually_norm_sub_le
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z))
    (hη : ∀ i, IsDecaying (η i)) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, ∀ᶠ ρ : ℝ in atTop, ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w → ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ φ : Y → ℍ[ℝ],
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) →
        ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w.1, φ) (T i p) -
          vortexSection κ (realConnection (g i)) (fun z => z ^ d i * Real.exp (g i z)) ρ
            ((T i).rotation p.1) ((T i).shear p.1) p.2‖ ≤ δ * ρ := by
  have hq (i) := (exists_norm_core_le hκ (hg i) (h i)).1
  choose G hG using fun i => (exists_norm_core_le hκ (hg i) (h i)).2
  have hG0 (i) : 0 ≤ G i := (norm_nonneg _).trans (hG i 0)
  obtain ⟨C', hC', hw'⟩ := exists_isNearVortex (g := g) hd hκ h hq hη x C
  choose c E hc hE0 hE using fun i => (isDecaying_iff.1 (hη i)).exists_norm_le_exp
  set D := ∑ i, G i with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => hG0 i
  refine ⟨δ / (2 * (√(2 * κ) * D + 1)), by positivity, fun R => ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_all.2 fun i =>
    eventually_ge_atTop (|R| / (T i).radius), eventually_all.2 fun i =>
      eventually_ge_atTop (2 * (C' * (1 + R ^ 2) + √(2 * κ) * E i) / δ)]
    with ρ hρ h1 h2 w hw ε hε hε' φ hφ i p hp
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr := (T i).radius_pos
  have h3 : ‖(ρ * p.2 : ℂ)‖ ≤ |R| := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    exact ((lt_div_iff₀' hρ0).1 hp).le.trans (le_abs_self R)
  have h4 : ‖p.2‖ < (T i).radius := by
    have := (div_le_iff₀ hr).1 (h1 i)
    refine hp.trans_le ((div_le_iff₀' hρ0).2 ((le_abs_self R).trans this))
  have h5 := hw' ρ hρ w hw ε φ hφ i p h4
  set S := √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2) +
    (ε * ρ * (T i).cutoff p.2) • !₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)]) with hS
  have h6 : ‖S‖ ≤ √(2 * κ) * E i + √(2 * κ) * D * ε * ρ := by
    have e1 : ‖η i p.1 (ρ * p.2)‖ ≤ E i := by
      refine (hE i (p.1, ρ * p.2)).1.trans
        (mul_le_of_le_one_right (hE0 i) (Real.exp_le_one_iff.2 ?_))
      nlinarith [norm_nonneg (ρ * p.2 : ℂ), hc i]
    have e2 : ‖(!₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)] : EuclideanSpace ℂ (Fin 2))‖ ≤ D :=
      (hG i _).trans (Finset.single_le_sum (fun i _ => hG0 i) (Finset.mem_univ i))
    have e3 : ‖(ε * ρ * (T i).cutoff p.2) • (!₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)] :
        EuclideanSpace ℂ (Fin 2))‖ ≤ ε * ρ * D := by
      have := (T i).cutoff_mem_Icc p.2
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ε * ρ),
        Real.norm_of_nonneg this.1]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) this.2) e2 (norm_nonneg _)
        (by positivity)
    rw [hS, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((norm_pairValue_le _ _).trans ?_)
      (Real.sqrt_nonneg _)).trans_eq (by ring : √(2 * κ) * (E i + ε * ρ * D) = _)
    rw [norm_zero, zero_add]
    exact (norm_add_le _ _).trans (add_le_add e1 e3)
  have h7 : C' * (1 + R ^ 2) + √(2 * κ) * E i ≤ δ / 2 * ρ := by
    have := (div_le_iff₀ hδ).1 (h2 i)
    linarith
  have h8 : √(2 * κ) * D * ε ≤ δ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε'
    nlinarith
  have h9 := (le_mul_of_one_le_right (norm_nonneg _) hρ).trans (h5.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) 1) hC'))
  rw [sq_abs] at h9
  refine (norm_le_norm_sub_add _ S).trans ((add_le_add h9 h6).trans ?_)
  have h10 := mul_le_mul_of_nonneg_right h8 hρ0.le
  linarith

/-- **The gap** of the extended Hessian off the zero modes. -/
theorem exists_eventually_gap (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z))
    (hη : ∀ i, IsDecaying (η i)) {n : ι → ℕ}
    (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (realConnection (g i))
      fun z => z ^ d i * Real.exp (g i z)))
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j : ℂ → EuclideanSpace ℂ (Fin 2)))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0) (C : ℝ) :
    ∃ ε₀ c₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ ∀ᶠ ρ : ℝ in atTop, ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w → ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ φ : Y → ℍ[ℝ],
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) →
      ∀ (hw : IsSmoothField (w.1, φ)) (c : ∀ i, Fin (n i) → ℝ), (∀ i j, c i j ≠ 0) →
      ∀ (V : FrameFields he SpinorPair) (f : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops),
        modePart he T ρ c hm V = 0 → c₀ * ρ * ‖V‖ ≤
          ‖sliceOperator hn isSmoothMap_zero hw V + modeField he T ρ c hm f‖ := by
  have hq (i) := (exists_norm_core_le hκ (hg i) (h i)).1
  obtain ⟨δ, R₀, hδ, hB⟩ := exists_le_sliceOperator_add_mode hT hd hκ h hq m hn hu0
  obtain ⟨ε₁, hε₁, h1⟩ := exists_eventually_norm_sub_le (x := x) hd hκ hg h hη C hδ
  obtain ⟨ε₂, hε₂, h2⟩ := exists_eventually_le_norm (T := T) (x := x) (η := η) he hκ hg h C
  obtain ⟨R, h2, hR⟩ := ((h2 δ hδ).and (eventually_ge_atTop R₀)).exists
  obtain ⟨a, ρ₀, ha, hB⟩ := hB R hR
  refine ⟨min ε₁ ε₂, √a, lt_min hε₁ hε₂, Real.sqrt_pos.2 ha, ?_⟩
  filter_upwards [eventually_ge_atTop ρ₀, eventually_ge_atTop 1, h1 (2 * R), h2]
    with ρ hρ hρ1 h1 h2 w hw ε hε hε' φ hφ hws c hc V f hV
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h3 (i) (t : ℝ) (j) : ∫ z in Metric.ball 0 (T i).radius,
      inner ℂ ((m i j : ℂ → EuclideanSpace ℂ (Fin 2)) (ρ * z))
        ((T i).cutoff z • firstPart (V (T i (t, z)))) = 0 := by
    have e1 : (T i).loopPart ρ he (hm i j) V = 0 := by
      have := congrArg (fun x : PiLp 2 fun _ : (i : ι) × Fin (n i) => loops => x ⟨i, j⟩) hV
      exact (smul_eq_zero.1 this).resolve_left (hc i j)
    have e2 := (T i).loopPart_apply ρ (hm := hm i j) V (t / (T i).period)
    rw [e1, mul_div_cancel₀ _ (T i).period_pos.ne'] at e2
    have e3 := (smul_eq_zero.1 e2.symm).resolve_left (mul_pos (T i).period_pos hρ0).ne'
    refine (MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      fun z hz => ?_).trans ((MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        fun z hz => ?_).trans e3)
    · rw [(T i).pull_apply (mem_ball_zero_iff.1 hz)]
    · rw [mem_ball_zero_iff, not_lt] at hz
      rw [(T i).cutoff_eq_zero (by linarith [(T i).radius_pos]), zero_smul, inner_zero_right]
  have h4 := hB ρ hρ (w.1, φ) hws V
    (fun i t j => c i j * (f ⟨i, j⟩ : ℝ → ℂ) (t / (T i).period))
    (h1 w hw ε hε (hε'.trans (min_le_left _ _)) φ hφ)
    (h2 w hw ε hε (hε'.trans (min_le_right _ _)) φ hφ).2
    (fun i => ⟨continuous_pi fun j => continuous_const.mul ((contDiff_loop _).continuous.comp
      (continuous_id.div_const _)), fun t => funext fun j => by
        rw [add_div, div_self (T i).period_pos.ne', periodic_loop (f ⟨i, j⟩)]⟩) h3
  have h5 : ⇑(sliceOperator hn isSmoothMap_zero hws V + modeField he T ρ c hm f) = fun y =>
      sliceOperator hn isSmoothMap_zero hws V y + ∑ i, (T i).extend ((T i).firstField ρ fun t =>
        ∑ j, (c i j * (f ⟨i, j⟩ : ℝ → ℂ) (t / (T i).period)) •
          (m i j : ℂ → EuclideanSpace ℂ (Fin 2))) y :=
    funext fun y => congrArg (sliceOperator hn isSmoothMap_zero hws V y + ·) (modeField_eq f y)
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), FrameFields.norm_eq (_ + _), h5, mul_pow,
    mul_pow, Real.sq_sqrt ha.le, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ ha.le).trans h4
  rw [add_assoc]
  refine le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => ?_))
  exact intervalIntegral.integral_nonneg (T i).period_pos.le fun t _ => sq_nonneg _

end SeibergWitten.SpinorFlow
