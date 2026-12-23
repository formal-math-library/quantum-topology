/-
The zeros of solutions along a flat ray come nearer to the ray towards its start.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.LinearSection
import Canon.Lemmas.SeibergWitten.FlatRay.NearAxis
import Canon.Lemmas.SeibergWitten.VortexPosition.Sheet

/-!
# Positions of zeros along a flat ray

Where the field on a flat ray changes slowly, the distances of the zeros from the ray are smaller in
the middle of a disc than on the whole disc.

## Main result

* `SeibergWitten.FlatRay.exists_norm_snd_le_of_zeros`: **one step towards the start of the ray**.
-/

open Complex EmbeddedContact Filter Metric Set SeibergWitten.MovingField
open SeibergWitten.VortexPosition Topology
open StableMappingClass.Moduli (wirtingerBar)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

private theorem contDiff_slowCube (a b : ℝ) : ContDiff ℝ ∞ (slowCube a b) := by
  unfold slowCube
  fun_prop

private theorem deriv_mul_pow (c b : ℝ) (n : ℕ) :
    deriv (fun t => c * (1 + b * t) ^ n) = fun t => c * n * b * (1 + b * t) ^ (n - 1) := by
  ext t
  have h : HasDerivAt (fun t => 1 + b * t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add 1
  refine ((h.pow n).const_mul c).deriv.trans ?_
  ring

private theorem iteratedDeriv_slowCube (a b t : ℝ) :
    deriv (slowCube a b) t = 3 * a * b * (1 + b * t) ^ 2 ∧
      iteratedDeriv 2 (slowCube a b) t = 6 * a * b ^ 2 * (1 + b * t) ∧
      iteratedDeriv 3 (slowCube a b) t = 6 * a * b ^ 3 ∧ iteratedDeriv 4 (slowCube a b) t = 0 := by
  unfold slowCube
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, deriv_mul_pow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

private theorem zoomProfile_slowCube (a b l : ℝ) :
    zoomProfile 0 l (slowCube a b) = slowCube (a / l) (l * b) := by
  ext t
  simp only [zoomProfile, slowCube]
  ring

private theorem slowCube_bounds {a b t : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1 / 50) (ht : |t| < 2) :
    3 / 4 * a ≤ slowCube a b t ∧ slowCube a b t ≤ 3 / 2 * a := by
  have h1 : |b * t| ≤ 1 / 25 := by
    rw [abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg t]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 := pow_le_pow_left₀ (by norm_num) (show 24 / 25 ≤ 1 + b * t by linarith) 3
  have h5 := pow_le_pow_left₀ (by linarith) (show 1 + b * t ≤ 26 / 25 by linarith) 3
  unfold slowCube
  constructor <;> nlinarith

private theorem isFlatProfile_slowCube {δ a b : ℝ} (ha : 0 ≤ a) (haδ : a ≤ 2 / 3 * δ)
    (hb : |b| ≤ 1 / 50) : IsFlatProfile δ 2 (slowCube a b) := by
  refine ⟨contDiff_slowCube a b, fun t ht n hn => ?_⟩
  obtain ⟨h1, h2⟩ := slowCube_bounds ha hb ht
  obtain ⟨h3, h4, h5, h6⟩ := iteratedDeriv_slowCube a b t
  have h7 : |1 + b * t| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg t]
  interval_cases n
  · rw [iteratedDeriv_zero, abs_of_nonneg (by linarith)]
    linarith
  · rw [iteratedDeriv_one, h3, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg ha]
    calc _ ≤ |3| * a * (1 / 50) * 2 ^ 2 := by gcongr
      _ ≤ δ := by norm_num; linarith
  · rw [h4, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg ha]
    calc _ ≤ |6| * a * (1 / 50) ^ 2 * 2 := by gcongr
      _ ≤ δ := by norm_num; linarith
  · rw [h5, abs_mul, abs_mul, abs_pow, abs_of_nonneg ha]
    calc _ ≤ |6| * a * (1 / 50) ^ 3 := by gcongr
      _ ≤ δ := by norm_num; linarith
  · rw [h6, abs_zero]
    linarith

/-- The slope of the complex structure on the ray. -/
private def slope (a b : ℝ) (x : ℂ × ℂ) : ℂ :=
  I / 2 * ((conj x.2 - (deriv (slowCube a b) x.1.im * x.2.re : ℝ)) / slowCube a b x.1.im)

private theorem slowCube_pos {a b t : ℝ} (ha : 0 < a) (hb : |b| < 1) (ht : |t| ≤ 1) :
    0 < slowCube a b t := by
  have h : |b * t| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg b]
  have h1 := (abs_lt.1 h).1
  exact mul_pos ha (pow_pos (by linarith) 3)

private theorem exists_clm_slope {a b : ℝ} (ha : 0 < a) (hb : |b| < 1) :
    ∃ N : ℂ → ℂ →L[ℝ] ℂ, ContDiffOn ℝ ∞ N (ball 0 1) ∧ ∀ ζ z, N ζ z = slope a b (ζ, z) := by
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => deriv (slowCube a b) ζ.im := by
    have h2 : ContDiff ℝ ∞ (deriv (slowCube a b)) := by
      rw [funext fun t => (iteratedDeriv_slowCube a b t).1]
      fun_prop
    exact h2.comp imCLM.contDiff
  refine ⟨fun ζ => (slowCube a b ζ.im)⁻¹ • ((I / 2) • ((conjCLE : ℂ →L[ℝ] ℂ) -
    deriv (slowCube a b) ζ.im • ofRealCLM.comp reCLM)), ?_, fun ζ z => ?_⟩
  · refine ContDiffOn.smul (((contDiff_slowCube a b).comp imCLM.contDiff).contDiffOn.inv
      fun ζ hζ => ?_) (ContDiff.contDiffOn (by fun_prop))
    exact (slowCube_pos ha hb ((abs_im_le_norm ζ).trans (mem_ball_zero_iff.1 hζ).le)).ne'
  · simp [slope]
    ring

private theorem tendstoUniformlyOn_slope {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : |b₀| < 1)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoUniformlyOn (fun n => slope (a n) (b n)) (slope a₀ b₀) atTop
      (closedBall 0 1 ×ˢ closedBall 0 1) := by
  refine tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h1 : ContinuousOn (Function.uncurry fun (q : ℝ × ℝ) x => slope q.1 q.2 x)
      ({q : ℝ × ℝ | 0 < q.1 ∧ |q.2| < 1} ×ˢ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) := by
    unfold slope Function.uncurry
    simp only [iteratedDeriv_slowCube]
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun q hq => ofReal_ne_zero.2 (slowCube_pos
      hq.1.1 hq.1.2 ((abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 hq.2.1))).ne')
    · fun_prop
    · unfold slowCube
      fun_prop
  obtain ⟨V, hV, h2⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).mem_uniformity_of_prod h1 (q := (a₀, b₀)) ⟨ha₀, hb₀⟩
    (dist_mem_uniformity hε)
  have h3 : Tendsto (fun n => (a n, b n)) atTop (𝓝[{q | 0 < q.1 ∧ |q.2| < 1}] (a₀, b₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.prodMk_nhds hb, (ha.eventually_const_lt ha₀).and
      (hb.abs.eventually_lt_const hb₀)⟩
  filter_upwards [h3 hV] with n hn x hx
  rw [dist_comm]
  exact h2 _ hn x hx

/-- The slow cube in coordinates of a small scale. -/
private theorem slowCube_zoom_bounds {δ θ a b l t : ℝ} (hl : l = δ / 800) (hl0 : 0 < l)
    (hδ : δ ≤ 1 / 100) (ha : δ / 3 ≤ a) (ha' : a ≤ 2 / 3 * δ) (hb : |b| ≤ min θ (1 / 50))
    (ht : |t| < 1) : 1 ≤ slowCube (a / l) (l * b) t ∧ slowCube (a / l) (l * b) t ≤ 800 ∧
      |deriv (slowCube (a / l) (l * b)) t| ≤ θ ∧
      |iteratedDeriv 2 (slowCube (a / l) (l * b)) t| ≤ θ := by
  have hbθ := hb.trans (min_le_left _ _)
  have h1 : |l * b| ≤ 1 / 50 := by
    rw [abs_mul, abs_of_pos hl0]
    nlinarith [hb.trans (min_le_right _ _), abs_nonneg b]
  have h3 : 800 / 3 ≤ a / l := (le_div_iff₀ hl0).2 (by linarith)
  have h4 : a / l ≤ 1600 / 3 := (div_le_iff₀ hl0).2 (by linarith)
  have h2 := slowCube_bounds (by linarith) h1 (ht.trans one_lt_two)
  have h5 : |a / l * (l * b)| ≤ 1 / 150 * θ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hl0.ne', abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) hbθ (abs_nonneg _) (by norm_num)
  have h6 : |1 + l * b * t| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    nlinarith [abs_nonneg (l * b), abs_nonneg t]
  have h7 : 0 ≤ θ := (abs_nonneg b).trans hbθ
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [(iteratedDeriv_slowCube _ _ t).1, mul_assoc 3, abs_mul, abs_mul, abs_pow]
    calc _ ≤ |3| * (1 / 150 * θ) * 2 ^ 2 := by gcongr
      _ ≤ θ := by norm_num; linarith
  · rw [(iteratedDeriv_slowCube _ _ t).2.1, pow_two, mul_assoc 6, ← mul_assoc (a / l), abs_mul,
      abs_mul, abs_mul]
    calc _ ≤ |6| * (1 / 150 * θ * (1 / 50)) * 2 := by gcongr
      _ ≤ θ := by norm_num; linarith

/-- Zeros near a displacement that is smaller in the middle. -/
private theorem norm_le_of_displacement {q ν δ d : ℝ} {g : ℂ → ℂ} {u : ℂ × ℂ → ℂ} {ζ z : ℂ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hg : ‖g 0‖ ≤ q * (‖g ζ‖ + ν))
    (hu : ∀ x ∈ closedBall 0 ‖ζ‖, (∃ z ∈ ball (0 : ℂ) 1, u (x, z) = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, u (x, z) = 0 → ‖z - δ * g x‖ ≤ ν * δ)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, u (ζ, z) = 0 → ‖z‖ ≤ d) (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : u (0, z) = 0) : ‖z‖ ≤ q * d + 3 * ν * δ := by
  have h1 (w : ℂ) : ‖(δ : ℂ) * w‖ = δ * ‖w‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hδ]
  obtain ⟨⟨x, hx, hx0⟩, h2⟩ := hu ζ (mem_closedBall_zero_iff.2 le_rfl)
  have h3 := norm_sub_norm_le (δ * g ζ) x
  have h4 := norm_sub_norm_le z (δ * g 0)
  rw [h1] at h3 h4
  rw [norm_sub_rev] at h3
  have h5 := (hu 0 (by simp)).2 z hz hz0
  have h6 : δ * ‖g ζ‖ ≤ d + ν * δ := by linarith [h2 x hx hx0, hd x hx hx0]
  have h7 := mul_le_mul_of_nonneg_left h6 hq
  have h8 := mul_le_mul_of_nonneg_left hg hδ
  have h9 := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hν hδ)
  linarith

/-- **One step towards the start of the ray**: zeros that are near the ray in a disc are nearer to
it in the middle. -/
theorem exists_norm_snd_le_of_zeros {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) : ∃ θ q : ℝ, 0 < θ ∧
    0 ≤ q ∧ q < 1 ∧ ∀ D, ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ ε, 0 < ε → ∃ η K : ℝ, 0 < η ∧ ∀ {κ a b d : ℝ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, K ≤ κ → δ / 3 ≤ a → a ≤ 2 / 3 * δ → |b| ≤ θ →
      IsAxisSolution 1 D 2 κ (slowCube a b) A α β →
      (∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 2, ‖rayPart (slowCube a b) α β p‖ ^ 2 < 3 / 4 →
        ‖p.2‖ ≤ η₁) → d ≤ η → (∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2,
          rayPart (slowCube a b) α β p = 0 → ‖p.2‖ ≤ d) →
        ∀ z ∈ ball (0 : ℂ) 2, rayPart (slowCube a b) α β (0, z) = 0 → ‖z‖ ≤ q * d + ε / √κ := by
  obtain ⟨θ, q, hθ, hq0, hq1, hlin⟩ := exists_norm_centre_le 800
  refine ⟨min θ (1 / 50), (1 + q) / 2, by positivity, by linarith, by linarith, fun D => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = δ / 800 := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  obtain ⟨η₁, K, K', C, hη₁, hK, hK', hC, hKC, hnear⟩ :=
    exists_isNearAxis_zoom hδ1 hl0 (by linarith) D
  refine ⟨η₁, hη₁, fun ε hε => ?_⟩
  by_contra! hcon
  have h (n : ℕ) := hcon (1 / (n + 1)) (K' + n) (by positivity)
  choose κ a b d A α β hκ ha ha' hb hA hη hd hdz z hz hz0 hzlt using h
  have hb' (n : ℕ) : |b n| ≤ 1 / 50 := (hb n).trans (min_le_right _ _)
  have ha0 (n : ℕ) : 0 ≤ a n := by linarith [ha n]
  have hnr (n : ℕ) := hnear (by linarith [hκ n, n.cast_nonneg (α := ℝ)])
    (isFlatProfile_slowCube (ha0 n) (ha' n) (hb' n))
    (fun t ht => by linarith [(slowCube_bounds (ha0 n) (hb' n) ht).1, ha n]) (hA n) (hη n) (hdz n)
  have hκ0 (n : ℕ) : 0 < κ n := by linarith [hκ n, n.cast_nonneg (α := ℝ)]
  have hκt : Tendsto κ atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_left hK'.le).trans (hκ n))
      tendsto_natCast_atTop_atTop
  have hρt : Tendsto (fun n => √(l ^ 3 * κ n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hκt.const_mul_atTop (by positivity))
  have hr (n : ℕ) : 2 * 1 * √(l ^ 3 * κ n) ^ 2 = 2 * (l ^ 3 * κ n) := by
    rw [Real.sq_sqrt (mul_pos (pow_pos hl0 3) (hκ0 n)).le, mul_one]
  have hzd (n : ℕ) : ‖z n‖ ≤ d n := hdz n (0, z n) ⟨by simp, hz n⟩ (hz0 n)
  have hd0 (n : ℕ) : 0 ≤ d n := (norm_nonneg _).trans (hzd n)
  have hdt : Tendsto d atTop (𝓝 0) := squeeze_zero hd0 hd tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨⟨a₀, b₀⟩, ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, s, hs, hsab⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (a n, b n)) fun n =>
      ⟨⟨ha n, ha' n⟩, abs_le.1 (hb n)⟩
  have hsa : Tendsto (fun n => a (s n) / l) atTop (𝓝 (a₀ / l)) :=
    ((continuous_fst.tendsto _).comp hsab).div_const l
  have hsb : Tendsto (fun n => l * b (s n)) atTop (𝓝 (l * b₀)) :=
    ((continuous_snd.tendsto _).comp hsab).const_mul l
  have hl1 : l < 1 := by linarith
  have hbθ := abs_le.2 ⟨hb₁, hb₂⟩
  have hb₀ : |l * b₀| < 1 := by
    rw [abs_mul, abs_of_pos hl0]
    have h1 := hbθ.trans (min_le_right _ _)
    nlinarith [abs_nonneg b₀]
  have ha₀ : 0 < a₀ / l := div_pos (by linarith) hl0
  obtain ⟨N, hN, hNs⟩ := exists_clm_slope ha₀ hb₀
  have hδt : Tendsto (fun n => d (s n) / l + C / √(l ^ 3 * κ (s n))) atTop (𝓝 0) := by
    simpa using ((hdt.comp hs.tendsto_atTop).div_const l).add
      ((hρt.comp hs.tendsto_atTop).const_div_atTop C)
  have hρ0 (n : ℕ) : 0 < √(l ^ 3 * κ n) := Real.sqrt_pos.2 (mul_pos (pow_pos hl0 3) (hκ0 n))
  obtain ⟨φ, g, hφ, hg, hgN, hgz⟩ := exists_subseq_tendsto_zeros one_pos (hρt.comp hs.tendsto_atTop)
    (fun n => (hnr (s n)).1) (fun n ζ x _ => fieldFrame_rayVacuum _ ζ x)
    (fun n => by
      rw [Function.comp_apply, hr]
      exact (hnr (s n)).2.2)
    (fun n => by
      rw [Function.comp_apply, hr]
      exact (hnr (s n)).2.1) hδt (fun n => by
      have h1 : 0 ≤ K * (d (s n) / l) * √(l ^ 3 * κ (s n)) := by
        have := hd0 (s n)
        positivity
      rw [Function.comp_apply, mul_add, add_mul, mul_assoc K (C / _), div_mul_cancel₀ _ (hρ0 _).ne']
      linarith) hN fun r hr1 => by
    refine (((tendstoUniformlyOn_slope ha₀ hb₀ hsa hsb).mono (prod_mono
      (closedBall_subset_closedBall hr1.le) subset_rfl)).congr_right fun x _ =>
        (hNs x.1 x.2).symm).congr (.of_forall fun n x hx => ?_)
    have h1 : |x.1.im| ≤ 1 :=
      (abs_im_le_norm _).trans ((mem_closedBall_zero_iff.1 hx.1).trans hr1.le)
    have h2 : |l * b (s n)| < 1 := by
      rw [abs_mul, abs_of_pos hl0]
      nlinarith [hb' (s n), abs_nonneg (b (s n))]
    have h3 := fderiv_fieldStructure_rayVacuum (contDiff_slowCube (a (s n) / l) (l * b (s n)))
      (slowCube_pos (div_pos (by linarith [ha (s n)]) hl0) h2 h1) x.2
    simp only [slope, zoomProfile_slowCube, h3]
  -- the largest displacement
  have hgb : BddAbove ((fun ζ => ‖g ζ‖) '' ball 0 1) :=
    ⟨1, forall_mem_image.2 fun ζ hζ => (hgN ζ hζ).1⟩
  have h0 : ‖g 0‖ ≤ q * sSup ((fun ζ => ‖g ζ‖) '' ball 0 1) :=
    hlin (contDiff_slowCube (a₀ / l) (l * b₀)) (fun t ht => slowCube_zoom_bounds hl hl0 hδ1 ha₁ ha₂
      hbθ ht) hg fun ζ hζ => ⟨le_csSup hgb (mem_image_of_mem _ hζ), by
        rw [(hgN ζ hζ).2, hNs, slope]⟩
  obtain ⟨ν, hν, hν1, hν2⟩ : ∃ ν : ℝ, 0 < ν ∧ 3 * ν ≤ (1 - q) / 2 ∧ 3 * ν * C ≤ ε * √l := by
    refine ⟨min ((1 - q) / 6) (ε * √l / (3 * C)), ?_, ?_, ?_⟩
    · have := Real.sqrt_pos.2 hl0
      have : 0 < 1 - q := by linarith
      positivity
    · linarith [min_le_left ((1 - q) / 6) (ε * √l / (3 * C))]
    · have h1 := min_le_right ((1 - q) / 6) (ε * √l / (3 * C))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, hζν⟩ := exists_lt_of_lt_csSup ((nonempty_ball.2 one_pos).image _)
    (sub_lt_self (sSup ((fun ζ => ‖g ζ‖) '' ball 0 1)) hν)
  obtain ⟨n, hn, hn1⟩ := ((hgz ‖ζ‖ (mem_ball_zero_iff.1 hζ) ν hν).and
    ((hdt.comp (hs.comp hφ).tendsto_atTop).eventually_lt_const hl0)).exists
  obtain ⟨m, hm⟩ : ∃ m, s (φ n) = m := ⟨_, rfl⟩
  simp only [Function.comp_apply, hm] at hn hn1
  have h1 : 0 ≤ d m / l + C / √(l ^ 3 * κ m) := by
    have := hd0 m
    positivity
  have h2 : ‖(l⁻¹ : ℝ) • z m‖ = ‖z m‖ / l := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_eq_div]
  have h3 := norm_le_of_displacement hq0 hq1.le hν.le h1 (h0.trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.1 hζν.le) hq0))
    (u := fun p => rayPart (slowCube (a m) (b m)) (α m) (β m) (l • p)) hn (d := d m / l)
    (fun x hx hx0 => by
      have h4 := hdz m _ ⟨?_, ?_⟩ hx0
      · rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl0.le, mul_comm] at h4
        exact (le_div_iff₀ hl0).2 h4
      all_goals
        rw [mem_ball_zero_iff] at *
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl0.le]
        nlinarith) (z := l⁻¹ • z m)
    (by rw [mem_ball_zero_iff, h2, div_lt_one hl0]; exact (hzd m).trans_lt hn1) (by
      rw [Prod.smul_mk, smul_inv_smul₀ hl0.ne', smul_zero]
      exact hz0 m)
  have h4 : 3 * ν * (l * (C / √(l ^ 3 * κ m))) ≤ ε / √(κ m) := by
    have h5 := Real.sqrt_pos.2 hl0
    have h6 := Real.sqrt_pos.2 (hκ0 m)
    have h7 : √(l ^ 3 * κ m) = l * √l * √(κ m) := by
      rw [pow_succ, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hl0.le,
        Real.sqrt_mul hl0.le, mul_assoc]
    rw [h7, le_div_iff₀ h6]
    calc _ = 3 * ν * C / √l := by field_simp
      _ ≤ ε := (div_le_iff₀ h5).2 hν2
  rw [h2, div_le_iff₀ hl0] at h3
  have h5 : d m / l * l = d m := div_mul_cancel₀ _ hl0.ne'
  have h6 := mul_le_mul_of_nonneg_right (show q + 3 * ν ≤ (1 + q) / 2 by linarith) (hd0 m)
  have h7 : ‖z m‖ ≤ (q + 3 * ν) * d m + 3 * ν * (l * (C / √(l ^ 3 * κ m))) := by
    linear_combination h3 + (q + 3 * ν) * h5
  linarith [hzlt m]

end SeibergWitten.FlatRay
