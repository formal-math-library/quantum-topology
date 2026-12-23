/-
The Euler characteristics of the levels of the height on Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Levels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SaddleSurface
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The Euler characteristics of the levels

For a small parameter the middle level of the height is the double cover of a torus branched at
two points, of Euler characteristic `-2`, and the levels below and above the saddles consist of
one and of two tori.

## Main results

* `Manifold3.SeifertBlocks.exists_euler_levels`
-/

open Set Function Metric Complex
open AlgebraicTopology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

/-- A periodic function of the angle is a continuous function of the point of the circle. -/
theorem continuous_periodic_comp_arg {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : ℝ × Z → X} (hf : Continuous f)
    (hper : ∀ φ φ' z, Circle.exp φ = Circle.exp φ' → f (φ, z) = f (φ', z)) :
    Continuous fun p : Circle × Z => f (arg p.1, p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hlift : ∀ q : Circle × Z,
      f (arg q.1, q.2) = f (arg p.1 + arg (q.1 / p.1 : Circle), q.2) := fun q =>
    hper _ _ _ (by rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg,
      mul_div_cancel])
  simp only [funext hlift]
  refine hf.continuousAt.comp (f := fun q : Circle × Z =>
    (arg (p.1 : ℂ) + arg ((q.1 / p.1 : Circle) : ℂ), q.2)) ?_
  refine (continuousAt_const.add (ContinuousAt.comp (g := arg) ?_ ?_)).prodMk continuousAt_snd
  · exact continuousAt_arg (by simp [mem_slitPlane_iff])
  · exact (continuous_subtype_val.comp (continuous_fst.div' continuous_const)).continuousAt

namespace SeifertBlocks

open SeifertIsotopy

namespace Sweep

/-- The profile of the middle level in the coordinate `(8/3)² (z - 3/8)²`. -/
def profile (ε : ℝ) (u : ℂ) : ℝ :=
  ε * Real.smoothTransition ((1 / 256 - 9 / 64 * ‖u‖) * (1024 / 3))

/-- For a small parameter the profile is a saddle profile. -/
theorem exists_isSaddleProfile :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → IsSaddleProfile (profile ε) := by
  obtain ⟨L, hL⟩ := (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffOn
    |>.exists_lipschitzOnWith (s := Icc (0 : ℝ) 1) (by simp) (convex_Icc 0 1) isCompact_Icc
  have hlip : ∀ a b, |Real.smoothTransition a - Real.smoothTransition b| ≤ L * |a - b| := by
    intro a b
    have h := hL.dist_le_mul _ (projIcc 0 1 zero_le_one a).2 _ (projIcc 0 1 zero_le_one b).2
    rw [Real.smoothTransition.projIcc, Real.smoothTransition.projIcc, Real.dist_eq,
      Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_projIcc_sub_projIcc zero_le_one) L.2)
  have hL0 : (0 : ℝ) ≤ L := L.2
  refine ⟨1 / (8 + 192 * L), by positivity, ?_, fun ε hε hε' => ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1 : ε * (8 + 192 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 hε'
  have hεL : ε * L * (9 / 64 * (1024 / 3)) ≤ 1 / 4 := by nlinarith
  refine ⟨fun u => mul_nonneg hε.le (Real.smoothTransition.nonneg _), fun u => ?_,
    fun u v => ?_, ?_, 1 / 144, by norm_num, fun u hu => ?_⟩
  · have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one
      ((1 / 256 - 9 / 64 * ‖u‖) * (1024 / 3))) hε.le
    rw [profile]
    linarith [mul_nonneg hε.le hL0]
  · rw [profile, profile, ← mul_sub, abs_mul, abs_of_pos hε]
    refine le_trans (mul_le_mul_of_nonneg_left (hlip _ _) hε.le) ?_
    have h2 : |(1 / 256 - 9 / 64 * ‖u‖) * (1024 / 3) - (1 / 256 - 9 / 64 * ‖v‖) * (1024 / 3)| ≤
        9 / 64 * (1024 / 3) * ‖u - v‖ := by
      rw [show (1 / 256 - 9 / 64 * ‖u‖) * (1024 / 3) - (1 / 256 - 9 / 64 * ‖v‖) * (1024 / 3) =
        -(9 / 64 * (1024 / 3)) * (‖u‖ - ‖v‖) by ring, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by norm_num)
    calc ε * (L * _) ≤ ε * (L * (9 / 64 * (1024 / 3) * ‖u - v‖)) := by gcongr
      _ = ε * L * (9 / 64 * (1024 / 3)) * ‖u - v‖ := by ring
      _ ≤ 1 / 4 * ‖u - v‖ := by gcongr
      _ = _ := by ring
  · rw [profile, Real.smoothTransition.one_of_one_le (by norm_num)]
    linarith
  · rw [profile, profile, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by norm_num)]

/-- The coordinate about the saddle. -/
def saddlePoint (s : ℂ) : ℂ :=
  saddle + ((3 / 8 : ℝ) : ℂ) * s

theorem norm_mul_saddlePoint (s : ℂ) :
    ‖saddlePoint s‖ * ‖saddlePoint s - hole‖ = 9 / 64 * ‖1 - s ^ 2‖ := by
  rw [← norm_mul, show saddlePoint s * (saddlePoint s - hole) =
    ((-(9 / 64) : ℝ) : ℂ) * (1 - s ^ 2) by rw [saddlePoint, saddle, hole]; push_cast; ring,
    norm_mul, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]

theorem profile_sq (ε : ℝ) (s : ℂ) : profile ε (s ^ 2) = ε * saddleCut (saddlePoint s) := by
  rw [profile, saddleCut, saddlePoint, add_sub_cancel_left, norm_mul, norm_real, norm_pow,
    Real.norm_of_nonneg (by norm_num)]
  ring_nf

theorem potential_saddlePoint {s : ℂ} (h : 1 - s ^ 2 ≠ 0) :
    potential (saddlePoint s) = potential saddle - Real.log ‖1 - s ^ 2‖ := by
  have key : ∀ s : ℂ, 1 - s ^ 2 ≠ 0 →
      potential (saddlePoint s) = -Real.log (9 / 64 * ‖1 - s ^ 2‖) := fun s h => by
    have h0 : ‖saddlePoint s‖ * ‖saddlePoint s - hole‖ ≠ 0 := by
      rw [norm_mul_saddlePoint]; exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 h)
    rw [potential, ← norm_mul_saddlePoint, Real.log_mul (left_ne_zero_of_mul h0)
      (right_ne_zero_of_mul h0), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h0 : potential saddle = -Real.log (9 / 64) := by
    have := key 0 (by simp)
    simpa [saddlePoint] using this
  rw [key s h, h0, Real.log_mul (by norm_num) (norm_ne_zero_iff.2 h)]
  ring

/-- A point with `‖1 - s²‖` near one lies in the middle of the pants. -/
theorem middle_saddlePoint {s : ℂ} (h1 : 7 / 8 ≤ ‖1 - s ^ 2‖) (h2 : ‖1 - s ^ 2‖ ≤ 8 / 7) :
    1 / 8 < ‖saddlePoint s‖ ∧ 1 / 8 < ‖saddlePoint s - hole‖ ∧ ‖saddlePoint s‖ < 3 := by
  have hm := norm_mul_saddlePoint s
  have h34 := norm_hole
  have ha := norm_sub_le (saddlePoint s) hole
  have hb := norm_add_le (saddlePoint s - hole) hole
  rw [sub_add_cancel, h34] at hb
  rw [h34] at ha
  set a := ‖saddlePoint s‖
  set b := ‖saddlePoint s - hole‖
  have hb0 : (0 : ℝ) ≤ b := norm_nonneg _
  have ha0 : (0 : ℝ) ≤ a := norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith
  · by_contra hc; push Not at hc; nlinarith

theorem mem_domain_of_middle {z : ℂ} (h : 1 / 8 < ‖z‖ ∧ 1 / 8 < ‖z - hole‖ ∧ ‖z‖ < 3) :
    z ∈ domain := by
  refine ⟨mem_ball_zero_iff.2 (by linarith [h.2.2]), ?_⟩
  rintro (rfl | rfl)
  · norm_num at h
  · norm_num [hole] at h

/-- Off the middle of the pants the height is above the middle value near the holes and below it
far out. -/
theorem height_off_middle {ε φ : ℝ} {z : ℂ} (hz : z ∈ domain) :
    ((‖z‖ ≤ 1 / 8 ∨ ‖z - hole‖ ≤ 1 / 8) → potential saddle < pantsHeight ε (φ, z)) ∧
      (3 ≤ ‖z‖ → pantsHeight ε (φ, z) < potential saddle) := by
  obtain ⟨h0, h1, h4⟩ := pos_of_mem_domain hz
  obtain ⟨hc1, hc5⟩ := potential_saddle_mem
  have h09 : potential saddle = Real.log (64 / 9) := by
    have := norm_mul_saddlePoint 0
    rw [show saddlePoint 0 = saddle by simp [saddlePoint]] at this
    norm_num at this
    have hne0 : ‖saddle‖ * ‖saddle - hole‖ ≠ 0 := by rw [this]; norm_num
    rw [potential, Real.log_pow, Real.log_pow, show (64 : ℝ) / 9 = (9 / 64)⁻¹ by norm_num,
      Real.log_inv, ← this, Real.log_mul (left_ne_zero_of_mul hne0) (right_ne_zero_of_mul hne0)]
    push_cast
    ring
  have hpot : potential z = -Real.log (‖z‖ * ‖z - hole‖) := by
    rw [potential, Real.log_mul h0.ne' h1.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlt : ∀ {E p t : ℝ}, potential saddle < p → potential saddle < E → 0 ≤ t → t ≤ 1 →
      potential saddle < p + t * (E - p) := fun hp hE h0 h1 => by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hE.le), mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 hp.le)]
  have hgt : ∀ {E p t : ℝ}, p < potential saddle → E < potential saddle → 0 ≤ t → t ≤ 1 →
      p + t * (E - p) < potential saddle := fun hp hE h0 h1 => by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hE.le), mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 hp.le)]
  have hinner : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 8 → ∀ {b : ℝ}, 0 < b → b ≤ 7 / 8 →
      potential saddle < -Real.log (a * b) ∧ potential saddle < innerEnd (a ^ 2) := by
    intro a ha ha' b hb hb'
    refine ⟨?_, ?_⟩
    · rw [h09, ← Real.log_inv]
      refine Real.log_lt_log (by norm_num) ?_
      rw [lt_inv_comm₀ (by norm_num) (mul_pos ha hb)]
      calc a * b ≤ 1 / 8 * (7 / 8) := mul_le_mul ha' hb' hb.le (by norm_num)
        _ < _ := by norm_num
    · have : 8 * a ^ 2 / (1 - 8 * a ^ 2) ≤ 1 / 7 := by
        rw [div_le_iff₀ (by nlinarith)]; nlinarith
      rw [innerEnd]
      linarith
  have hle := three_quarters_le z
  have hA := norm_sub_le z hole
  have hB := norm_add_le (z - hole) hole
  rw [sub_add_cancel, norm_hole] at hB
  rw [norm_hole] at hA
  have hcut : ¬(1 / 8 < ‖z‖ ∧ 1 / 8 < ‖z - hole‖ ∧ ‖z‖ < 3) →
      pantsHeight ε (φ, z) = planeHeight z := fun hne => by
    rw [pantsHeight, saddleCut_of_le (not_lt.1 fun hlt =>
      hne (middle_of_near_saddle (by nlinarith [norm_nonneg (z - saddle)])))]
    ring
  refine ⟨fun hz01 => ?_, fun hz3 => ?_⟩
  · rw [hcut fun hm => hz01.elim hm.1.not_ge hm.2.1.not_ge]
    rcases hz01 with hz0 | hz1
    · rw [(planeHeight_eventuallyEq_zero (z := z) (by linarith)).eq_of_nhds]
      obtain ⟨hp, hE⟩ := hinner h0 hz0 h1 (by linarith)
      rw [← hpot] at hp
      exact hlt hp hE (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    · rw [(planeHeight_eventuallyEq_hole (z := z) (by linarith)).eq_of_nhds]
      obtain ⟨hp, hE⟩ := hinner h1 hz1 h0 (by linarith)
      rw [mul_comm, ← hpot] at hp
      exact hlt hp hE (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [hcut fun hm => hm.2.2.not_ge hz3,
      (planeHeight_eventuallyEq_outer (z := z) (by linarith)).eq_of_nhds]
    have hp : potential z < potential saddle := by
      rw [hpot]
      have : 0 ≤ Real.log (‖z‖ * ‖z - hole‖) := Real.log_nonneg (by nlinarith)
      linarith
    have hE : outerEnd (‖z‖ ^ 2) < potential saddle := by
      have : (16 - ‖z‖ ^ 2) / (7 * ‖z‖ ^ 2 - 16) ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      rw [outerEnd]
      linarith
    exact hgt hp hE (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- The middle value is attained in the middle of the pants only. -/
theorem middle_of_planeHeight_eq {ε φ : ℝ} {z : ℂ} (hz : z ∈ domain)
    (h : pantsHeight ε (φ, z) = potential saddle) :
    1 / 8 < ‖z‖ ∧ 1 / 8 < ‖z - hole‖ ∧ ‖z‖ < 3 := by
  obtain ⟨hin, hout⟩ := height_off_middle (ε := ε) (φ := φ) hz
  exact ⟨not_le.1 fun hle => (hin (Or.inl hle)).ne' h, not_le.1 fun hle => (hin (Or.inr hle)).ne' h,
    not_le.1 fun hle => (hout hle).ne h⟩

end Sweep

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

omit [T2Space M] in
/-- The height about the saddle in the coordinate of the middle level. -/
theorem height_pants_saddlePoint (ε φ : ℝ) {s : ℂ}
    (hm : 1 / 8 < ‖Sweep.saddlePoint s‖ ∧ 1 / 8 < ‖Sweep.saddlePoint s - Sweep.hole‖ ∧
      ‖Sweep.saddlePoint s‖ < 3) (hs : 1 - s ^ 2 ≠ 0) :
    B.height ε (B.pants (φ, Sweep.saddlePoint s)) = Sweep.potential Sweep.saddle -
      Real.log ‖1 - s ^ 2‖ + Sweep.profile ε (s ^ 2) * Real.cos φ := by
  rw [B.height_pants ε φ (Sweep.mem_domain_of_middle hm), Sweep.pantsHeight,
    (Sweep.planeHeight_eventuallyEq_middle hm.1 hm.2.1 hm.2.2).eq_of_nhds, Sweep.profile_sq,
    Sweep.potential_saddlePoint hs]

omit [T2Space M] in
/-- A point of the middle of the pants is a `saddlePoint`. -/
theorem exists_saddlePoint_eq {z : ℂ}
    (hm : 1 / 8 < ‖z‖ ∧ 1 / 8 < ‖z - Sweep.hole‖ ∧ ‖z‖ < 3) :
    ∃ s, Sweep.saddlePoint s = z ∧ 1 - s ^ 2 ≠ 0 := by
  refine ⟨(z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ), ?_, fun h => ?_⟩
  · rw [Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
  · have := Sweep.norm_mul_saddlePoint ((z - Sweep.saddle) / ((3 / 8 : ℝ) : ℂ))
    rw [h, norm_zero, mul_zero, Sweep.saddlePoint, mul_div_cancel₀ _ (by norm_num),
      add_sub_cancel] at this
    nlinarith [hm.1, hm.2.1]

/-- The saddle surface lies over the middle of the pants. -/
theorem middle_of_mem_saddleSurface (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) {p : Circle × ℂ}
    (hp : p ∈ saddleSurface (Sweep.profile ε)) :
    1 / 8 < ‖Sweep.saddlePoint p.2‖ ∧ 1 / 8 < ‖Sweep.saddlePoint p.2 - Sweep.hole‖ ∧
      ‖Sweep.saddlePoint p.2‖ < 3 := by
  have hb : |Sweep.profile ε (p.2 ^ 2) * (p.1 : ℂ).re| ≤ 1 / 8 := by
    rw [abs_mul, Sweep.profile, abs_mul, abs_of_nonneg hε,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc _ ≤ 1 / 8 * 1 * (1 : ℝ) := mul_le_mul (mul_le_mul hε'
          (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by norm_num))
          ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe _))) (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hp' : ‖1 - p.2 ^ 2‖ = Real.exp _ := hp
  refine Sweep.middle_saddlePoint ?_ ?_ <;> rw [hp']
  · exact le_trans (by linarith) (Real.add_one_le_exp _)
  · have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    exact (Real.exp_le_exp.2 hb2).trans (this.trans (by norm_num))

/-- **The middle level is the saddle surface**, by the pants. -/
theorem exists_homeomorph_middle (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    ∃ e : saddleSurface (Sweep.profile ε) ≃ₜ
        ↥{x : M | B.height ε x = Sweep.potential Sweep.saddle},
      ∀ p, (e p : M) = B.pants (arg (p.1.1 : ℂ), Sweep.saddlePoint p.1.2) := by
  set X := saddleSurface (Sweep.profile ε)
  have hmid : ∀ p ∈ X, Sweep.saddlePoint p.2 ∈ domain ∧ ∀ φ : ℝ,
      B.height ε (B.pants (φ, Sweep.saddlePoint p.2)) = Sweep.potential Sweep.saddle -
        Real.log ‖1 - p.2 ^ 2‖ + Sweep.profile ε (p.2 ^ 2) * Real.cos φ := fun p hp => by
    have hm := middle_of_mem_saddleSurface hε hε' hp
    exact ⟨Sweep.mem_domain_of_middle hm, fun φ => B.height_pants_saddlePoint ε φ hm
      (IsSaddleProfile.norm_ne_zero hp)⟩
  have : CompactSpace X := by
    refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod
      (isCompact_closedBall (0 : ℂ) 9)).of_isClosed_subset ?_ fun p hp => ⟨mem_univ _, ?_⟩)
    · exact isClosed_eq (by fun_prop) (Real.continuous_exp.comp
        ((hg.continuous.comp (by fun_prop)).mul (by fun_prop)))
    · have hm := middle_of_mem_saddleSurface hε hε' hp
      have hn : ‖((3 / 8 : ℝ) : ℂ) * p.2‖ ≤ ‖Sweep.saddlePoint p.2‖ + ‖Sweep.saddle‖ := by
        simpa [Sweep.saddlePoint] using norm_sub_le (Sweep.saddlePoint p.2) Sweep.saddle
      have h38 : ‖Sweep.saddle‖ = 3 / 8 := by
        rw [Sweep.saddle, norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num), h38] at hn
      rw [mem_closedBall_zero_iff]
      linarith [hm.2.2]
  let F : X → M := fun p => B.pants (arg (p.1.1 : ℂ), Sweep.saddlePoint p.1.2)
  have hF : Continuous F := by
    have := continuous_periodic_comp_arg (Z := domain)
      (f := fun q : ℝ × domain => B.pants (q.1, (q.2 : ℂ)))
      (continuous_iff_continuousAt.2 fun q =>
        (B.continuousAt_pants (x := (q.1, (q.2 : ℂ))) q.2.2).comp
          (f := fun q : ℝ × domain => (q.1, (q.2 : ℂ))) (by fun_prop))
      fun φ φ' z h => (B.pants_eq_iff _ _ _ _ z.2 z.2).2 ⟨rfl, by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        exact ⟨k, by rw [hk]; ring⟩⟩
    exact this.comp (f := fun p : X =>
      (p.1.1, (⟨Sweep.saddlePoint p.1.2, (hmid _ p.2).1⟩ : domain)))
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
        (by unfold Sweep.saddlePoint; fun_prop) _))
  have hinj : Injective F := fun p q h => by
    obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ (hmid _ p.2).1 (hmid _ q.2).1).1 h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← Circle.exp_arg p.1.1, ← Circle.exp_arg q.1.1]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · simpa [Sweep.saddlePoint] using hz
  have hrange : range F = {x : M | B.height ε x = Sweep.potential Sweep.saddle} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      show B.height ε (F p) = _
      have hp : ‖1 - p.1.2 ^ 2‖ = Real.exp _ := p.2
      rw [(hmid _ p.2).2, hp, Real.log_exp, Complex.cos_arg (Circle.coe_ne_zero _),
        Circle.norm_coe, div_one]
      ring
    · intro hx
      obtain ⟨hc1, hc5⟩ := Sweep.potential_saddle_mem
      rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
      · change B.height ε (B.pants (φ, z)) = _ at hx
        rw [B.height_pants ε φ hz] at hx
        have hm := Sweep.middle_of_planeHeight_eq hz hx
        obtain ⟨s, hs, hne⟩ := exists_saddlePoint_eq hm
        rw [Sweep.pantsHeight, (Sweep.planeHeight_eventuallyEq_middle hm.1 hm.2.1
          hm.2.2).eq_of_nhds, ← hs, Sweep.potential_saddlePoint hne, ← Sweep.profile_sq] at hx
        have hre : (Circle.exp φ : ℂ).re = Real.cos φ := by
          rw [Circle.coe_exp, exp_ofReal_mul_I_re]
        refine ⟨⟨(Circle.exp φ, s), ?_⟩, ?_⟩
        · show ‖1 - s ^ 2‖ = Real.exp _
          rw [hre, ← Real.exp_log (norm_pos_iff.2 hne)]
          exact congrArg Real.exp (by linarith)
        · show B.pants (arg (Circle.exp φ : ℂ), Sweep.saddlePoint s) = _
          rw [hs, B.pants_eq_iff _ _ _ _ hz hz]
          refine ⟨rfl, ?_⟩
          obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
          exact ⟨k, by rw [hk]; ring⟩
      · change B.height ε (B.torus i (t, 0)) = _ at hx
        rw [B.height_core] at hx
        fin_cases i <;> simp [coreValue] at hx <;> linarith
  exact ⟨(hF.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange), fun _ => rfl⟩

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The middle level has Euler characteristic `-2`. -/
theorem euler_middle (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) :
    ∃ N, IsHomologyFinite ↥{x : M | B.height ε x = Sweep.potential Sweep.saddle} N ∧
      eulerCharacteristic ↥{x : M | B.height ε x = Sweep.potential Sweep.saddle} = -2 := by
  obtain ⟨e, -⟩ := B.exists_homeomorph_middle hε hε' hg
  obtain ⟨N, hN, hχ⟩ := hg.euler_saddleSurface
  exact ⟨N, hN.of_homeomorph e, by rw [← eulerCharacteristic_eq_of_homeomorph e, hχ]⟩

/-- Round tori about some of the cores have Euler characteristic `0`. -/
theorem euler_round_tori (S : Set (Fin 3)) {r : ℝ} (hr : 0 < r) {L : Set M}
    (hL : ∀ x, x ∈ L ↔ ∃ i ∈ S, ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x) :
    ∃ N, IsHomologyFinite L N ∧ eulerCharacteristic L = 0 := by
  let F : Circle × (Circle × S) → M := fun p =>
    B.torus p.2.2 (arg (p.1 : ℂ), (r : ℂ) * (p.2.1 : ℂ))
  have hF : Continuous F := by
    refine continuous_periodic_comp_arg (Z := Circle × S)
      (f := fun q : ℝ × (Circle × S) => B.torus q.2.2 (q.1, (r : ℂ) * (q.2.1 : ℂ))) ?_
      fun φ φ' z h => (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        exact ⟨k, by rw [hk]; ring⟩⟩
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hev : ∀ᶠ y : ℝ × (Circle × S) in nhds q, y.2.2 = q.2.2 :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually
        ((isOpen_discrete ({q.2.2} : Set S)).mem_nhds rfl)
    refine ContinuousAt.congr (f := fun y : ℝ × (Circle × S) =>
      B.torus q.2.2 (y.1, (r : ℂ) * (y.2.1 : ℂ))) ?_ (hev.mono fun y hy => by simp only [hy])
    exact ((B.contMDiff_torus _).continuous.comp (by fun_prop)).continuousAt
  have hinj : Injective F := fun p q h => by
    obtain ⟨hi, hw, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
    refine Prod.ext ?_ (Prod.ext (Circle.ext (mul_left_cancel₀ ?_ hw)) (Subtype.ext hi))
    · rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    · exact_mod_cast hr.ne'
  have hrange : range F = L := by
    ext x
    rw [hL]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.2.2, p.2.2.2, _, _, by simp [abs_of_pos hr, Circle.norm_coe], rfl⟩
    · rintro ⟨i, hi, s, w, hw, rfl⟩
      refine ⟨(Circle.exp s, ⟨(r⁻¹ : ℝ) • w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hw, inv_mul_cancel₀ hr.ne'])⟩,
        ⟨i, hi⟩), (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, ?_, ?_⟩⟩
      · show (r : ℂ) * ((r⁻¹ : ℝ) • w) = w
        rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one,
          one_mul]
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
        exact ⟨k, by rw [hk]; ring⟩
  obtain ⟨hP, -⟩ := euler_finite_prod_contractible S PUnit
  obtain ⟨hC, -⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (hP.of_homeomorph (Homeomorph.prodPUnit S))
  obtain ⟨hT, hT0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hC
  let e := (hF.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact ⟨_, hT.of_homeomorph e, by rw [← eulerCharacteristic_eq_of_homeomorph e, hT0]⟩

/-- **The Euler characteristics of the regular levels**, for a small parameter. -/
theorem exists_euler_levels [CompactSpace M] :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → B.IsSweep ε ∧ ∀ t ∈ Ioo (-6 : ℝ) 6,
      t ≠ Sweep.lowSaddle ε → t ≠ Sweep.highSaddle ε →
        ∃ N, IsHomologyFinite ↥{x : M | B.height ε x = t} N ∧
          eulerCharacteristic ↥{x : M | B.height ε x = t} =
            if t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε) then -2 else 0 := by
  obtain ⟨ε₁, hε₁, h8, hprof⟩ := Sweep.exists_isSaddleProfile
  obtain ⟨ε₂, hε₂, hsweep⟩ := B.exists_isSweep
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle => ?_⟩
  have hB := hsweep ε hε (hle.trans (min_le_right _ _))
  refine ⟨hB, fun t ht hl hh => ?_⟩
  have move : ∀ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (L : Set M), (∀ x, B.height ε (Φ x) = t ↔ x ∈ L) →
      ∀ χ : ℤ, (∃ N, IsHomologyFinite L N ∧ eulerCharacteristic L = χ) →
        ∃ N, IsHomologyFinite ↥{x : M | B.height ε x = t} N ∧
          eulerCharacteristic ↥{x : M | B.height ε x = t} = χ := by
    rintro Φ L hΦ χ ⟨N, hN, hχ⟩
    let e : L ≃ₜ {x : M | B.height ε x = t} :=
      Φ.toHomeomorph.subtype fun x => (hΦ x).symm
    exact ⟨N, hN.of_homeomorph e, by rw [← eulerCharacteristic_eq_of_homeomorph e, hχ]⟩
  obtain ⟨-, h2, -⟩ := hB.values_ordered
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨r, hr, -, Φ, -, hΦ⟩ := hB.exists_sublevel_eq ⟨ht.1, h⟩
    rw [if_neg fun hm => h.not_gt hm.1]
    exact move Φ {x | ∃ i ∈ ({0} : Set (Fin 3)), ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x}
      (fun x => (hΦ x).2.trans (by simp)) 0 (B.euler_round_tori {0} hr fun x => Iff.rfl)
  rcases lt_or_gt_of_ne hh with h' | h'
  · obtain ⟨Φ, -, hΦ, -⟩ := hB.exists_middle_eq ⟨h, h'⟩
    have hm : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε) := ⟨h, h'⟩
    rw [if_pos hm]
    exact move Φ {x | B.height ε x = Sweep.potential Sweep.saddle}
      (fun x => (hΦ x).2) _ (B.euler_middle hε.le
      ((hle.trans (min_le_left _ _)).trans h8) (hprof ε hε (hle.trans (min_le_left _ _))))
  · obtain ⟨r, hr, -, Φ, -, hΦ⟩ := hB.exists_superlevel_eq ⟨h', ht.2⟩
    rw [if_neg fun hm => h'.not_gt hm.2]
    exact move Φ {x | ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ s, ∃ w : ℂ,
      ‖w‖ = r ∧ B.torus i (s, w) = x} (fun x => (hΦ x).2) 0
      (B.euler_round_tori {1, 2} hr fun x => Iff.rfl)

end SeifertBlocks

end Manifold3

end
