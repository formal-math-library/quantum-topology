import Canon.Models.TangleStacking.CompactSupportLevel
import Canon.Models.TangleStacking.LevelExtension

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The slope of the smooth transition is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, |deriv Real.smoothTransition y| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · have := hC y hy
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · rw [deriv_smoothTransition_of_neg hy, abs_zero]
      exact le_max_right _ _
    · rw [deriv_smoothTransition_of_one_lt hy, abs_zero]
      exact le_max_right _ _

/-- The taper `τ (x) = σ (A - x / W) σ (A + x / W)`. -/
def taper (A W x : ℝ) : ℝ :=
  Real.smoothTransition (A - x / W) * Real.smoothTransition (A + x / W)

/-- The slope of the taper. -/
def taperDeriv (A W x : ℝ) : ℝ :=
  deriv Real.smoothTransition (A - x / W) * (-(1 / W)) * Real.smoothTransition (A + x / W) +
    Real.smoothTransition (A - x / W) * (deriv Real.smoothTransition (A + x / W) * (1 / W))

/-- The taper is smooth. -/
theorem contDiff_taper (A W : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (taper A W) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const W))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const W)))

/-- The taper has slope `taperDeriv`. -/
theorem hasDerivAt_taper (A W x : ℝ) : HasDerivAt (taper A W) (taperDeriv A W x) x := by
  have h1 : HasDerivAt (fun x => A - x / W) (-(1 / W)) x := by
    simpa using ((hasDerivAt_id' x).div_const W).const_sub A
  have h2 : HasDerivAt (fun x => A + x / W) (1 / W) x := by
    simpa using ((hasDerivAt_id' x).div_const W).const_add A
  exact ((hasDerivAt_smoothTransition _).comp x h1).mul ((hasDerivAt_smoothTransition _).comp x h2)

/-- The taper lies in `[0, 1]`. -/
theorem taper_mem (A W x : ℝ) : 0 ≤ taper A W x ∧ taper A W x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The taper is one, and flat, on `|x| < (A - 1) W`. -/
theorem taper_of_abs_lt {A W x : ℝ} (hW : 0 < W) (hx : |x| < (A - 1) * W) :
    taper A W x = 1 ∧ taperDeriv A W x = 0 := by
  have hx' := abs_lt.1 hx
  have e1 : 1 < A - x / W := by
    have : x / W < A - 1 := (div_lt_iff₀ hW).2 hx'.2
    linarith
  have e2 : 1 < A + x / W := by
    have : -(A - 1) < x / W := (lt_div_iff₀ hW).2 (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · rw [taper, Real.smoothTransition.one_of_one_le e1.le,
      Real.smoothTransition.one_of_one_le e2.le, mul_one]
  · rw [taperDeriv, deriv_smoothTransition_of_one_lt e1, deriv_smoothTransition_of_one_lt e2]
    ring

/-- The taper is zero for `|x| ≥ A W`. -/
theorem taper_of_le_abs {A W x : ℝ} (hW : 0 < W) (hx : A * W ≤ |x|) : taper A W x = 0 := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have : A ≤ x / W := (le_div_iff₀ hW).2 hx
    rw [taper, Real.smoothTransition.zero_of_nonpos (x := A - x / W) (by linarith), zero_mul]
  · rw [abs_of_nonpos h0] at hx
    have : x / W ≤ -A := (div_le_iff₀ hW).2 (by linarith)
    rw [taper, Real.smoothTransition.zero_of_nonpos (x := A + x / W) (by linarith), mul_zero]

/-- The slope of the taper is at most `2 D / W`. -/
theorem abs_taperDeriv_le {D : ℝ} (hD : ∀ y, |deriv Real.smoothTransition y| ≤ D) {A W : ℝ}
    (hW : 0 < W) (x : ℝ) : |taperDeriv A W x| ≤ 2 * D / W := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  set s1 := Real.smoothTransition (A - x / W)
  set s2 := Real.smoothTransition (A + x / W)
  set d1 := deriv Real.smoothTransition (A - x / W)
  set d2 := deriv Real.smoothTransition (A + x / W)
  have hs1 : |s1| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (A - x / W)],
    Real.smoothTransition.le_one _⟩
  have hs2 : |s2| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (A + x / W)],
    Real.smoothTransition.le_one _⟩
  have e : taperDeriv A W x = (-(d1 * s2) + s1 * d2) / W := by
    simp only [taperDeriv, d1, d2, s1, s2]
    field_simp
    try ring
  rw [e, abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  calc |-(d1 * s2) + s1 * d2| ≤ |d1 * s2| + |s1 * d2| := by
        simpa using abs_add_le (-(d1 * s2)) (s1 * d2)
    _ = |d1| * |s2| + |s1| * |d2| := by rw [abs_mul, abs_mul]
    _ ≤ D * 1 + 1 * D := by
        gcongr
        · exact hD _
        · exact hD _
    _ = 2 * D := by ring

/-- The window is zero, and flat, for `|x| > R + 1`. -/
theorem window_of_lt_abs {R x : ℝ} (hx : R + 1 < |x|) : window R x = 0 ∧ windowDeriv R x = 0 := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have e : R + 1 - x < 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [window, Real.smoothTransition.zero_of_nonpos e.le, zero_mul]
    · rw [windowDeriv, deriv_smoothTransition_of_neg e, Real.smoothTransition.zero_of_nonpos e.le]
      ring
  · rw [abs_of_nonpos h0] at hx
    have e : x + R + 1 < 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [window, Real.smoothTransition.zero_of_nonpos (x := x + R + 1) e.le, mul_zero]
    · rw [windowDeriv, deriv_smoothTransition_of_neg e,
        Real.smoothTransition.zero_of_nonpos (x := x + R + 1) e.le]
      ring

/-- The shift profile lies in `[-M, M]`. -/
theorem abs_shiftProfile_le {M : ℝ} (hM : 0 ≤ M) (R x : ℝ) : |shiftProfile M R x| ≤ M := by
  have h0 := Real.smoothTransition.nonneg ((x + R) / (2 * R))
  have h1 := Real.smoothTransition.le_one ((x + R) / (2 * R))
  rw [shiftProfile, abs_le]
  constructor <;> nlinarith

/-- The tapered extension
`K (x, h) = x + β(h) (χ(x) (B (x, h) - x) + (1 - χ(x)) c(x) τ(x))`. -/
def levelExtCS (B : ℝ × ℝ → ℝ) (a b M R A W : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + heightProfile a b p.2 *
    (window R p.1 * (B p - p.1) + (1 - window R p.1) * (shiftProfile M R p.1 * taper A W p.1))

/-- The tapered extension of a smooth map is smooth. -/
theorem contDiff_levelExtCS {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (a b M R A W : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (levelExtCS B a b M R A W) := by
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => window R p.1 :=
    (contDiff_window R).comp contDiff_fst
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => shiftProfile M R p.1 :=
    (contDiff_shiftProfile M R).comp contDiff_fst
  have ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => taper A W p.1 :=
    (contDiff_taper A W).comp contDiff_fst
  have hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => heightProfile a b p.2 :=
    (contDiff_heightProfile a b).comp contDiff_snd
  exact contDiff_fst.add (hβ.mul ((hw.mul (hB.sub contDiff_fst)).add
    (((contDiff_const (c := (1 : ℝ))).sub hw).mul (hc.mul ht))))

/-- The slope of the tapered extension along a level. -/
theorem hasDerivAt_levelExtCS {B : ℝ × ℝ → ℝ} (hB : Differentiable ℝ B) (a b M R A W x h : ℝ) :
    HasDerivAt (fun x => levelExtCS B a b M R A W (x, h))
      (1 + heightProfile a b h * (window R x * (fderiv ℝ B (x, h) (1, 0) - 1) +
        (1 - window R x) * (shiftDeriv M R x * taper A W x +
          shiftProfile M R x * taperDeriv A W x) +
        windowDeriv R x * (B (x, h) - x - shiftProfile M R x * taper A W x))) x := by
  have hw := hasDerivAt_window R x
  have hBx := hasDerivAt_level hB x h
  have hc := (hasDerivAt_shiftProfile M R x).mul (hasDerivAt_taper A W x)
  have := (hasDerivAt_id' x).add (((hw.mul (hBx.sub (hasDerivAt_id' x))).add
    (((hasDerivAt_const x (1 : ℝ)).sub hw).mul hc)).const_mul (heightProfile a b h))
  have e : (fun x => levelExtCS B a b M R A W (x, h)) = fun y => y + heightProfile a b h *
      (window R y * (B (y, h) - y) + (1 - window R y) * (shiftProfile M R y * taper A W y)) :=
    rfl
  rw [e]
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- A smooth `B` with positive horizontal slope, equal to `x` outside the heights `[a, b]`, agrees
on the strip `|x| ≤ R` with a smooth `K` whose slope is bounded below by a positive constant,
which is `x` near the two planes, and which is `x` for `|x|` large. -/
theorem exists_levelExtension_cs {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (hpos : ∀ p, 0 < fderiv ℝ B p (1, 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hBid : ∀ x h, h ≤ a ∨ b ≤ h → B (x, h) = x) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K ∧
      (∃ m, 0 < m ∧ ∀ p, m ≤ fderiv ℝ K p (1, 0)) ∧
      (∀ x h, |x| ≤ R → K (x, h) = B (x, h)) ∧
      (∃ ε, 0 < ε ∧ ∀ x h, h < ε ∨ 1 - ε < h → K (x, h) = x) ∧
      ∃ L, ∀ x h, L ≤ |x| → K (x, h) = x := by
  set S : Set (ℝ × ℝ) := Icc (-R - 1) (R + 1) ×ˢ Icc 0 1 with hSdef
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS0 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hslope : Continuous fun p => fderiv ℝ B p (1, 0) :=
    (hB.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨p₀, -, hp₀⟩ := hS.exists_isMinOn ⟨_, hS0⟩ hslope.continuousOn
  set m₁ := fderiv ℝ B p₀ (1, 0)
  have hm₁ : 0 < m₁ := hpos p₀
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => B p - p.1) (hB.continuous.sub continuous_fst).continuousOn
  set M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ p ∈ S, |B p - p.1| ≤ M := fun p hp =>
    ((Real.norm_eq_abs _).symm.le.trans (hC p hp)).trans (le_max_left _ _)
  have hdiff := differentiable_of_top hB
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_smoothTransition_le
  set W := 4 * D * M + 1 with hWdef
  have hW : 0 < W := by positivity
  set A := (R + 2) / W + 1 with hAdef
  have hAW : (A - 1) * W = R + 2 := by
    rw [hAdef]
    field_simp
    try ring
  have hAW' : A * W = R + 2 + W := by
    rw [hAdef]
    field_simp
    try ring
  refine ⟨levelExtCS B a b M R A W, contDiff_levelExtCS hB a b M R A W,
    ⟨min (1 / 2) (min 1 m₁), lt_min (by norm_num) (lt_min one_pos hm₁), fun p => ?_⟩,
    fun x h hx => ?_, ⟨min (a / 2) ((1 - b) / 2), lt_min (by linarith) (by linarith),
      fun x h hh => ?_⟩, ⟨R + 2 + W, fun x h hx => ?_⟩⟩
  · obtain ⟨x, h⟩ := p
    rw [(hasDerivAt_level (differentiable_of_top (contDiff_levelExtCS hB a b M R A W)) x h).unique
      (hasDerivAt_levelExtCS hdiff a b M R A W x h)]
    obtain ⟨hβ0, hβ1⟩ := heightProfile_mem a b h
    obtain ⟨hw0, hw1⟩ := window_mem R x
    set β := heightProfile a b h
    set w := window R x
    rcases le_or_gt |x| (R + 1) with hxR | hxR
    ·
      obtain ⟨ht1, ht0⟩ := taper_of_abs_lt hW (show |x| < (A - 1) * W by rw [hAW]; linarith)
      simp only [ht1, ht0, mul_one, mul_zero, add_zero]
      refine le_trans (min_le_right _ _) ?_
      rcases eq_or_lt_of_le hβ0 with hβ | hβ
      · rw [← hβ]
        simp
      have hh : 0 ≤ h ∧ h ≤ 1 := by
        by_contra hcon
        have : h ≤ a / 2 ∨ (1 + b) / 2 ≤ h := by
          rcases not_and_or.1 hcon with h' | h'
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        exact hβ.ne' (heightProfile_of_out ha hb this)
      have hcd := shiftDeriv_nonneg hM hR x
      have hbend : 0 ≤ windowDeriv R x * (B (x, h) - x - shiftProfile M R x) := by
        refine windowDeriv_mul_nonneg hR (fun h1 h2 => ?_) (fun h1 h2 => ?_)
        · rw [shiftProfile_of_ge hR h1]
          have := hbound (x, h) ⟨⟨by linarith, h2⟩, hh⟩
          have := le_abs_self (B (x, h) - x)
          linarith
        · rw [shiftProfile_of_le hR h2]
          have := hbound (x, h) ⟨⟨h1, by linarith⟩, hh⟩
          have := neg_abs_le (B (x, h) - x)
          linarith
      have hwB : w * (m₁ - 1) ≤ w * (fderiv ℝ B (x, h) (1, 0) - 1) := by
        rcases eq_or_ne w 0 with hw | hw
        · rw [hw]; simp
        have hx := abs_lt_of_window_ne_zero hw
        rw [abs_lt] at hx
        have : m₁ ≤ fderiv ℝ B (x, h) (1, 0) :=
          hp₀ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hh⟩
        nlinarith
      have hQ : w * (m₁ - 1) ≤ w * (fderiv ℝ B (x, h) (1, 0) - 1) +
          (1 - w) * shiftDeriv M R x +
          windowDeriv R x * (B (x, h) - x - shiftProfile M R x) := by
        have : 0 ≤ (1 - w) * shiftDeriv M R x := mul_nonneg (by linarith) hcd
        linarith
      have hβw : β * w ≤ 1 := mul_le_one₀ hβ1 hw0 hw1
      have key : 1 + β * (w * (m₁ - 1)) ≤ 1 + β * (w * (fderiv ℝ B (x, h) (1, 0) - 1) +
          (1 - w) * shiftDeriv M R x +
          windowDeriv R x * (B (x, h) - x - shiftProfile M R x)) := by
        have := mul_le_mul_of_nonneg_left hQ hβ0
        linarith
      refine le_trans ?_ key
      rcases le_total 1 m₁ with h1 | h1
      · have : 0 ≤ β * (w * (m₁ - 1)) := mul_nonneg hβ0 (mul_nonneg hw0 (by linarith))
        have := min_le_left 1 m₁
        linarith
      · have : β * (w * (m₁ - 1)) = (β * w) * (m₁ - 1) := by ring
        have h2 : (β * w) * (m₁ - 1) ≥ 1 * (m₁ - 1) :=
          mul_le_mul_of_nonpos_right hβw (by linarith)
        have := min_le_right 1 m₁
        linarith
    ·
      obtain ⟨hw, hw'⟩ := window_of_lt_abs hxR
      have hwx : w = 0 := hw
      rw [hwx, hw']
      refine le_trans (min_le_left _ _) ?_
      have hcd := shiftDeriv_nonneg hM hR x
      have htm := taper_mem A W x
      have hc := abs_shiftProfile_le hM R x
      have htd := abs_taperDeriv_le hD (A := A) hW x
      have hprod : |shiftProfile M R x * taperDeriv A W x| ≤ M * (2 * D / W) := by
        rw [abs_mul]
        exact mul_le_mul hc htd (abs_nonneg _) hM
      have hsmall : M * (2 * D / W) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hW, hWdef]
        nlinarith
      have h1 : -(1 / 2) ≤ shiftProfile M R x * taperDeriv A W x := by
        have := neg_abs_le (shiftProfile M R x * taperDeriv A W x)
        linarith
      have h2 : 0 ≤ shiftDeriv M R x * taper A W x := mul_nonneg hcd htm.1
      have h3 : β * (shiftDeriv M R x * taper A W x + shiftProfile M R x * taperDeriv A W x) ≥
          -(1 / 2) := by
        rcases le_total 0 (shiftDeriv M R x * taper A W x +
          shiftProfile M R x * taperDeriv A W x) with h4 | h4
        · have := mul_nonneg hβ0 h4
          linarith
        · have : β * (shiftDeriv M R x * taper A W x + shiftProfile M R x * taperDeriv A W x) ≥
              1 * (shiftDeriv M R x * taper A W x + shiftProfile M R x * taperDeriv A W x) :=
            mul_le_mul_of_nonpos_right hβ1 h4
          linarith
      have e : 1 + β * (0 * (fderiv ℝ B (x, h) (1, 0) - 1) +
          (1 - 0) * (shiftDeriv M R x * taper A W x + shiftProfile M R x * taperDeriv A W x) +
          0 * (B (x, h) - x - shiftProfile M R x * taper A W x)) =
          1 + β * (shiftDeriv M R x * taper A W x + shiftProfile M R x * taperDeriv A W x) := by
        ring
      rw [e]
      linarith
  · have hx' : |x| < (A - 1) * W := by rw [hAW]; linarith
    simp only [levelExtCS]
    rw [window_of_abs_le hx]
    by_cases hmem : a ≤ h ∧ h ≤ b
    · rw [heightProfile_of_mem ha hb hmem.1 hmem.2]
      ring
    · have : h ≤ a ∨ b ≤ h := by
        rcases not_and_or.1 hmem with h' | h'
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [hBid x h this]
      ring
  · have h1 := min_le_left (a / 2) ((1 - b) / 2)
    have h2 := min_le_right (a / 2) ((1 - b) / 2)
    have : h ≤ a / 2 ∨ (1 + b) / 2 ≤ h := by
      rcases hh with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp only [levelExtCS]
    rw [heightProfile_of_out ha hb this]
    ring
  · have hxR : R + 1 < |x| := by linarith
    simp only [levelExtCS]
    rw [(window_of_lt_abs hxR).1, taper_of_le_abs hW (by rw [hAW']; exact hx)]
    ring

end TangleStacking
