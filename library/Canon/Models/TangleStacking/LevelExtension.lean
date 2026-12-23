import Canon.Models.TangleStacking.LevelMap
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The smooth transition has a derivative everywhere. -/
theorem hasDerivAt_smoothTransition (y : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) y).hasDerivAt

/-- The derivative of the smooth transition is nonnegative. -/
theorem deriv_smoothTransition_nonneg (y : ℝ) : 0 ≤ deriv Real.smoothTransition y :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- The smooth transition is flat above one. -/
theorem deriv_smoothTransition_of_one_lt {y : ℝ} (hy : 1 < y) :
    deriv Real.smoothTransition y = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hy] with z hz using Real.smoothTransition.one_of_one_le hz.le
  rw [this.deriv_eq]
  exact deriv_const y 1

/-- The smooth transition is flat below zero. -/
theorem deriv_smoothTransition_of_neg {y : ℝ} (hy : y < 0) :
    deriv Real.smoothTransition y = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hy] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
  rw [this.deriv_eq]
  exact deriv_const y 0

/-- The window `χ`: one on `[-R, R]`, zero outside `[-R - 1, R + 1]`. -/
def window (R x : ℝ) : ℝ := Real.smoothTransition (R + 1 - x) * Real.smoothTransition (x + R + 1)

/-- The derivative of the window. -/
def windowDeriv (R x : ℝ) : ℝ :=
  -deriv Real.smoothTransition (R + 1 - x) * Real.smoothTransition (x + R + 1) +
    Real.smoothTransition (R + 1 - x) * deriv Real.smoothTransition (x + R + 1)

/-- The window is smooth. -/
theorem contDiff_window (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (window R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const))

/-- The window has derivative `windowDeriv`. -/
theorem hasDerivAt_window (R x : ℝ) : HasDerivAt (window R) (windowDeriv R x) x := by
  have h1 : HasDerivAt (fun x => Real.smoothTransition (R + 1 - x))
      (deriv Real.smoothTransition (R + 1 - x) * (-1)) x :=
    (hasDerivAt_smoothTransition _).comp x ((hasDerivAt_id' x).const_sub (R + 1))
  have h2 : HasDerivAt (fun x => Real.smoothTransition (x + R + 1))
      (deriv Real.smoothTransition (x + R + 1) * 1) x :=
    (hasDerivAt_smoothTransition _).comp x (((hasDerivAt_id' x).add_const R).add_const 1)
  have h3 := h1.mul h2
  have e : windowDeriv R x = deriv Real.smoothTransition (R + 1 - x) * (-1) *
      Real.smoothTransition (x + R + 1) + Real.smoothTransition (R + 1 - x) *
      (deriv Real.smoothTransition (x + R + 1) * 1) := by
    simp only [windowDeriv]
    ring
  rw [e]
  exact h3

/-- The window lies in `[0, 1]`. -/
theorem window_mem (R x : ℝ) : 0 ≤ window R x ∧ window R x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The window is one on `[-R, R]`. -/
theorem window_of_abs_le {R x : ℝ} (hx : |x| ≤ R) : window R x = 1 := by
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  simp only [window]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Where the window is not zero, `|x| < R + 1`. -/
theorem abs_lt_of_window_ne_zero {R x : ℝ} (hx : window R x ≠ 0) : |x| < R + 1 := by
  rw [abs_lt]
  constructor
  · by_contra h
    apply hx
    simp only [window]
    rw [Real.smoothTransition.zero_of_nonpos (show x + R + 1 ≤ 0 by linarith), mul_zero]
  · by_contra h
    apply hx
    simp only [window]
    rw [Real.smoothTransition.zero_of_nonpos (show R + 1 - x ≤ 0 by linarith), zero_mul]

/-- The bending term `χ' D` is nonnegative when `D ≤ 0` where the window falls (`x ∈ [R, R + 1]`)
and `D ≥ 0` where it rises (`x ∈ [-R - 1, -R]`). -/
theorem windowDeriv_mul_nonneg {R : ℝ} (hR : 0 < R) {x D : ℝ}
    (hright : R ≤ x → x ≤ R + 1 → D ≤ 0) (hleft : -R - 1 ≤ x → x ≤ -R → 0 ≤ D) :
    0 ≤ windowDeriv R x * D := by
  simp only [windowDeriv]
  rcases le_total 0 x with hx | hx
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ x + R + 1 by linarith),
      deriv_smoothTransition_of_one_lt (show 1 < x + R + 1 by linarith)]
    rcases lt_or_ge x R with h1 | h1
    · rw [deriv_smoothTransition_of_one_lt (show 1 < R + 1 - x by linarith)]
      simp
    rcases lt_or_ge (R + 1) x with h2 | h2
    · rw [deriv_smoothTransition_of_neg (show R + 1 - x < 0 by linarith)]
      simp
    have hd := deriv_smoothTransition_nonneg (R + 1 - x)
    have hD := hright h1 h2
    nlinarith
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ R + 1 - x by linarith),
      deriv_smoothTransition_of_one_lt (show 1 < R + 1 - x by linarith)]
    rcases lt_or_ge (-R) x with h1 | h1
    · rw [deriv_smoothTransition_of_one_lt (show 1 < x + R + 1 by linarith)]
      simp
    rcases lt_or_ge x (-R - 1) with h2 | h2
    · rw [deriv_smoothTransition_of_neg (show x + R + 1 < 0 by linarith)]
      simp
    have hd := deriv_smoothTransition_nonneg (x + R + 1)
    have hD := hleft h2 h1
    nlinarith

/-- The shift profile `c`: `-M` left of `-R`, `M` right of `R`, nondecreasing. -/
def shiftProfile (M R x : ℝ) : ℝ := M * (2 * Real.smoothTransition ((x + R) / (2 * R)) - 1)

/-- The derivative of the shift profile. -/
def shiftDeriv (M R x : ℝ) : ℝ :=
  M * (2 * (deriv Real.smoothTransition ((x + R) / (2 * R)) * (1 / (2 * R))))

/-- The shift profile is smooth. -/
theorem contDiff_shiftProfile (M R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftProfile M R) :=
  contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const)

/-- The shift profile has derivative `shiftDeriv`. -/
theorem hasDerivAt_shiftProfile (M R x : ℝ) :
    HasDerivAt (shiftProfile M R) (shiftDeriv M R x) x := by
  have h1 : HasDerivAt (fun x => Real.smoothTransition ((x + R) / (2 * R)))
      (deriv Real.smoothTransition ((x + R) / (2 * R)) * (1 / (2 * R))) x :=
    (hasDerivAt_smoothTransition _).comp x (((hasDerivAt_id' x).add_const R).div_const _)
  exact ((h1.const_mul 2).sub_const 1).const_mul M

/-- The shift profile is `M` right of `R`. -/
theorem shiftProfile_of_ge {M R x : ℝ} (hR : 0 < R) (hx : R ≤ x) : shiftProfile M R x = M := by
  simp only [shiftProfile]
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))]
  ring

/-- The shift profile is `-M` left of `-R`. -/
theorem shiftProfile_of_le {M R x : ℝ} (hR : 0 < R) (hx : x ≤ -R) : shiftProfile M R x = -M := by
  simp only [shiftProfile]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))]
  ring

/-- The shift profile is nondecreasing for `M ≥ 0`. -/
theorem shiftDeriv_nonneg {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (x : ℝ) : 0 ≤ shiftDeriv M R x := by
  have hd := deriv_smoothTransition_nonneg ((x + R) / (2 * R))
  have : 0 ≤ 1 / (2 * R) := by positivity
  simp only [shiftDeriv]
  positivity

/-- The height profile: one on `[a, b]`, zero below `a / 2` and above `(1 + b) / 2`. -/
def heightProfile (a b h : ℝ) : ℝ :=
  Real.smoothTransition ((h - a / 2) / (a / 2)) *
    Real.smoothTransition (((1 + b) / 2 - h) / ((1 - b) / 2))

/-- The height profile is smooth. -/
theorem contDiff_heightProfile (a b : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (heightProfile a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The height profile lies in `[0, 1]`. -/
theorem heightProfile_mem (a b h : ℝ) : 0 ≤ heightProfile a b h ∧ heightProfile a b h ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The height profile is one on `[a, b]`. -/
theorem heightProfile_of_mem {a b h : ℝ} (ha : 0 < a) (hb : b < 1) (h1 : a ≤ h) (h2 : h ≤ b) :
    heightProfile a b h = 1 := by
  simp only [heightProfile]
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith)), mul_one]

/-- The height profile is zero below `a / 2` and above `(1 + b) / 2`. -/
theorem heightProfile_of_out {a b h : ℝ} (ha : 0 < a) (hb : b < 1)
    (hh : h ≤ a / 2 ∨ (1 + b) / 2 ≤ h) : heightProfile a b h = 0 := by
  simp only [heightProfile]
  rcases hh with hh | hh
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := ((1 + b) / 2 - h) / ((1 - b) / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- The extension `K (x, h) = x + β(h) (χ(x) (B (x, h) - x) + (1 - χ(x)) c(x))`. -/
def levelExt (B : ℝ × ℝ → ℝ) (a b M R : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + heightProfile a b p.2 *
    (window R p.1 * (B p - p.1) + (1 - window R p.1) * shiftProfile M R p.1)

/-- The extension of a smooth map is smooth. -/
theorem contDiff_levelExt {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (a b M R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (levelExt B a b M R) := by
  have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => window R p.1 :=
    (contDiff_window R).comp contDiff_fst
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => shiftProfile M R p.1 :=
    (contDiff_shiftProfile M R).comp contDiff_fst
  have hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => heightProfile a b p.2 :=
    (contDiff_heightProfile a b).comp contDiff_snd
  exact contDiff_fst.add (hβ.mul ((hw.mul (hB.sub contDiff_fst)).add
    (((contDiff_const (c := (1 : ℝ))).sub hw).mul hc)))

/-- The slope of the extension along a level. -/
theorem hasDerivAt_levelExt {B : ℝ × ℝ → ℝ} (hB : Differentiable ℝ B) (a b M R x h : ℝ) :
    HasDerivAt (fun x => levelExt B a b M R (x, h))
      (1 + heightProfile a b h * (window R x * (fderiv ℝ B (x, h) (1, 0) - 1) +
        (1 - window R x) * shiftDeriv M R x +
        windowDeriv R x * (B (x, h) - x - shiftProfile M R x))) x := by
  have hw := hasDerivAt_window R x
  have hBx := hasDerivAt_level hB x h
  have hc := hasDerivAt_shiftProfile M R x
  have := (hasDerivAt_id' x).add (((hw.mul (hBx.sub (hasDerivAt_id' x))).add
    (((hasDerivAt_const x (1 : ℝ)).sub hw).mul hc)).const_mul (heightProfile a b h))
  have e : (fun x => levelExt B a b M R (x, h)) = fun y => y + heightProfile a b h *
      (window R y * (B (y, h) - y) + (1 - window R y) * shiftProfile M R y) := rfl
  rw [e]
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- A smooth `B` with positive horizontal slope, equal to `x` outside the heights `[a, b]`, agrees
on the strip `|x| ≤ R` with a smooth `K` whose slope is bounded below by a positive constant and
which is `x` near the two planes. -/
theorem exists_levelExtension {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (hpos : ∀ p, 0 < fderiv ℝ B p (1, 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hBid : ∀ x h, h ≤ a ∨ b ≤ h → B (x, h) = x) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K ∧
      (∃ m, 0 < m ∧ ∀ p, m ≤ fderiv ℝ K p (1, 0)) ∧
      (∀ x h, |x| ≤ R → K (x, h) = B (x, h)) ∧
      ∃ ε, 0 < ε ∧ ∀ x h, h < ε ∨ 1 - ε < h → K (x, h) = x := by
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
  refine ⟨levelExt B a b M R, contDiff_levelExt hB a b M R, ⟨min 1 m₁, lt_min one_pos hm₁,
    fun p => ?_⟩, fun x h hx => ?_, ⟨min (a / 2) ((1 - b) / 2), lt_min (by linarith)
      (by linarith), fun x h hh => ?_⟩⟩
  · obtain ⟨x, h⟩ := p
    rw [(hasDerivAt_level (differentiable_of_top (contDiff_levelExt hB a b M R)) x h).unique
      (hasDerivAt_levelExt hdiff a b M R x h)]
    obtain ⟨hβ0, hβ1⟩ := heightProfile_mem a b h
    obtain ⟨hw0, hw1⟩ := window_mem R x
    set β := heightProfile a b h
    set w := window R x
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
    have hQ : w * (m₁ - 1) ≤ w * (fderiv ℝ B (x, h) (1, 0) - 1) + (1 - w) * shiftDeriv M R x +
        windowDeriv R x * (B (x, h) - x - shiftProfile M R x) := by
      have : 0 ≤ (1 - w) * shiftDeriv M R x := mul_nonneg (by linarith) hcd
      linarith
    have hβw : β * w ≤ 1 := mul_le_one₀ hβ1 hw0 hw1
    have hβw0 : 0 ≤ β * w := mul_nonneg hβ0 hw0
    have key : 1 + β * (w * (m₁ - 1)) ≤ 1 + β * (w * (fderiv ℝ B (x, h) (1, 0) - 1) +
        (1 - w) * shiftDeriv M R x + windowDeriv R x * (B (x, h) - x - shiftProfile M R x)) := by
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
  · simp only [levelExt]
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
    simp only [levelExt]
    rw [heightProfile_of_out ha hb this]
    ring

end TangleStacking
