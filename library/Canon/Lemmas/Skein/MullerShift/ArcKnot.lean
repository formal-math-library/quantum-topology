/-
The closing piece of the knot of an arc, in coordinates.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closing an arc next to the boundary

In coordinates `(z, c)` the two ends of an arc are curves `G`, on `[0, t₁]` and on `[1 - t₁, 1]`,
along which `c` increases, which leave the segment `{0} × [0, 1]` into `0 < re z`.  On the
parameters `(1 - t₁, 1 + t₁)`, the two ends are joined by a smooth curve `(zg, cg)` with `cg`
increasing: it is `G` up to `1 - tb` and from `1 + tb` on, and between these it runs closer than
`η` to the segment, above the ends of the arc.  Where it leaves an end it differs from it by a
positive real number only.  So it is a graph `z = ℓg c` above the graph `ℓ` of the arc.

## Main statement

* `Skein.exists_arcClosing`: the curve.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein

/-- A curve `(zg, cg)` on `(1 - t₁, 1 + t₁)` closing the ends `G` of an arc, with its graph `ℓg`
over `[cA, cB]` and the inverse `τg` of `cg` there. -/
structure IsArcClosing (G : ℝ → ℂ × ℝ) (t₁ tb tA η : ℝ) (ℓ ℓg : ℝ → ℂ) (zg : ℝ → ℂ)
    (cg τg : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun τ => (zg τ, cg τ)) (Ioo (1 - t₁) (1 + t₁))
  deriv_pos : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), 0 < deriv cg τ
  re_pos : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), 0 < (zg τ).re
  left : ∀ τ ∈ Ioc (1 - t₁) (1 - tb), (zg τ, cg τ) = G τ
  right : ∀ τ ∈ Ico (1 + tb) (1 + t₁), (zg τ, cg τ) = G (τ - 1)
  leg_left : ∀ τ ∈ Ioc (1 - tb) (1 - 3 * tb / 4),
    cg τ = (G τ).2 ∧ (zg τ).im = (G τ).1.im ∧ (G τ).1.re < (zg τ).re
  leg_right : ∀ τ ∈ Ico (1 + 3 * tb / 4) (1 + tb),
    cg τ = (G (τ - 1)).2 ∧ (zg τ).im = (G (τ - 1)).1.im ∧ (G (τ - 1)).1.re < (zg τ).re
  small : ∀ τ ∈ Icc (1 - tb) (1 + tb), ‖zg τ‖ ≤ η
  inv_apply : ∀ τ ∈ Icc (1 - tA) (1 + tA), τg (cg τ) = τ
  apply_inv : ∀ c ∈ Icc (G (1 - tA)).2 (G tA).2,
    τg c ∈ Icc (1 - tA) (1 + tA) ∧ cg (τg c) = c
  continuous_graph : Continuous ℓg
  graph : ∀ c ∈ Icc (G (1 - tA)).2 (G tA).2, ℓg c = zg (τg c)
  graph_out : ∀ c, c ≤ (G (1 - tA)).2 ∨ (G tA).2 ≤ c → ℓg c = ℓ c
  apart : ∀ τ ∈ Ioo (1 - tb) (1 + tb), (ℓ (cg τ)).re < (zg τ).re
  above : ∀ c, ℓg c ≠ ℓ c → (ℓ c).re < (ℓg c).re ∧ ‖ℓg c - ℓ c‖ ≤ η

/-- A cutoff which is `1` up to `u` and `0` from `v` on. -/
private def fall (u v τ : ℝ) : ℝ :=
  Real.smoothTransition ((v - τ) / (v - u))

private theorem contDiff_fall (u v : ℝ) : ContDiff ℝ ∞ (fall u v) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private theorem fall_mem (u v τ : ℝ) : fall u v τ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem fall_eq_one {u v τ : ℝ} (huv : u < v) (h : τ ≤ u) : fall u v τ = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 huv)).2 (by linarith))

private theorem fall_eq_zero {u v τ : ℝ} (huv : u < v) (h : v ≤ τ) : fall u v τ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem fall_lt_one {u v τ : ℝ} (huv : u < v) (h : u < τ) : fall u v τ < 1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (sub_pos.2 huv)).2 (by linarith))

/-- A convex combination of a complex number with a real one, in each coordinate apart. -/
private def blend (p q η : ℝ) (z : ℂ) : ℂ :=
  ((p * z.re + (1 - p) * η : ℝ) : ℂ) + ((q * z.im : ℝ) : ℂ) * Complex.I

private theorem norm_blend_le {p q η r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hη : 0 ≤ η) (hηr : η ≤ 2 * r) : ‖blend p q η z‖ ≤ 3 * r := by
  have h1 : |p * z.re + (1 - p) * η| ≤ 2 * r := by
    have hre := (Complex.abs_re_le_norm z).trans hz
    rw [abs_le] at hre ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hηr (sub_nonneg.2 hp.2),
      mul_le_mul_of_nonneg_left hre.1 hp.1, mul_le_mul_of_nonneg_left hre.2 hp.1,
      mul_nonneg (sub_nonneg.2 hp.2) hη, mul_le_mul_of_nonneg_right hp.2 ((norm_nonneg z).trans hz)]
  have h2 : |q * z.im| ≤ r := by
    rw [abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans ((Complex.abs_im_le_norm z).trans hz)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

/-- **The closing curve.** -/
theorem exists_arcClosing {G : ℝ → ℂ × ℝ} {ℓ : ℝ → ℂ} {t₁ tA η : ℝ} (htA : 0 < tA)
    (htA1 : tA < t₁) (ht₁ : t₁ ≤ 1 / 4) (hη : 0 < η)
    (hs₀ : ContDiffOn ℝ ∞ G (Ioo 0 t₁)) (hs₁ : ContDiffOn ℝ ∞ G (Ioo (1 - t₁) 1))
    (hc₀ : ContinuousOn G (Icc 0 t₁)) (hc₁ : ContinuousOn G (Icc (1 - t₁) 1))
    (hd₀ : ∀ t ∈ Ioo 0 t₁, 0 < deriv (fun t => (G t).2) t)
    (hd₁ : ∀ t ∈ Ioo (1 - t₁) 1, 0 < deriv (fun t => (G t).2) t)
    (he₀ : G 0 = (0, 1)) (he₁ : G 1 = (0, 0))
    (hr₀ : ∀ t ∈ Ioc 0 t₁, 0 < (G t).1.re) (hr₁ : ∀ t ∈ Ico (1 - t₁) 1, 0 < (G t).1.re)
    (hℓ : Continuous ℓ) (hℓ0 : ∀ u ∈ Icc (0 : ℝ) 1, ℓ u = 0)
    (hgraph : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → ℓ (G t).2 = (G t).1) :
    ∃ (tb : ℝ) (ℓg zg : ℝ → ℂ) (cg τg : ℝ → ℝ), 0 < tb ∧ tb < tA ∧
      IsArcClosing G t₁ tb tA η ℓ ℓg zg cg τg := by
  classical
  have hm₀ : StrictMonoOn (fun t => (G t).2) (Icc 0 t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_snd.comp_continuousOn hc₀)
      (by rw [interior_Icc]; exact hd₀)
  have hm₁ : StrictMonoOn (fun t => (G t).2) (Icc (1 - t₁) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_snd.comp_continuousOn hc₁)
      (by rw [interior_Icc]; exact hd₁)
  -- the ends are close to the segment near the end parameters
  set r := η / 8
  have hr : 0 < r := by positivity
  obtain ⟨ε₀, hε₀, hnear₀⟩ := Metric.continuousWithinAt_iff.1
    ((continuous_fst.comp_continuousOn hc₀) 0 ⟨le_rfl, by linarith⟩) r hr
  obtain ⟨ε₁, hε₁, hnear₁⟩ := Metric.continuousWithinAt_iff.1
    ((continuous_fst.comp_continuousOn hc₁) 1 ⟨by linarith, le_rfl⟩) r hr
  obtain ⟨tb, htb, htbA, htb0, htb1⟩ : ∃ tb, 0 < tb ∧ tb < tA ∧ tb < ε₀ ∧ tb < ε₁ := by
    have hpos : 0 < min tA (min ε₀ ε₁) := lt_min htA (lt_min hε₀ hε₁)
    exact ⟨min tA (min ε₀ ε₁) / 2, by linarith, by linarith [min_le_left tA (min ε₀ ε₁)],
      by linarith [min_le_right tA (min ε₀ ε₁), min_le_left ε₀ ε₁],
      by linarith [min_le_right tA (min ε₀ ε₁), min_le_right ε₀ ε₁]⟩
  have hsmall₀ : ∀ t ∈ Icc 0 tb, ‖(G t).1‖ ≤ r := by
    intro t ht
    have := hnear₀ (x := t) ⟨ht.1, by linarith [ht.2]⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
    simp only [Function.comp_apply, he₀, dist_zero_right] at this
    exact this.le
  have hsmall₁ : ∀ t ∈ Icc (1 - tb) 1, ‖(G t).1‖ ≤ r := by
    intro t ht
    have := hnear₁ (x := t) ⟨by linarith [ht.1], ht.2⟩
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])
    simp only [Function.comp_apply, he₁, dist_zero_right] at this
    exact this.le
  -- the second coordinate
  have hval₀ : ∀ t ∈ Ioc 0 t₁, 1 < (G t).2 := fun t ht => by
    have := hm₀ ⟨le_rfl, ht.1.le.trans ht.2⟩ (Ioc_subset_Icc_self ht) ht.1
    simpa [he₀] using this
  have hval₁ : ∀ t ∈ Ico (1 - t₁) 1, (G t).2 < 0 := fun t ht => by
    have := hm₁ (Ico_subset_Icc_self ht) ⟨ht.1.trans ht.2.le, le_rfl⟩ ht.2
    simpa [he₁] using this
  set pa := 1 - tb / 2
  set pb := 1 + tb / 2
  have hat : ∀ τ ∈ Ioo (1 - t₁) 1, ContDiffAt ℝ ∞ (fun τ => (G τ).2) τ := fun τ hτ =>
    (contDiff_snd.comp_contDiffOn hs₁).contDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hat' : ∀ τ ∈ Ioo 1 (1 + t₁), ContDiffAt ℝ ∞ (fun τ => (G (τ - 1)).2) τ := fun τ hτ =>
    ContDiffAt.comp (g := fun t => (G t).2) τ ((contDiff_snd.comp_contDiffOn hs₀).contDiffAt
      (isOpen_Ioo.mem_nhds (x := τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
      (contDiffAt_id.sub contDiffAt_const)
  have hpaI : pa ∈ Ioo (1 - t₁) 1 := ⟨by simp only [pa]; linarith, by simp only [pa]; linarith⟩
  have hpbI : pb ∈ Ioo 1 (1 + t₁) := ⟨by simp only [pb]; linarith, by simp only [pb]; linarith⟩
  have hdshift : ∀ τ, deriv (fun τ => (G (τ - 1)).2) τ = deriv (fun t => (G t).2) (τ - 1) :=
    fun τ => deriv_comp_sub_const (fun t => (G t).2) 1 τ
  obtain ⟨φ, hφ, hφd, hφa, hφb⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show pa < pb by simp only [pa, pb]; linarith)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hpaI) hat)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hpbI) hat')
    (by linarith [hval₁ pa ⟨by linarith [hpaI.1], hpaI.2⟩,
      hval₀ (pb - 1) ⟨by linarith [hpbI.1], by linarith [hpbI.2]⟩])
    (hd₁ pa hpaI) (by
      rw [hdshift]
      exact hd₀ (pb - 1) ⟨by linarith [hpbI.1], by linarith [hpbI.2]⟩)
  let cg : ℝ → ℝ := fun τ => if τ ≤ pa then (G τ).2 else if τ < pb then φ τ else (G (τ - 1)).2
  have hcl : ∀ τ, τ ≤ pa → cg τ = (G τ).2 := fun τ h => if_pos h
  have hcr : ∀ τ, pb ≤ τ → cg τ = (G (τ - 1)).2 := fun τ h => by
    show (if τ ≤ pa then _ else _) = _
    rw [if_neg (by simp only [pa, pb] at h ⊢; linarith), if_neg (not_lt.2 h)]
  have hcloc : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), ContDiffAt ℝ ∞ cg τ ∧ 0 < deriv cg τ := by
    intro τ hτ
    have hpp : pa < pb := by simp only [pa, pb]; linarith
    rcases lt_trichotomy τ pa with h | rfl | h
    · have he : cg =ᶠ[𝓝 τ] fun τ => (G τ).2 :=
        eventually_of_mem (isOpen_Iio.mem_nhds h) fun u (hu : u < pa) => hcl u hu.le
      have hτI : τ ∈ Ioo (1 - t₁) 1 := ⟨hτ.1, h.trans hpaI.2⟩
      exact ⟨(hat τ hτI).congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hd₁ τ hτI⟩
    · have he : cg =ᶠ[𝓝 pa] φ := by
        filter_upwards [hφa, isOpen_Iio.mem_nhds hpp] with u hu (hub : u < pb)
        by_cases h : u ≤ pa
        · rw [hcl u h, hu]
        · show (if u ≤ pa then _ else _) = _
          rw [if_neg h, if_pos hub]
      exact ⟨hφ.contDiffAt.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hφd _⟩
    rcases lt_trichotomy τ pb with h' | rfl | h'
    · have he : cg =ᶠ[𝓝 τ] φ := by
        filter_upwards [isOpen_Ioo.mem_nhds (show τ ∈ Ioo pa pb from ⟨h, h'⟩)] with u hu
        show (if u ≤ pa then _ else _) = _
        rw [if_neg (not_le.2 hu.1), if_pos hu.2]
      exact ⟨hφ.contDiffAt.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hφd _⟩
    · have he : cg =ᶠ[𝓝 pb] φ := by
        filter_upwards [hφb, isOpen_Ioi.mem_nhds hpp] with u hu (hua : pa < u)
        show (if u ≤ pa then _ else _) = _
        rw [if_neg (not_le.2 hua)]
        split_ifs
        · rfl
        · exact hu.symm
      exact ⟨hφ.contDiffAt.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact hφd _⟩
    · have he : cg =ᶠ[𝓝 τ] fun τ => (G (τ - 1)).2 :=
        eventually_of_mem (isOpen_Ioi.mem_nhds h') fun u (hu : pb < u) => hcr u hu.le
      have hτI : τ ∈ Ioo 1 (1 + t₁) := ⟨hpbI.1.trans h', hτ.2⟩
      refine ⟨(hat' τ hτI).congr_of_eventuallyEq he, ?_⟩
      rw [he.deriv_eq, hdshift]
      exact hd₀ _ ⟨by linarith [hτI.1], by linarith [hτI.2]⟩
  -- the first coordinate
  set η' := η / 4
  let p₁ : ℝ → ℝ := fall (1 - tb) (1 - 5 * tb / 8)
  let q₁ : ℝ → ℝ := fall (1 - 5 * tb / 8) (1 - tb / 4)
  let p₀ : ℝ → ℝ := fun τ => fall (1 - tb) (1 - 5 * tb / 8) (2 - τ)
  let q₀ : ℝ → ℝ := fun τ => fall (1 - 5 * tb / 8) (1 - tb / 4) (2 - τ)
  let zg : ℝ → ℂ := fun τ => if τ ≤ 1 then blend (p₁ τ) (q₁ τ) η' (G τ).1
    else blend (p₀ τ) (q₀ τ) η' (G (τ - 1)).1
  have hflat : ∀ τ ∈ Ioo (1 - tb / 4) (1 + tb / 4), zg τ = (η' : ℂ) := by
    intro τ hτ
    show (if τ ≤ 1 then _ else _) = _
    split_ifs with h
    · simp [blend, p₁, q₁, fall_eq_zero (show 1 - tb < 1 - 5 * tb / 8 by linarith)
        (by linarith [hτ.1] : 1 - 5 * tb / 8 ≤ τ),
        fall_eq_zero (show 1 - 5 * tb / 8 < 1 - tb / 4 by linarith) hτ.1.le]
    · simp [blend, p₀, q₀, fall_eq_zero (show 1 - tb < 1 - 5 * tb / 8 by linarith)
        (by linarith [hτ.2] : 1 - 5 * tb / 8 ≤ 2 - τ),
        fall_eq_zero (show 1 - 5 * tb / 8 < 1 - tb / 4 by linarith)
          (by linarith [hτ.2] : 1 - tb / 4 ≤ 2 - τ)]
  have hblend : ∀ {p q : ℝ → ℝ} {Z : ℝ → ℂ} {τ : ℝ}, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
      ContDiffAt ℝ ∞ Z τ → ContDiffAt ℝ ∞ (fun τ => blend (p τ) (q τ) η' (Z τ)) τ :=
    fun hp hq hZ => (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((hp.contDiffAt.mul (Complex.reCLM.contDiff.contDiffAt.comp _ hZ)).add
        ((contDiffAt_const.sub hp.contDiffAt).mul contDiffAt_const))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (hq.contDiffAt.mul (Complex.imCLM.contDiff.contDiffAt.comp _ hZ))).mul contDiffAt_const)
  have hzloc : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), ContDiffAt ℝ ∞ zg τ := by
    intro τ hτ
    rcases lt_trichotomy τ 1 with h | rfl | h
    · refine ContDiffAt.congr_of_eventuallyEq
          (hblend (p := p₁) (q := q₁) (Z := fun τ => (G τ).1) (contDiff_fall _ _)
          (contDiff_fall _ _)
        ((contDiff_fst.comp_contDiffOn hs₁).contDiffAt
          (isOpen_Ioo.mem_nhds (show τ ∈ Ioo (1 - t₁) 1 from ⟨hτ.1, h⟩)))) ?_
      exact eventually_of_mem (isOpen_Iio.mem_nhds h) fun u (hu : u < 1) => if_pos hu.le
    · exact (contDiffAt_const (c := (η' : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hflat)
    · refine ContDiffAt.congr_of_eventuallyEq (hblend (p := p₀) (q := q₀)
        (Z := fun τ => (G (τ - 1)).1)
        ((contDiff_fall _ _).comp (contDiff_const.sub contDiff_id))
        ((contDiff_fall _ _).comp (contDiff_const.sub contDiff_id))
        (ContDiffAt.comp (g := fun t => (G t).1) τ ((contDiff_fst.comp_contDiffOn hs₀).contDiffAt
          (isOpen_Ioo.mem_nhds (show τ - 1 ∈ Ioo 0 t₁ from ⟨by linarith, by linarith [hτ.2]⟩)))
          (contDiffAt_id.sub contDiffAt_const))) ?_
      exact eventually_of_mem (isOpen_Ioi.mem_nhds h) fun u (hu : 1 < u) => if_neg (not_le.2 hu)
  have hzl : ∀ τ, τ ≤ 1 - 5 * tb / 8 → zg τ = blend (p₁ τ) 1 η' (G τ).1 := fun τ h => by
    show (if τ ≤ 1 then _ else _) = _
    rw [if_pos (by linarith)]
    simp only [q₁, fall_eq_one (show 1 - 5 * tb / 8 < 1 - tb / 4 by linarith) h]
  have hzr : ∀ τ, 1 + 5 * tb / 8 ≤ τ → zg τ = blend (p₀ τ) 1 η' (G (τ - 1)).1 := fun τ h => by
    show (if τ ≤ 1 then _ else _) = _
    rw [if_neg (by linarith)]
    simp only [q₀, fall_eq_one (show 1 - 5 * tb / 8 < 1 - tb / 4 by linarith)
      (by linarith : 2 - τ ≤ 1 - 5 * tb / 8)]
  have hleft : ∀ τ, τ ≤ 1 - tb → zg τ = (G τ).1 := fun τ h => by
    rw [hzl τ (by linarith)]
    simp only [p₁, fall_eq_one (show 1 - tb < 1 - 5 * tb / 8 by linarith) h]
    exact Complex.ext (by simp [blend]) (by simp [blend])
  have hright : ∀ τ, 1 + tb ≤ τ → zg τ = (G (τ - 1)).1 := fun τ h => by
    rw [hzr τ (by linarith)]
    simp only [p₀, fall_eq_one (show 1 - tb < 1 - 5 * tb / 8 by linarith)
      (by linarith : 2 - τ ≤ 1 - tb)]
    exact Complex.ext (by simp [blend]) (by simp [blend])
  have hre : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), 0 < (zg τ).re := by
    intro τ hτ
    have hη' : 0 < η' := by positivity
    show 0 < (if τ ≤ 1 then _ else _ : ℂ).re
    split_ifs with h
    · simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hp := fall_mem (1 - tb) (1 - 5 * tb / 8) τ
      rcases h.lt_or_eq with h' | h'
      · have := hr₁ τ ⟨hτ.1.le, h'⟩
        rcases hp.1.eq_or_lt with h0 | h0
        · simp only [p₁, ← h0]; linarith
        · nlinarith [mul_pos h0 this, mul_nonneg (sub_nonneg.2 hp.2) hη'.le]
      · simp only [p₁, fall_eq_zero (show 1 - tb < 1 - 5 * tb / 8 by linarith)
          (by linarith : 1 - 5 * tb / 8 ≤ τ)]
        linarith
    · simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hp := fall_mem (1 - tb) (1 - 5 * tb / 8) (2 - τ)
      have := hr₀ (τ - 1) ⟨by linarith [not_le.1 h], by linarith [hτ.2]⟩
      rcases hp.1.eq_or_lt with h0 | h0
      · simp only [p₀, ← h0]; linarith
      · nlinarith [mul_pos h0 this, mul_nonneg (sub_nonneg.2 hp.2) hη'.le]
  have hsmall : ∀ τ ∈ Icc (1 - tb) (1 + tb), ‖zg τ‖ ≤ 3 * r := by
    intro τ hτ
    have hη0 : 0 ≤ η' := by positivity
    have hηr : η' ≤ 2 * r := by simp only [η', r]; linarith
    show ‖(if τ ≤ 1 then _ else _ : ℂ)‖ ≤ _
    split_ifs with h
    · exact norm_blend_le (fall_mem _ _ _) (fall_mem _ _ _) (hsmall₁ τ ⟨hτ.1, h⟩) hη0 hηr
    · exact norm_blend_le (fall_mem _ _ _) (fall_mem _ _ _)
        (hsmall₀ (τ - 1) ⟨by linarith [not_le.1 h], by linarith [hτ.2]⟩) hη0 hηr
  -- the inverse of the second coordinate
  set u := 1 - tA
  set v := 1 + tA
  have huv : u ≤ v := by simp only [u, v]; linarith
  have hsub : Icc u v ⊆ Ioo (1 - t₁) (1 + t₁) := fun τ hτ =>
    ⟨by simp only [u] at hτ; linarith [hτ.1], by simp only [v] at hτ; linarith [hτ.2]⟩
  have hcgc : ContinuousOn cg (Icc u v) := fun τ hτ =>
    (hcloc τ (hsub hτ)).1.continuousAt.continuousWithinAt
  have hcgm : StrictMonoOn cg (Icc u v) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcgc fun τ hτ =>
      (hcloc τ (hsub (interior_subset hτ))).2
  let F : ℝ → ℝ := fun τ => cg (projIcc u v huv τ) + (τ - (projIcc u v huv τ : ℝ))
  have hproj : ∀ τ τ', τ ≤ τ' → (projIcc u v huv τ : ℝ) ≤ projIcc u v huv τ' :=
    fun τ τ' h => monotone_projIcc huv h
  have hFc : Continuous F :=
    (hcgc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ => (projIcc u v huv τ).2).add
      (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc))
  have hslack : ∀ τ τ', τ ≤ τ' → (projIcc u v huv τ' : ℝ) - projIcc u v huv τ ≤ τ' - τ := by
    intro τ τ' h
    simp only [coe_projIcc]
    rcases le_total τ u with h1 | h1 <;> rcases le_total τ v with h2 | h2 <;>
      rcases le_total τ' u with h3 | h3 <;> rcases le_total τ' v with h4 | h4 <;>
      simp [h1, h2, h3, h4, huv] <;> linarith
  have hFm : StrictMono F := by
    intro τ τ' h
    rcases (hproj τ τ' h.le).lt_or_eq with h' | h'
    · have := hcgm (projIcc u v huv τ).2 (projIcc u v huv τ').2 h'
      have := hslack τ τ' h.le
      simp only [F]
      linarith
    · simp only [F, h']
      linarith
  have hFs : Function.Surjective F := hFc.surjective
    (tendsto_atTop_mono' _ (eventually_atTop.2 ⟨v, fun τ hτ => le_of_eq (by
      simp only [F, projIcc_of_right_le huv hτ, id]; ring)⟩)
      (tendsto_atTop_add_const_right _ (cg v - v) tendsto_id))
    (tendsto_atBot_mono' _ (eventually_atBot.2 ⟨u, fun τ hτ => le_of_eq (by
      simp only [F, projIcc_of_le_left huv hτ, id]; ring)⟩)
      (tendsto_atBot_add_const_right _ (cg u - u) tendsto_id))
  let τg : ℝ → ℝ := fun c => (hFm.orderIsoOfSurjective F hFs).symm c
  have hτgc : Continuous τg := (hFm.orderIsoOfSurjective F hFs).symm.continuous
  have hFin : ∀ τ ∈ Icc u v, F τ = cg τ := fun τ hτ => by
    simp [F, projIcc_of_mem huv hτ]
  have hinv : ∀ τ ∈ Icc u v, τg (cg τ) = τ := fun τ hτ => by
    rw [← hFin τ hτ]
    exact StrictMono.orderIsoOfSurjective_symm_apply_self F hFm hFs τ
  have hcu : cg u = (G (1 - tA)).2 := hcl u (by simp only [u, pa]; linarith)
  have hcv : cg v = (G tA).2 := by
    rw [hcr v (by simp only [v, pb]; linarith), show v - 1 = tA by simp [v]]
  have hback : ∀ c ∈ Icc (G (1 - tA)).2 (G tA).2, τg c ∈ Icc u v ∧ cg (τg c) = c := by
    intro c hc
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc huv hcgc (by rwa [hcu, hcv])
    rw [hinv τ hτ]
    exact ⟨hτ, rfl⟩
  -- the graph
  set cA := (G (1 - tA)).2
  set cB := (G tA).2
  have hAB : cA ≤ cB := by
    rw [show cA = cg u from hcu.symm, show cB = cg v from hcv.symm]
    exact hcgm.monotoneOn ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  let D : ℝ → ℂ := fun c => zg (τg c) - ℓ c
  have hDc : ContinuousOn D (Icc cA cB) := by
    refine ContinuousOn.sub ?_ hℓ.continuousOn
    intro c hc
    exact ((hzloc _ (hsub (hback c hc).1)).continuousAt.comp
      hτgc.continuousAt).continuousWithinAt
  let ℓg : ℝ → ℂ := fun c => ℓ c + D (projIcc cA cB hAB c)
  have hDA : D cA = 0 := by
    show zg (τg cA) - ℓ cA = 0
    rw [show cA = cg u from hcu.symm, hinv u ⟨le_rfl, huv⟩, hleft u (by simp only [u]; linarith),
      hcu, hgraph _ (Or.inr ⟨by linarith, by linarith⟩), sub_self]
  have hDB : D cB = 0 := by
    show zg (τg cB) - ℓ cB = 0
    rw [show cB = cg v from hcv.symm, hinv v ⟨huv, le_rfl⟩, hright v (by simp only [v]; linarith),
      hcv, show v - 1 = tA by simp [v], hgraph _ (Or.inl ⟨htA.le, htA1.le⟩), sub_self]
  have hout : ∀ c, c ≤ cA ∨ cB ≤ c → ℓg c = ℓ c := by
    rintro c (h | h)
    · show ℓ c + D (projIcc cA cB hAB c) = ℓ c
      rw [projIcc_of_le_left hAB h, hDA, add_zero]
    · show ℓ c + D (projIcc cA cB hAB c) = ℓ c
      rw [projIcc_of_right_le hAB h, hDB, add_zero]
  have hg : ∀ c ∈ Icc cA cB, ℓg c = zg (τg c) := fun c hc => by
    simp [ℓg, D, projIcc_of_mem hAB hc]
  -- the graph of the closing piece is above the ends between them
  -- a point of the ends over the same height
  have hℓc : ∀ c', c' ∈ Icc (G (1 - tb)).2 (G tb).2 → ‖ℓ c'‖ ≤ r ∧
      ((c' < 0 → ∃ t ∈ Icc (1 - tb) 1, (G t).2 = c' ∧ ℓ c' = (G t).1) ∧
      (1 < c' → ∃ t ∈ Icc 0 tb, (G t).2 = c' ∧ ℓ c' = (G t).1)) := by
    intro c' hc'
    have hL : c' ≤ 0 → ∃ t ∈ Icc (1 - tb) 1, (G t).2 = c' ∧ ℓ c' = (G t).1 := fun h => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith : 1 - tb ≤ 1)
        ((continuous_snd.comp_continuousOn hc₁).mono (Icc_subset_Icc_left (by linarith)))
        ⟨hc'.1, by simpa [he₁] using h⟩
      exact ⟨t, ht, rfl, hgraph t (Or.inr ⟨by linarith [ht.1], ht.2⟩)⟩
    have hR : 1 ≤ c' → ∃ t ∈ Icc 0 tb, (G t).2 = c' ∧ ℓ c' = (G t).1 := fun h => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc htb.le
        ((continuous_snd.comp_continuousOn hc₀).mono (Icc_subset_Icc_right (by linarith)))
        ⟨by simpa [he₀] using h, hc'.2⟩
      exact ⟨t, ht, rfl, hgraph t (Or.inl ⟨ht.1, by linarith [ht.2]⟩)⟩
    refine ⟨?_, fun h => hL h.le, fun h => hR h.le⟩
    rcases le_or_gt c' 0 with h | h
    · obtain ⟨t, ht, -, he⟩ := hL h
      rw [he]
      exact hsmall₁ t ht
    rcases le_or_gt 1 c' with h' | h'
    · obtain ⟨t, ht, -, he⟩ := hR h'
      rw [he]
      exact hsmall₀ t ht
    · rw [hℓ0 c' ⟨h.le, h'.le⟩, norm_zero]
      exact hr.le
  have hapart : ∀ τ ∈ Ioo (1 - tb) (1 + tb), ‖ℓ (cg τ)‖ ≤ r ∧ (ℓ (cg τ)).re < (zg τ).re := by
    intro τ hτ
    obtain ⟨hτl, hτr⟩ := hτ
    obtain ⟨c, hcτ⟩ : ∃ c, cg τ = c := ⟨_, rfl⟩
    rw [hcτ]
    have hmem : ∀ τ' ∈ Icc (1 - tb) (1 + tb), τ' ∈ Icc u v := fun τ' h =>
      ⟨by simp only [u]; linarith [h.1], by simp only [v]; linarith [h.2]⟩
    have hcin : c ∈ Icc (G (1 - tb)).2 (G tb).2 := by
      have h1 := hcgm.monotoneOn (hmem (1 - tb) ⟨le_rfl, by linarith⟩) (hmem τ ⟨hτl.le,
          hτr.le⟩) hτl.le
      have h2 := hcgm.monotoneOn (hmem τ ⟨hτl.le, hτr.le⟩)
          (hmem (1 + tb) ⟨by linarith, le_rfl⟩) hτr.le
      rw [hcl (1 - tb) (by simp only [pa]; linarith), hcτ] at h1
      rw [hcr (1 + tb) (by simp only [pb]; linarith), hcτ, add_sub_cancel_left] at h2
      exact ⟨h1, h2⟩
    obtain ⟨hnorm, -, -⟩ := hℓc c hcin
    refine ⟨hnorm, ?_⟩
    have hℓle : (ℓ c).re ≤ r := (Complex.re_le_norm _).trans hnorm
    have h3 : r < η' := by simp only [r, η']; linarith
    rcases le_or_gt τ (1 - 5 * tb / 8) with h | h
    · have hc' : c = (G τ).2 := by rw [← hcτ, hcl τ (by simp only [pa]; linarith)]
      rw [hzl τ h, hc', hgraph τ (Or.inr ⟨by linarith [hτl.le], by linarith⟩)]
      simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have h1 := (Complex.re_le_norm _).trans (hsmall₁ τ ⟨hτl.le, by linarith⟩)
      have h2 : p₁ τ < 1 := fall_lt_one (by linarith) hτl
      nlinarith
    rcases le_or_gt (1 + 5 * tb / 8) τ with h' | h'
    · have hc' : c = (G (τ - 1)).2 := by rw [← hcτ, hcr τ (by simp only [pb]; linarith)]
      rw [hzr τ h', hc', hgraph (τ - 1) (Or.inl ⟨by linarith, by linarith [hτr.le]⟩)]
      simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have h1 := (Complex.re_le_norm _).trans (hsmall₀ (τ - 1) ⟨by linarith, by linarith⟩)
      have h2 : p₀ τ < 1 := fall_lt_one (by linarith) (by linarith)
      nlinarith
    · have hzre : (zg τ).re = η' := by
        show (if τ ≤ 1 then _ else _ : ℂ).re = η'
        split_ifs with h1
        · simp [blend, p₁, fall_eq_zero (show 1 - tb < 1 - 5 * tb / 8 by linarith) h.le]
        · simp [blend, p₀, fall_eq_zero (show 1 - tb < 1 - 5 * tb / 8 by linarith)
            (by linarith : 1 - 5 * tb / 8 ≤ 2 - τ)]
      rw [hzre]
      linarith
  refine ⟨tb, ℓg, zg, cg, τg, htb, htbA,
      ⟨fun τ hτ => ((hzloc τ hτ).prodMk (hcloc τ hτ).1).contDiffWithinAt,
    fun τ hτ => (hcloc τ hτ).2, hre,
    fun τ hτ => Prod.ext (hleft τ hτ.2) (hcl τ (by simp only [pa]; linarith [hτ.2])),
    fun τ hτ => Prod.ext (hright τ hτ.1) (hcr τ (by simp only [pb]; linarith [hτ.1])),
    fun τ hτ => ⟨hcl τ (by simp only [pa]; linarith [hτ.2]), ?_, ?_⟩,
    fun τ hτ => ⟨hcr τ (by simp only [pb]; linarith [hτ.1]), ?_, ?_⟩,
    fun τ hτ => (hsmall τ hτ).trans (by simp only [r]; linarith), hinv, hback,
    hℓ.add ((hDc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun c => (projIcc cA cB hAB c).2)), hg, hout, fun τ hτ => (hapart τ hτ).2, ?_⟩⟩
  · rw [hzl τ (by linarith [hτ.2])]
    simp [blend]
  · rw [hzl τ (by linarith [hτ.2])]
    simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1 := (Complex.re_le_norm _).trans (hsmall₁ τ ⟨hτ.1.le, by linarith [hτ.2]⟩)
    have h2 : p₁ τ < 1 := fall_lt_one (by linarith) hτ.1
    have h3 : r < η' := by simp only [r, η']; linarith
    nlinarith
  · rw [hzr τ (by linarith [hτ.1])]
    simp [blend]
  · rw [hzr τ (by linarith [hτ.1])]
    simp only [blend, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have h1 := (Complex.re_le_norm _).trans (hsmall₀ (τ - 1)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have h2 : p₀ τ < 1 := fall_lt_one (by linarith) (by linarith [hτ.2])
    have h3 : r < η' := by simp only [r, η']; linarith
    nlinarith
  -- above the ends
  intro c hne
  have hc : c ∈ Icc cA cB :=
    ⟨not_lt.1 fun h => hne (hout c (Or.inl h.le)), not_lt.1 fun h => hne (hout c (Or.inr h.le))⟩
  obtain ⟨hτ, hcτ⟩ := hback c hc
  rw [hg c hc] at hne ⊢
  set τ := τg c
  simp only [u, v] at hτ
  have hτl : 1 - tb < τ := not_le.1 fun h => hne (by
    rw [← hcτ, hcl τ (by simp only [pa]; linarith), hleft τ h,
      hgraph τ (Or.inr ⟨by linarith [hτ.1], by linarith⟩)])
  have hτr : τ < 1 + tb := not_le.1 fun h => hne (by
    rw [← hcτ, hcr τ (by simp only [pb]; linarith), hright τ h,
      hgraph (τ - 1) (Or.inl ⟨by linarith, by linarith [hτ.2]⟩)])
  obtain ⟨hnorm, hre'⟩ := hapart τ ⟨hτl, hτr⟩
  rw [hcτ] at hnorm hre'
  refine ⟨hre', (norm_sub_le _ _).trans ?_⟩
  have := hsmall τ ⟨hτl.le, hτr.le⟩
  simp only [r] at this hnorm
  linarith

end Skein

end
