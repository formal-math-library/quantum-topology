/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldNormalForm
import Canon.Lemmas.Skein.SLnCut.FoldModel

/-!
# A fold in the two standard positions

A fold in normal form is joined, in a box around its middle, to the two standard curves: pushed
towards the level to the one which crosses it twice, pushed away to the one which does not meet it.

## Main definitions

* `Skein.SLnCut.foldBox`: the coordinates of a box.
* `Skein.SLnCut.IsFoldModel`: the properties of a standard curve.

## Main results

* `Skein.SLnCut.IsFold.exists_models`: a fold is joined to the standard curves.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

open WallTangle

/-- The point with the coordinates `m` in the box around `z` with the half-sides `a`, `b`, `c`. -/
def foldBox (z : Coords) (a b c : ℝ) (m : Coords) : Coords :=
  !₂[z 0 + a * m 0, z 1 + b * m 1, z 2 + c * m 2]

/-- The three coordinates of the box map. -/
theorem foldBox_apply (z : Coords) (a b c : ℝ) (m : Coords) :
    foldBox z a b c m 0 = z 0 + a * m 0 ∧ foldBox z a b c m 1 = z 1 + b * m 1 ∧
      foldBox z a b c m 2 = z 2 + c * m 2 :=
  ⟨rfl, rfl, rfl⟩

/-- A box with non-zero sides has injective coordinates. -/
theorem foldBox_injective {z : Coords} {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Function.Injective (foldBox z a b c) := fun m m' h => by
  ext i
  have := congrArg (fun w : Coords => w i) h
  fin_cases i <;> simpa [foldBox, ha, hb, hc] using this

/-- A standard position of a fold: an embedded curve with one maximum of `x` which runs out along
two lines beside the box, with the heights on the two sides of opposite signs at the crossings. -/
structure IsFoldModel (M : ℝ → Coords) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ M
  /-- It is embedded. -/
  injective : Function.Injective M
  /-- The coordinate across has one maximum. -/
  mul_deriv_neg : ∀ u, u ≠ 0 → u * deriv (fun u => M u 0) u < 0
  /-- The coordinate along the wall does not decrease. -/
  deriv_nonneg : ∀ u, 0 ≤ deriv (fun u => M u 1) u
  /-- In the middle it increases. -/
  deriv_pos : 0 < deriv (fun u => M u 1) 0
  /-- The place along the wall is in the box. -/
  abs_one_le : ∀ u, |M u 1| ≤ 1 / 2
  /-- The height is not positive on the right. -/
  mul_two_nonpos : ∀ u, u * M u 2 ≤ 0
  /-- At the wall it is negative there. -/
  mul_two_neg : ∀ u, M u 0 = 0 → u * M u 2 < 0
  /-- The heights are in the box. -/
  abs_two_le : ∀ u, |M u 2| ≤ 1 / 2
  /-- The coordinate across is bounded in the changed part. -/
  abs_zero_le : ∀ u, |u| ≤ 6 → |M u 0| ≤ 7
  /-- Outside it is left of the box. -/
  zero_le : ∀ u, 3 ≤ |u| → M u 0 ≤ -4

/-- The smooth step from `-1 / 2` to `1 / 2` has positive slope at `0`. -/
theorem deriv_turnY_zero : 0 < deriv (turnY (-1 / 2) (1 / 2)) 0 := by
  rw [deriv_turnY, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    RibbonGraphB.hasDerivAt_smoothTransition_half.deriv]
  norm_num

/-- Outside the unit interval the cap has first coordinate `-1 - |u|`. -/
theorem foldCap_zero_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : foldCap u 0 = -1 - |u| := by
  rcases le_abs.1 hu with h | h
  · rw [foldCap_of_ge h, abs_of_pos (by linarith)]
    rfl
  · rw [foldCap_of_le (by linarith), abs_of_neg (by linarith)]
    show u - 1 = -1 - -u
    ring

/-- The cap is a standard curve. -/
theorem isFoldModel_foldCap : IsFoldModel foldCap where
  contDiff := contDiff_foldCap
  injective := foldCap_injective
  mul_deriv_neg _ := mul_deriv_foldCap_zero_neg
  deriv_nonneg := deriv_turnY_nonneg
  deriv_pos := deriv_turnY_zero
  abs_one_le := abs_turnY_le
  mul_two_nonpos u := by simp [foldCap_two_apply]
  mul_two_neg u h := by linarith [foldCap_zero_le u]
  abs_two_le u := by simp [foldCap_two_apply]
  abs_zero_le u hu := by
    rw [foldCap_zero_apply, abs_neg, abs_of_pos (one_pos.trans_le (one_le_turnProfile u))]
    rcases le_or_gt 1 |u| with h | h
    · have := foldCap_zero_of_one_le h
      rw [foldCap_zero_apply] at this
      linarith
    · linarith [(turnProfile_mem (t := u) ⟨by linarith [(abs_lt.1 h).1],
        (abs_lt.1 h).2.le⟩).2]
  zero_le u hu := by
    rw [foldCap_zero_of_one_le (by linarith)]
    linarith

/-- The turn is a standard curve. -/
theorem isFoldModel_foldTurn : IsFoldModel foldTurn where
  contDiff := contDiff_foldTurn
  injective := foldTurn_injective
  mul_deriv_neg _ := mul_deriv_foldTurn_zero_neg
  deriv_nonneg u := by
    have h : HasDerivAt (fun u => foldTurn u 1)
        (deriv (turnY (-1 / 2) (1 / 2)) (foldTime u) * deriv foldTime u) u :=
      ((contDiff_turnY _ _).differentiable (by simp) _).hasDerivAt.comp u
        (contDiff_foldTime.differentiable (by simp) u).hasDerivAt
    rw [h.deriv]
    exact mul_nonneg (deriv_turnY_nonneg _) (zero_le_one.trans (one_le_deriv_foldTime u))
  deriv_pos := by
    have h : HasDerivAt (fun u => foldTurn u 1)
        (deriv (turnY (-1 / 2) (1 / 2)) (foldTime 0) * deriv foldTime 0) 0 :=
      ((contDiff_turnY _ _).differentiable (by simp) _).hasDerivAt.comp 0
        (contDiff_foldTime.differentiable (by simp) 0).hasDerivAt
    rw [h.deriv, foldTime_zero]
    exact mul_pos deriv_turnY_zero (one_pos.trans_le (one_le_deriv_foldTime 0))
  abs_one_le u := abs_turnY_le _
  mul_two_nonpos := mul_foldTurn_two_nonpos
  mul_two_neg _ := foldTurn_two_ne_zero
  abs_two_le := abs_foldTurn_two_le
  abs_zero_le u hu := by
    rcases le_or_gt 2 |u| with h | h
    · rw [foldTurn_eq_foldCap h, foldCap_zero_of_one_le (by linarith), abs_le]
      constructor <;> linarith [abs_nonneg u]
    · have hm : foldTime u ∈ Icc (-9 / 2 : ℝ) (9 / 2) :=
        image_foldTime_Icc ▸ mem_image_of_mem _ (abs_le.1 h.le)
      have h1 := one_le_turnProfile (foldTime u)
      have h2 : turnProfile (foldTime u) ≤ 11 / 2 := by
        rcases le_or_gt (foldTime u) (-1) with a | a
        · rw [turnProfile_of_le a]; linarith [hm.1]
        rcases le_or_gt 1 (foldTime u) with b | b
        · rw [turnProfile_of_ge b]; linarith [hm.2]
        · linarith [(turnProfile_mem (t := foldTime u) ⟨a.le, b.le⟩).2]
      rw [foldTurn, turnModel_zero_apply, turnX, abs_le]
      constructor <;> linarith
  zero_le u hu := by
    rw [foldTurn_eq_foldCap (by linarith), foldCap_zero_of_one_le (by linarith)]
    linarith

/-- The interpolation along the wall between the line of slope one and a standard curve. -/
theorem deriv_interp {M : ℝ → Coords} (hM : IsFoldModel M) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (u : ℝ) : ∃ w, HasDerivAt
      (fun u => u + τ * foldBump 6 u * (M u 1 - u)) w u ∧ 0 ≤ w ∧
      (w = 0 → τ * foldBump 6 u = 1 ∧ deriv (fun u => M u 1) u = 0) := by
  have hM1 : HasDerivAt (fun u => M u 1) (deriv (fun u => M u 1) u) u :=
    ((contDiff_euclidean.1 hM.contDiff 1).differentiable (by simp) u).hasDerivAt
  refine ⟨_, (hasDerivAt_id' u).add ((((contDiff_foldBump 6).differentiable (by simp)
    u).hasDerivAt.const_mul τ).mul (hM1.sub (hasDerivAt_id' u))), ?_⟩
  have hb := foldBump_mem 6 u
  have hk1 : τ * foldBump 6 u ≤ 1 := mul_le_one₀ hτ.2 hb.1 hb.2
  have hk0 : 0 ≤ τ * foldBump 6 u := mul_nonneg hτ.1 hb.1
  have hd := hM.deriv_nonneg u
  have hlast : 0 ≤ τ * deriv (foldBump 6) u * (M u 1 - u) := by
    rcases lt_or_ge |u| 3 with h | h
    · rw [(eventually_foldBump_eq_one (r := 6) (by norm_num) (by linarith)).deriv_eq]
      simp
    · obtain ⟨C, -, hC⟩ := exists_deriv_foldBump_bound
      have h1 := (hC 6 (by norm_num) u).1
      obtain ⟨h2, h3⟩ := abs_le.1 (hM.abs_one_le u)
      rcases le_abs.1 h with hu | hu
      · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hτ.1
          (nonpos_of_mul_nonpos_right h1 (by linarith))) (by linarith)
      · exact mul_nonneg (mul_nonneg hτ.1 (nonneg_of_mul_nonpos_right h1 (by linarith)))
          (by linarith)
  refine ⟨by nlinarith, fun hw => ⟨?_, ?_⟩⟩
  · nlinarith
  · have h1 : τ * foldBump 6 u * deriv (fun u => M u 1) u = 0 := by nlinarith
    have h2 : τ * foldBump 6 u = 1 := by nlinarith
    rwa [h2, one_mul] at h1

variable {γ φ P Φ : ℝ → Coords} {ρ R σ d p r μ ν : ℝ} {B : Set Coords} {z : Coords}
  {M : ℝ → Coords}

/-- The standard curve `M` put into the box, continued by the strand `P`. -/
def zoomTarget (z : Coords) (μ ν p : ℝ) (M P : ℝ → Coords) (s : ℝ) : Coords :=
  P s + foldBump 6 (p * s / ν) • (foldBox z μ ν ν (M (p * s / ν)) - P s)

/-- In its middle the zoomed curve is the standard curve in the box. -/
theorem zoomTarget_of_le (hν : 0 < ν) {s : ℝ} (h : |p * s| ≤ 3 * ν) :
    zoomTarget z μ ν p M P s = foldBox z μ ν ν (M (p * s / ν)) := by
  rw [zoomTarget, foldBump_eq_one (by norm_num) (by
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]; linarith), one_smul]
  abel

/-- The sizes of a box at a fold in normal form. -/
structure IsFoldScale (γ : ℝ → Coords) (z : Coords) (d : ℝ) (B : Set Coords) (p r μ ν : ℝ) :
    Prop where
  /-- The box is wide. -/
  width_pos : 0 < μ
  /-- The box is long. -/
  length_pos : 0 < ν
  /-- It is low. -/
  height : 8 * ν < d
  /-- It is in the part in normal form. -/
  radius : 6 * ν / |p| < r
  /-- At the sides of the box the strand is left of it. -/
  side : max (γ (3 * ν / |p|) 0) (γ (-(3 * ν / |p|)) 0) = -3 * μ
  /-- The changed part is apart from the rest. -/
  sep : max (γ r 0) (γ (-r) 0) / 2 < min (min (γ (6 * ν / |p|) 0) (γ (-(6 * ν / |p|)) 0)) (-7 * μ)
  /-- It is in the set. -/
  mem : ∀ m : Coords, |m 0| ≤ 7 → |m 1| ≤ 7 → |m 2| ≤ 7 → foldBox z μ ν ν m ∈ B

/-- There are scales of boxes fitting the fold. -/
theorem IsFold.exists_isFoldScale (h : IsFold γ φ ρ R B z) (hd : 0 < d) (hp : p ≠ 0) (hr : 0 < r)
    (hrR : r ≤ R / 2) : ∃ μ ν, IsFoldScale γ z d B p r μ ν := by
  have hR := h.radius_pos
  have hrI : r ∈ Ioo 0 ρ := ⟨hr, by linarith [h.lt]⟩
  have hm := h.max_neg hrI
  set m := max (γ r 0) (γ (-r) 0)
  have hap : 0 < |p| := abs_pos.2 hp
  have hg : ∀ k : ℝ, Tendsto (fun ν : ℝ => γ (k * ν / |p|) 0) (𝓝 0) (𝓝 0) := fun k => by
    have h1 : Tendsto (fun ν : ℝ => k * ν / |p|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_const.mul continuous_id).div_const |p|).tendsto (0 : ℝ)
    have h2 : ContinuousAt (fun s => γ s 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.continuousAt.comp
        (h.contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h.zero_mem))
    have := h2.tendsto.comp h1
    rwa [h.apply_zero, h.level] at this
  set μf : ℝ → ℝ := fun ν => -max (γ (3 * ν / |p|) 0) (γ (-(3 * ν / |p|)) 0) / 3
  have hμ : Tendsto μf (𝓝 0) (𝓝 0) := by
    have := (((hg 3).max ((hg (-3)).congr fun ν => by
      rw [show -3 * ν / |p| = -(3 * ν / |p|) by ring])).neg).div_const 3
    simpa using this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h.mem_nhds
  have h7 : ∀ f : ℝ → ℝ, Tendsto f (𝓝 0) (𝓝 0) → ∀ᶠ x in 𝓝 (0 : ℝ), |f x| * 7 < ε / 4 := fun f hf =>
    (hf.abs.mul_const 7).eventually (eventually_lt_nhds (by simpa using (by linarith : 0 < ε / 4)))
  have hev : ∀ᶠ ν in 𝓝[>] (0 : ℝ), 8 * ν < d ∧ 6 * ν / |p| < r ∧
      m / 2 < γ (6 * ν / |p|) 0 ∧ m / 2 < γ (-6 * ν / |p|) 0 ∧ m / 2 < -7 * μf ν ∧
      |μf ν| * 7 < ε / 4 ∧ |ν| * 7 < ε / 4 ∧ 0 < ν := by
    filter_upwards [((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
        (eventually_lt_nhds (show (8 : ℝ) * id 0 < d by simpa using hd))
        |>.filter_mono nhdsWithin_le_nhds,
      (((continuous_const.mul continuous_id).div_const |p|).tendsto (0 : ℝ)).eventually
        (eventually_lt_nhds (show (6 : ℝ) * id 0 / |p| < r by simpa using hr))
        |>.filter_mono nhdsWithin_le_nhds,
      ((hg 6).eventually (eventually_gt_nhds (by linarith : m / 2 < 0))).filter_mono
        nhdsWithin_le_nhds,
      ((hg (-6)).eventually (eventually_gt_nhds (by linarith : m / 2 < 0))).filter_mono
        nhdsWithin_le_nhds,
      ((hμ.const_mul (-7)).eventually (eventually_gt_nhds (show m / 2 < -7 * (0 : ℝ) by
        linarith))).filter_mono nhdsWithin_le_nhds,
      (h7 μf hμ).filter_mono nhdsWithin_le_nhds,
      (h7 id tendsto_id).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with ν a b c c' e f g k
    exact ⟨a, b, c, c', e, f, g, k⟩
  obtain ⟨ν, a, b, c, c', e, f, g, k⟩ := hev.exists
  have h3 : 3 * ν / |p| ∈ Ioo 0 ρ := by
    refine ⟨by positivity, ?_⟩
    have : 3 * ν / |p| ≤ 6 * ν / |p| := by gcongr; norm_num
    linarith [hrI.2]
  have hμpos : 0 < μf ν := by
    have := h.max_neg h3
    simp only [μf]
    linarith
  refine ⟨μf ν, ν, hμpos, k, a, b, by simp only [μf]; ring, ?_, fun n h0 h1 h2 => hball ?_⟩
  · rw [show -(6 * ν / |p|) = -6 * ν / |p| by ring]
    exact lt_min (lt_min c c') e
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : foldBox z (μf ν) ν ν n - z =
         (μf ν * n 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
           ((ν * n 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (ν * n 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      ext i
      fin_cases i <;> simp [foldBox]
    rw [hdiff]
    refine (norm_add_le _ _).trans_lt ?_
    have e1 : ∀ (x y : ℝ) (i : Fin 3), |y| ≤ 7 →
        ‖(x * y) • EuclideanSpace.single i (1 : ℝ)‖ ≤ |x| * 7 := fun x y i hy => by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg x)
    linarith [norm_add_le ((ν * n 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      ((ν * n 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)), e1 (μf ν) (n 0) 0 h0,
      e1 ν (n 1) 1 h1,
      e1 ν (n 2) 2 h2]

/-- Interpolating in the box between a push and a standard curve keeps the crossings transversal
and at different heights. -/
theorem hasFoldCrossings_interp (h : IsFold γ φ ρ R B z) (hM : IsFoldModel M) (hμ : 0 < μ)
    (hν : 0 < ν) (hd : 8 * ν < d) (hp : p ≠ 0) {v τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hv0 : v ≠ 0)
    (hvM : 0 < v * M 0 0) {Γ : ℝ → Coords} (hsm : ContDiffOn ℝ ∞ Γ (Ioo (-ρ) ρ))
    (hmid : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 = 0 → |p * s / ν| < 3)
    (hloc : ∀ s, |p * s / ν| < 3 → Γ s 0 = (1 - τ) * (γ s 0 + v) + τ * (μ * M (p * s / ν) 0) ∧
      Γ s 2 = z 2 + ν * (-(1 - τ) * (p * s / ν) + τ * M (p * s / ν) 2)) :
    HasFoldCrossings ρ 0 z d Γ := by
  set u : ℝ → ℝ := fun s => p * s / ν with hu
  have hu1 : ∀ s, HasDerivAt u (p / ν) s := fun s =>
    (((hasDerivAt_id s).const_mul p).div_const ν).congr_deriv (by simp)
  have hlt : ∀ {s : ℝ} {k : ℝ}, |u s| < k ↔ |s| < k * ν / |p| := fun {s k} => by
    rw [hu, abs_div, abs_mul, abs_of_pos hν, div_lt_iff₀ hν, lt_div_iff₀ (abs_pos.2 hp),
      mul_comm |p|]
  have hΓd : ∀ {s}, s ∈ Ioo (-ρ) ρ → ∀ i, HasDerivAt (fun t => Γ t i) (deriv Γ s i) s :=
    fun {s} hs i => hasDerivAt_apply ((hsm.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt i
  have hd0 : ∀ s ∈ Ioo (-ρ) ρ, |u s| < 3 → s ≠ 0 → s * deriv Γ s 0 < 0 := by
    intro s hs hu3 hs0
    have heq : (fun t => Γ t 0) =ᶠ[𝓝 s]
        fun t => (1 - τ) * (γ t 0 + v) + τ * (μ * M (u t) 0) := by
      filter_upwards [((hu1 s).continuousAt.abs).eventually_lt_const hu3] with t ht
      exact (hloc _ ht).1
    have hd' : HasDerivAt (fun t => (1 - τ) * (γ t 0 + v) + τ * (μ * M (u t) 0))
        ((1 - τ) * deriv γ s 0 + τ * (μ * (deriv (fun u => M u 0) (u s) * (p / ν)))) s :=
      (((hasDerivAt_apply (h.hasDerivAt hs) 0).add_const v).const_mul (1 - τ)).add
        (((((contDiff_euclidean.1 hM.contDiff 0).differentiable (by simp) (u s)).hasDerivAt.comp s
          (hu1 s)).const_mul μ).const_mul τ)
    rw [← (hΓd hs 0).deriv, heq.deriv_eq, hd'.deriv]
    have h1 := h.fold s hs hs0
    have hu0 : u s ≠ 0 := by simp [hu, hp, hν.ne', hs0]
    have h2 := hM.mul_deriv_neg _ hu0
    have h3 : s * (deriv (fun u => M u 0) (u s) * (p / ν)) =
        u s * deriv (fun u => M u 0) (u s) := by
      simp only [hu]; ring
    have h4 : s * ((1 - τ) * deriv γ s 0 + τ * (μ * (deriv (fun u => M u 0) (u s) * (p / ν)))) =
        (1 - τ) * (s * deriv γ s 0) + τ * μ * (u s * deriv (fun u => M u 0) (u s)) := by
      rw [← h3]; ring
    rw [h4]
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simpa using h1
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hτ.2) h1.le,
        mul_neg_of_pos_of_neg (mul_pos hτ0 hμ) h2]
  have hzero : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 = 0 → |u s| < 3 ∧ s ≠ 0 := by
    intro s hs h0
    have hu3 := hmid s hs h0
    refine ⟨hu3, ?_⟩
    rintro rfl
    rw [(hloc _ hu3).1, h.apply_zero, h.level] at h0
    simp only [mul_zero, zero_div, zero_add] at h0
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · exact hv0 (by simpa using h0)
    · have h0' : ((1 - τ) * v + τ * (μ * M 0 0)) * v = 0 := by rw [h0, zero_mul]
      nlinarith [mul_pos hτ0 (mul_pos hμ hvM), mul_nonneg (sub_nonneg.2 hτ.2) (mul_self_nonneg v)]
  refine ⟨fun s hs h0 => ?_, fun s hs h0 => ?_, fun s hs t ht h0 h0' he => ?_⟩
  · rw [add_zero] at h0
    obtain ⟨hu3, hs0⟩ := hzero s hs h0
    exact fun hd => lt_irrefl (0 : ℝ) (by simpa [hd] using hd0 s hs hu3 hs0)
  · rw [add_zero] at h0
    obtain ⟨hu3, -⟩ := hzero s hs h0
    rw [(hloc _ hu3).2, add_sub_cancel_left, abs_mul, abs_of_pos hν]
    have h2 := hM.abs_two_le (u s)
    have : |-(1 - τ) * u s + τ * M (u s) 2| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
      nlinarith [hτ.1, hτ.2, abs_nonneg (u s), abs_nonneg (M (u s) 2)]
    nlinarith [hd]
  · rw [add_zero] at h0 h0'
    obtain ⟨hu3, hs0⟩ := hzero s hs h0
    obtain ⟨hu3', ht0⟩ := hzero t ht h0'
    have hsign : ∀ x, |u x| < 3 → x ≠ 0 → Γ x 0 = 0 →
        u x * (-(1 - τ) * u x + τ * M (u x) 2) < 0 := by
      intro x hx hx0 hxz
      have hux : u x ≠ 0 := by simp [hu, hp, hν.ne', hx0]
      rcases hτ.2.eq_or_lt with rfl | hτ1
      · rw [(hloc _ hx).1] at hxz
        simp only [sub_self, zero_mul, zero_add, one_mul, mul_eq_zero, hμ.ne', false_or] at hxz
        simpa using hM.mul_two_neg _ hxz
      · have h1 := hM.mul_two_nonpos (u x)
        have h2 := mul_pos (sub_pos.2 hτ1) (mul_self_pos.2 hux)
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ.1 h1]
    by_contra hne
    wlog hlt' : s < t generalizing s t with H
    · exact H t ht s hs h0' h0 he.symm hu3' ht0 hu3 hs0 (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm hne))
    by_cases hside : s < 0 ∧ 0 < t
    · have hu_s := hsign s hu3 hs0 h0
      have hu_t := hsign t hu3' ht0 h0'
      rw [(hloc _ hu3).2, (hloc _ hu3').2, add_right_inj, mul_right_inj' hν.ne'] at he
      rw [he] at hu_s
      have hst : u s * u t < 0 := by
        have : u s * u t = (p / ν) ^ 2 * (s * t) := by simp only [hu]; ring
        rw [this]
        exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hside.1 hside.2)
      nlinarith [mul_pos_of_neg_of_neg hu_s hu_t, mul_self_nonneg (-(1 - τ) * u t + τ * M (u t) 2)]
    · -- two crossings on one side
      have hsub' : Icc s t ⊆ Ioo (-ρ) ρ := fun x hx =>
        ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
      obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt'
        ((((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ)).continuous.comp_continuousOn
          hsm.continuousOn).mono hsub') (h0.trans h0'.symm)
      have hxI := hsub' (Ioo_subset_Icc_self hx)
      replace hx0 : deriv Γ x 0 = 0 := (hΓd hxI 0).deriv.symm.trans hx0
      have hxu : |u x| < 3 := by
        rw [hlt] at hu3 hu3' ⊢
        exact abs_lt.2 ⟨(abs_lt.1 hu3).1.trans hx.1, hx.2.trans (abs_lt.1 hu3').2⟩
      have hxne : x ≠ 0 := fun h => hside ⟨h ▸ hx.1, h ▸ hx.2⟩
      exact lt_irrefl (0 : ℝ) (by simpa [hx0] using hd0 x hxI hxu hxne)

/-- A fold in normal form pushed a little to one side is joined to the zoomed standard curve. -/
theorem IsFoldStage.foldStep_zoom (hP : IsFoldStage γ φ ρ R B z P Φ) (h : IsFold γ φ ρ R B z)
    (hp : p ≠ 0) (hrR : r ≤ R / 2)
    (hnf : ∀ s, |s| ≤ r → P s = !₂[γ s 0, z 1 + p * s, z 2 - p * s] ∧
      Φ s = EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (hS : IsFoldScale γ z d B p r μ ν) (hM : IsFoldModel M) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), 0 < v * M 0 0 →
      FoldStep γ φ ρ R B z d (0, foldShift R v P, Φ) (0, zoomTarget z μ ν p M P, Φ) := by
  set e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  have hμ := hS.width_pos
  have hν := hS.length_pos
  have hR := h.radius_pos
  have hap : 0 < |p| := abs_pos.2 hp
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hS.radius
  have hrI : r ∈ Ioo 0 ρ := ⟨hr, by linarith [h.lt]⟩
  obtain ⟨εc, hεc, hcur⟩ := Metric.eventually_nhds_iff.1 hP.curve
  set m := max (γ r 0) (γ (-r) 0)
  have hm : m < 0 := h.max_neg hrI
  have hsub : ∀ {s}, |s| ≤ r → s ∈ Ioo (-ρ) ρ := fun {s} hs =>
    ⟨by linarith [(abs_le.1 hs).1, hrI.2], by linarith [(abs_le.1 hs).2, hrI.2]⟩
  set c : ℝ := min (min εc μ) (-m / 2) with hc
  have hcpos : 0 < c := lt_min (lt_min hεc hμ) (by linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hcpos),
    self_mem_nhdsWithin] with v hv hv0 hvM τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, hc, lt_min_iff, lt_min_iff] at hv
  obtain ⟨⟨hvc, hvμ⟩, hvm⟩ := hv
  set w := (1 - τ) * v with hw
  have hwv : |w| ≤ |v| := by
    rw [hw, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2)]
    exact mul_le_of_le_one_left (abs_nonneg v) (by linarith [hτ.1])
  have hbase : IsFoldCurve γ φ ρ R B (foldShift R w P) Φ :=
    hcur (show dist w 0 < εc by rw [Real.dist_eq, sub_zero]; linarith)
  set u : ℝ → ℝ := fun s => p * s / ν with hu
  have hus : ∀ s, |u s| = |s| / (ν / |p|) := fun s => by
    rw [hu, abs_div, abs_mul, abs_of_pos hν]
    field_simp
  have hlt : ∀ {s : ℝ} {k : ℝ}, |u s| < k ↔ |s| < k * ν / |p| := fun {s k} => by
    rw [hus, div_lt_iff₀ (by positivity), mul_div_assoc]
  have hle : ∀ {s : ℝ} {k : ℝ}, |u s| ≤ k ↔ |s| ≤ k * ν / |p| := fun {s k} => by
    rw [hus, div_le_iff₀ (by positivity), mul_div_assoc]
  set k : ℝ → ℝ := fun s => τ * foldBump 6 (u s) with hk
  have hkI : ∀ s, k s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg hτ.1 (foldBump_mem _ _).1,
      mul_le_one₀ hτ.2 (foldBump_mem _ _).1 (foldBump_mem _ _).2⟩
  set W : ℝ → Coords := fun s => P s + k s • (foldBox z μ ν ν (M (u s)) - P s) with hW
  set Γ := foldShift R w W with hΓ
  have hfun : (1 - τ) • foldShift R v P + τ • zoomTarget z μ ν p M P = Γ := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, foldShift, zoomTarget, hΓ, hW, hk, hu, hw]
    module
  have hout : ∀ s, 6 * ν / |p| ≤ |s| → W s = P s := fun s hs => by
    have hb : foldBump 6 (u s) = 0 := foldBump_eq_zero (by norm_num) (by
      rw [← not_lt, hlt, not_lt]; exact hs)
    simp [hW, hk, hb]
  -- the coordinates in the normal part
  have hX : ∀ s, Γ s 0 = (1 - k s) * γ s 0 + k s * (μ * M (u s) 0) + w * foldBump R s :=
    fun s => by
      simp [hΓ, foldShift_apply_zero, hW, foldBox, h.level, hP.zero]
      ring
  have hY : ∀ s, |s| ≤ r → Γ s 1 = z 1 + ν * (u s + k s * (M (u s) 1 - u s)) := fun s hs => by
    rw [hΓ, foldShift_apply_of_ne _ _ _ _ (by decide)]
    simp [hW, foldBox, (hnf s hs).1, hu]
    field_simp
    ring
  have hH : ∀ s, |s| ≤ r → Γ s 2 = z 2 + ν * (-(1 - k s) * u s + k s * M (u s) 2) := fun s hs => by
    rw [hΓ, foldShift_apply_of_ne _ _ _ _ (by decide)]
    simp [hW, foldBox, (hnf s hs).1, hu]
    field_simp
    ring
  have hsm : ContDiffOn ℝ ∞ Γ (Ioo (-ρ) ρ) := by
    have hu' : ContDiff ℝ ∞ u := (contDiff_const.mul contDiff_id).div_const ν
    have hk' : ContDiff ℝ ∞ k := contDiff_const.mul ((contDiff_foldBump 6).comp hu')
    have hbox : ContDiff ℝ ∞ fun s => foldBox z μ ν ν (M (u s)) := by
      rw [contDiff_euclidean]
      intro i
      have := (contDiff_euclidean.1 (hM.contDiff.comp hu') i)
      fin_cases i <;> exact contDiff_const.add (contDiff_const.mul this)
    exact (hP.contDiffOn.add (hk'.contDiffOn.smul (hbox.contDiffOn.sub hP.contDiffOn))).add
      ((contDiff_const.mul (contDiff_foldBump R)).smul contDiff_const).contDiffOn
  have hΓd : ∀ {s}, s ∈ Ioo (-ρ) ρ → ∀ i, HasDerivAt (fun t => Γ t i) (deriv Γ s i) s :=
    fun {s} hs i => hasDerivAt_apply ((hsm.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt i
  have hu1 : ∀ s, HasDerivAt u (p / ν) s := fun s =>
    (((hasDerivAt_id s).const_mul p).div_const ν).congr_deriv (by simp)
  have hYd : ∀ s, |s| < r → ∃ e, deriv Γ s 1 = p * e ∧ 0 ≤ e ∧
      (e = 0 → k s = 1 ∧ deriv (fun u => M u 1) (u s) = 0) := fun s hs => by
    obtain ⟨e, he, he0, he1⟩ := deriv_interp hM hτ (u s)
    refine ⟨e, (hΓd (hsub hs.le) 1).unique ?_, he0, he1⟩
    refine (((he.comp s (hu1 s)).const_mul ν).const_add (z 1)).congr_of_eventuallyEq ?_
      |>.congr_deriv (by field_simp)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht
    rw [hY t (le_of_lt ht)]
    rfl
  have hcurve : IsFoldCurve γ φ ρ R B Γ Φ := by
    refine ⟨hsm, hbase.continuousOn, fun s hs => ?_, fun s hs hR' =>
      ⟨?_, (hbase.eq_of_le s hs hR').2⟩,
      fun s hs => ?_, ?_⟩
    · by_cases hsr : |s| < r
      swap
      · have heq : deriv Γ s = deriv (foldShift R w P) s := by
          refine (?_ : Γ =ᶠ[𝓝 s] foldShift R w P).deriv_eq
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
            (hS.radius.trans_le (not_lt.1 hsr))] with t ht
          rw [hΓ, foldShift, foldShift, hout t (le_of_lt ht)]
        rw [heq]
        exact hbase.indep s hs
      rw [(hnf s hsr.le).2]
      obtain ⟨e, he, -, he1⟩ := hYd s hsr
      by_cases hY0 : deriv Γ s 1 = 0
      swap
      · exact linearIndependent_of_one_ne_zero hY0 (by simp) (by simp)
      obtain ⟨hks, hM0⟩ := he1 ((mul_eq_zero.1 (he ▸ hY0)).resolve_left hp)
      have hu0 : u s ≠ 0 := fun h0 => hM.deriv_pos.ne' (h0 ▸ hM0)
      have hτ1 : w = 0 := by
        have : τ = 1 := le_antisymm hτ.2
          (hks ▸ mul_le_of_le_one_right hτ.1 (foldBump_mem 6 (u s)).2)
        simp [hw, this]
      have hk0 : HasDerivAt k 0 s := by
        have hmax : IsLocalMax k s := Eventually.of_forall fun t => by
          rw [hks]
          exact (hkI t).2
        have hd : DifferentiableAt ℝ k s :=
          ((contDiff_foldBump 6).differentiable (by simp) _).comp s
            (hu1 s).differentiableAt |>.const_mul τ
        exact hmax.deriv_eq_zero ▸ hd.hasDerivAt
      have hX' : deriv Γ s 0 = μ * (deriv (fun u => M u 0) (u s) * (p / ν)) := by
        refine (hΓd (hsub hsr.le) 0).unique ?_
        rw [show (fun t => Γ t 0) =
          fun t => (1 - k t) * γ t 0 + k t * (μ * M (u t) 0) + w * foldBump R t from funext hX]
        refine ((((hk0.const_sub 1).mul (hasDerivAt_apply (h.hasDerivAt (hsub hsr.le)) 0)).add
          (hk0.mul ((((contDiff_euclidean.1 hM.contDiff 0).differentiable (by simp)
            (u s)).hasDerivAt.comp s (hu1 s)).const_mul μ))).add
          (((contDiff_foldBump R).differentiable (by simp) s).hasDerivAt.const_mul w)).congr_deriv
            ?_
        simp [hks, hτ1]
      have hne : deriv Γ s 0 ≠ 0 := by
        rw [hX']
        refine mul_ne_zero hμ.ne' (mul_ne_zero (fun h0 => ?_) (div_ne_zero hp hν.ne'))
        simpa [h0] using hM.mul_deriv_neg _ hu0
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h1 : a * deriv Γ s 0 = 0 := by simpa using congrArg (fun x : Coords => x 0) hab
      obtain rfl := (mul_eq_zero.1 h1).resolve_right hne
      exact ⟨rfl, by simpa using congrArg (fun x : Coords => x 2) hab⟩
    · rw [hΓ, foldShift, hout s (by linarith [hS.radius])]
      exact (hbase.eq_of_le s hs hR').1
    · by_cases hsr : 6 * ν / |p| ≤ |s|
      · rw [hΓ, foldShift, hout s hsr]
        exact hbase.mem s hs
      · have h6 : |u s| ≤ 6 := (hlt.2 (not_le.1 hsr)).le
        have hmemM : foldBox z μ ν ν (M (u s)) ∈ B :=
          hS.mem _ (hM.abs_zero_le _ h6) ((hM.abs_one_le _).trans (by norm_num))
            ((hM.abs_two_le _).trans (by norm_num))
        -- the segment to a point of the box
        have hPv : foldShift R v P s ∈ B :=
          (hcur (show dist v 0 < εc by rw [Real.dist_eq, sub_zero]; exact hvc)).mem s hs
        have hb := foldBump_mem 6 (u s)
        have hP0 : foldShift R w P s ∈ B := hbase.mem s hs
        have hT : zoomTarget z μ ν p M P s ∈ B := by
          have h1 := h.convex ((hcur (show dist (0 : ℝ) 0 < εc by simpa using hεc)).mem s hs) hmemM
            (sub_nonneg.2 hb.2) hb.1 (sub_add_cancel 1 (foldBump 6 (u s)))
          refine Eq.mp (congrArg (· ∈ B) ?_) h1
          simp only [foldShift, zoomTarget, hu, zero_mul, zero_smul, add_zero]
          module
        have h1 := h.convex hPv hT (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
        refine Eq.mp (congrArg (· ∈ B) ?_) h1
        rw [← hfun]
        rfl
    · refine injOn_of_inner (Γ' := foldShift R w P) hS.radius.le (fun s _ hs => ?_) hbase.injOn ?_
        fun s hs t ht hsr htr => ?_
      · rw [hΓ, foldShift, foldShift, hout s hs]
      · rintro s ⟨hs, hsr⟩ t ⟨ht, htr⟩ hst
        by_contra hne
        wlog hst' : s < t generalizing s t with H
        · exact H ht htr hs hsr hst.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.1 hst') (Ne.symm hne))
        have hmono : MonotoneOn (fun x => p * Γ x 1) (Ioo (-r) r) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
            (continuousOn_const.mul (((EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ)
              ).continuous.comp_continuousOn hsm.continuousOn |>.mono fun x hx =>
                hsub (abs_le.2 ⟨hx.1.le, hx.2.le⟩))) ?_ fun x hx => ?_
          · intro x hx
            rw [interior_Ioo] at hx
            exact ((hΓd (hsub (abs_le.2 ⟨hx.1.le, hx.2.le⟩)) 1).const_mul p).differentiableAt
              |>.differentiableWithinAt
          · rw [interior_Ioo] at hx
            obtain ⟨e, he, he0, -⟩ := hYd x (abs_lt.2 hx)
            rw [((hΓd (hsub (abs_le.2 ⟨hx.1.le, hx.2.le⟩)) 1).const_mul p).deriv, he, ← mul_assoc]
            exact mul_nonneg (mul_self_nonneg p) he0
        have hk1 : ∀ x ∈ Ioo s t, k x = 1 := by
          intro x hx
          have hxr : |x| < r := abs_lt.2
            ⟨(abs_lt.1 hsr).1.trans hx.1, hx.2.trans (abs_lt.1 htr).2⟩
          obtain ⟨e, he, -, he1⟩ := hYd x hxr
          refine (he1 ?_).1
          have hconst : (fun y => p * Γ y 1) =ᶠ[𝓝 x] fun _ => p * Γ s 1 := by
            filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
            have hyI : y ∈ Ioo (-r) r :=
              ⟨(abs_lt.1 hsr).1.trans hy.1, hy.2.trans (abs_lt.1 htr).2⟩
            refine le_antisymm ((hmono hyI (abs_lt.1 htr) hy.2.le).trans_eq ?_)
              (hmono (abs_lt.1 hsr) hyI hy.1.le)
            simp only [hst]
          have h0 := ((hΓd (hsub hxr.le) 1).const_mul p).deriv
          rw [hconst.deriv_eq, deriv_const, he, eq_comm, ← mul_assoc] at h0
          exact (mul_eq_zero.1 h0).resolve_left (mul_self_ne_zero.2 hp)
        have hk2 : ∀ x ∈ Icc s t, k x = 1 := by
          have hkc : Continuous k := continuous_const.mul
            ((contDiff_foldBump 6).continuous.comp
              ((continuous_const.mul continuous_id).div_const ν))
          intro x hx
          have hcl : x ∈ closure (Ioo s t) := by rwa [closure_Ioo hne]
          exact closure_minimal (fun y hy => hk1 y hy) (isClosed_eq hkc continuous_const) hcl
        have hw0 : w = 0 := by
          have : τ = 1 := le_antisymm hτ.2 (by
            rw [← hk2 s (left_mem_Icc.2 hst'.le)]
            exact mul_le_of_le_one_right hτ.1 (foldBump_mem 6 (u s)).2)
          simp [hw, this]
        have hval : ∀ x ∈ Icc s t, Γ x = foldBox z μ ν ν (M (u x)) := fun x hx => by
          simp [hΓ, hW, foldShift, hk2 x hx, hw0]
        rw [hval s (left_mem_Icc.2 hst'.le), hval t (right_mem_Icc.2 hst'.le)] at hst
        have := hM.injective (foldBox_injective hμ.ne' hν.ne' hν.ne' hst)
        simp only [hu] at this
        rw [div_left_inj' hν.ne', mul_right_inj' hp] at this
        exact hne this
      · have hsr6 : |u s| < 6 := hlt.2 hsr
        have hγs : max (γ r 0) (γ (-r) 0) / 2 < γ s 0 := by
          have hs6 : |s| ≤ 6 * ν / |p| := hsr.le
          have h6I : 6 * ν / |p| ∈ Ioo 0 ρ := ⟨by positivity, hS.radius.trans hrI.2⟩
          refine lt_of_lt_of_le (hS.sep.trans_le (min_le_left _ _)) ?_
          rcases le_total 0 s with h0 | h0
          · rw [abs_of_nonneg h0] at hs6
            exact (min_le_left _ _).trans
              (h.strictAntiOn_zero.antitoneOn ⟨h0, hs.2⟩ ⟨h6I.1.le, h6I.2⟩ hs6)
          · rw [abs_of_nonpos h0] at hs6
            exact (min_le_right _ _).trans (h.strictMonoOn_zero.monotoneOn
              ⟨by linarith [h6I.2], by linarith [h6I.1]⟩ ⟨hs.1, h0⟩ (by linarith))
        have hMs : m / 2 < μ * M (u s) 0 := by
          have := (abs_le.1 (hM.abs_zero_le _ hsr6.le)).1
          nlinarith [hS.sep.trans_le (min_le_right _ _)]
        have hkt : k t = 0 := by
          have hb : foldBump 6 (u t) = 0 := foldBump_eq_zero (by norm_num) (by
            rw [← not_lt, hlt, not_lt]; exact hS.radius.le.trans htr)
          simp [hk, hb]
        have hk' := hkI s
        have h1 : γ t 0 ≤ m := h.zero_le_max hr.le ht htr
        have hbt := foldBump_mem R t
        rw [hX, hX, hkt, foldBump_eq_one (s := s) hR (by linarith [hS.radius, hsr.le])]
        have h3 : w * foldBump R t - w * 1 ≤ |v| := by
          rw [← mul_sub]
          refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
          refine (mul_le_of_le_one_right (abs_nonneg w) (abs_le.2 ?_)).trans hwv
          constructor <;> linarith [hbt.1, hbt.2]
        nlinarith [mul_le_mul_of_nonneg_left hγs.le (sub_nonneg.2 hk'.2),
          mul_le_mul_of_nonneg_left hMs.le hk'.1]
  -- the crossings are in the middle of the box
  have hmid : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 = 0 → |u s| < 3 := by
    intro s hs h0
    by_contra hge
    rw [hlt, not_lt] at hge
    have h1 : γ s 0 ≤ -3 * μ := hS.side ▸ h.zero_le_max (by positivity) hs hge
    have hwb : w * foldBump R s ≤ |v| := by
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
      refine (mul_le_of_le_one_right (abs_nonneg w) ?_).trans hwv
      rw [abs_of_nonneg (foldBump_mem R s).1]
      exact (foldBump_mem R s).2
    rw [hX] at h0
    have hk' := hkI s
    have hM4 : k s * (μ * M (u s) 0) ≤ k s * (μ * -4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM.zero_le _ (by rw [← not_lt, hlt, not_lt]; exact hge)) hμ.le)
      hk'.1
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hk'.2), mul_nonneg hk'.1 hμ.le]
  have h3r : ∀ {s}, |u s| < 3 → |s| < r := fun {s} hs => by
    have := hlt.1 hs
    have : 3 * ν / |p| ≤ 6 * ν / |p| := by gcongr; norm_num
    linarith [hS.radius]
  have hloc : ∀ {s}, |u s| < 3 → Γ s 0 = (1 - τ) * (γ s 0 + v) + τ * (μ * M (u s) 0) ∧
      Γ s 2 = z 2 + ν * (-(1 - τ) * u s + τ * M (u s) 2) := fun {s} hs => by
    have hb : k s = τ := by
      simp [hk, foldBump_eq_one (r := 6) (by norm_num) (show |u s| ≤ 6 / 2 by linarith)]
    rw [hX, hH s (h3r hs).le, hb,
      foldBump_eq_one (s := s) hR (by linarith [(h3r hs)]), hw]
    exact ⟨by ring, rfl⟩
  have hcross : HasFoldCrossings ρ 0 z d Γ :=
    hasFoldCrossings_interp h hM hμ hν hS.height hp hτ hv0 hvM hsm hmid fun s hs => hloc hs
  refine ⟨?_, ?_, by simpa using (by linarith [hS.height] : 0 < d)⟩
  · have hΦ : (1 - τ) • Φ + τ • Φ = Φ := by module
    simpa [hfun, hΦ] using hcurve
  · simpa [hfun] using hcross

/-- **A fold in the two standard positions.**  Pushed towards the level it is joined to the
standard curve crossing it twice, pushed away to the one which does not meet it. -/
theorem IsFold.exists_models (h : IsFold γ φ ρ R B z) (hd : 0 < d) (hσ : σ ≠ 0)
    (hσ' : deriv γ 0 2 ≠ 0 → 0 < σ * deriv γ 0 2) :
    ∃ μ ν p Φ Tp Tm, 0 < μ ∧ 0 < ν ∧ p ≠ 0 ∧ 8 * ν < d ∧
      (∀ m : Coords, (∀ i, |m i| ≤ 3) → foldBox z μ ν ν m ∈ B) ∧
      (∀ s, |p * s| ≤ 3 * ν → s ∈ Ioo (-ρ) ρ ∧
        Φ s = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
        Tm s = foldBox z μ ν ν (foldTurn (p * s / ν)) ∧
        Tp s = foldBox z μ ν ν (foldCap (p * s / ν))) ∧
      (∀ s, 2 * ν ≤ |p * s| → Tm s = Tp s) ∧
      (∀ s ∈ Ioo (-ρ) ρ, 3 * ν < |p * s| → Tp s 0 < -3 * μ) ∧
      (∀ᶠ v in 𝓝[>] (0 : ℝ), Separates γ ρ R σ v γ →
        Relation.EqvGen (FoldStep γ φ ρ R B z d) (v, γ, φ) (0, Tm, Φ)) ∧
      ∀ᶠ v in 𝓝[<] (0 : ℝ),
        Relation.EqvGen (FoldStep γ φ ρ R B z d) (v, γ, φ) (0, Tp, Φ) := by
  obtain ⟨P, Φ, p, r, hp, hr, hrR, hP, hnf, hjoin⟩ := h.exists_normalForm hd hσ hσ'
  obtain ⟨μ, ν, hS⟩ := h.exists_isFoldScale hd hp hr hrR
  have hap : 0 < |p| := abs_pos.2 hp
  have hν := hS.length_pos
  have hsep : ∀ v < (0 : ℝ), Separates γ ρ R σ v γ := by
    intro v hv s hs s' _ _ h0 _
    have h1 : γ s 0 ≤ 0 := by
      by_cases hs0 : s = 0
      · rw [hs0, h.apply_zero, h.level]
      · exact (h.zero_neg hs hs0).le
    by_cases hs0 : s = 0
    · rw [hs0, h.apply_zero, h.level, foldBump_eq_one h.radius_pos
        (by simpa using (half_pos h.radius_pos).le)] at h0
      linarith
    · nlinarith [h.zero_neg hs hs0, (foldBump_mem R s).1]
  refine ⟨μ, ν, p, Φ, zoomTarget z μ ν p foldCap P, zoomTarget z μ ν p foldTurn P,
    hS.width_pos, hν, hp, hS.height,
    fun m hm => hS.mem m ((hm 0).trans (by norm_num)) ((hm 1).trans (by norm_num))
      ((hm 2).trans (by norm_num)), fun s hs => ?_, fun s hs => ?_, fun s hs h3 => ?_, ?_, ?_⟩
  · have hsr : |s| ≤ r := by
      have h1 : |s| ≤ 3 * ν / |p| := by rw [le_div_iff₀ hap, ← abs_mul, mul_comm]; exact hs
      have : 3 * ν / |p| ≤ 6 * ν / |p| := by gcongr; norm_num
      linarith [hS.radius]
    exact ⟨⟨by linarith [(abs_le.1 hsr).1, h.lt, h.radius_pos],
      by linarith [(abs_le.1 hsr).2, h.lt, h.radius_pos]⟩, (hnf s hsr).2,
      zoomTarget_of_le hν hs, zoomTarget_of_le hν hs⟩
  · rw [zoomTarget, zoomTarget, foldTurn_eq_foldCap (by
      rw [abs_div, abs_of_pos hν, le_div_iff₀ hν]; exact hs)]
  · have hge : 3 * ν / |p| < |s| := by rw [div_lt_iff₀ hap, ← abs_mul, mul_comm s]; exact h3
    have h0I : 3 * ν / |p| ∈ Ioo 0 ρ := ⟨by positivity, hge.trans (abs_lt.2 hs)⟩
    have hγ : γ s 0 < -3 * μ := by
      rw [← hS.side]
      rcases lt_abs.1 hge with h1 | h1
      · exact lt_max_of_lt_left (h.strictAntiOn_zero ⟨h0I.1.le, h0I.2⟩
          ⟨by linarith [h0I.1], hs.2⟩ h1)
      · exact lt_max_of_lt_right (h.strictMonoOn_zero ⟨hs.1, by linarith [h0I.1]⟩
          ⟨by linarith [h0I.2], by linarith [h0I.1]⟩ (by linarith))
    have hM4 := isFoldModel_foldCap.zero_le (p * s / ν) (by
      rw [abs_div, abs_of_pos hν, le_div_iff₀ hν]; exact h3.le)
    have hb := foldBump_mem 6 (p * s / ν)
    have hX : zoomTarget z μ ν p foldCap P s 0 = (1 - foldBump 6 (p * s / ν)) * γ s 0 +
        foldBump 6 (p * s / ν) * (μ * foldCap (p * s / ν) 0) := by
      simp [zoomTarget, foldBox, h.level, hP.zero]
      ring
    rw [hX]
    rcases hb.2.eq_or_lt with hb1 | hb1
    · rw [hb1]
      nlinarith [hS.width_pos]
    · nlinarith [mul_lt_mul_of_pos_left hγ (sub_pos.2 hb1), mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM4 hS.width_pos.le) hb.1, mul_nonneg hb.1 hS.width_pos.le]
  · filter_upwards [hjoin.filter_mono (nhdsWithin_mono _ fun v (hv : 0 < v) => hv.ne'),
      (hP.foldStep_zoom h hp hrR hnf hS isFoldModel_foldTurn).filter_mono
        (nhdsWithin_mono _ fun v (hv : 0 < v) => hv.ne'), self_mem_nhdsWithin] with v a b hv hs
    exact (a hs).trans _ _ _
      (.rel _ _ (b (by rw [foldTurn_zero_zero]; exact mul_pos hv (by norm_num))))
  · filter_upwards [hjoin.filter_mono (nhdsWithin_mono _ fun v (hv : v < 0) => hv.ne),
      (hP.foldStep_zoom h hp hrR hnf hS isFoldModel_foldCap).filter_mono
        (nhdsWithin_mono _ fun v (hv : v < 0) => hv.ne), self_mem_nhdsWithin] with v a b hv
    exact (a (hsep v hv)).trans _ _ _
      (.rel _ _ (b (mul_pos_of_neg_of_neg hv (by linarith [foldCap_zero_le 0]))))

end Skein.SLnCut
