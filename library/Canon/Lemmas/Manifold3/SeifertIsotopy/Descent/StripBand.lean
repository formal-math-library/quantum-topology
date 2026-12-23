/-
The closed band over a strip of a frame, with the spots blown up.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartTorus
import Mathlib.Analysis.Convex.Contractible

/-!
# The band over a strip

With the spots blown up a strip of a frame becomes the closed band `k/2 ≤ x ≤ (k+1)/2` in the
coordinates `(x, ψ)`, and the chart, continued by the banks on the slits, carries the band into
the part of the level. The band is convex, so paths there with the same ends have homotopic
images. Its points at the heights `n + 3/4` on either edge go to one point of the bottom circle on
the dividing one.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.bandMap`, `Manifold3.SeifertIsotopy.LevelFrame.bandPath`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.continuousOn_bandMap`
* `Manifold3.SeifertIsotopy.LevelFrame.bandPath_homotopic`
* `Manifold3.SeifertIsotopy.LevelFrame.bandMap_corner`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

/-- The closed band over the strip with index `k`. -/
def band (k : ℤ) : Set (ℝ × ℝ) :=
  Icc ((k : ℝ) / 2) ((k + 1) / 2) ×ˢ univ

theorem mem_band {k : ℤ} {q : ℝ × ℝ} : q ∈ band k ↔ q.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := by
  simp [band]

theorem convex_band (k : ℤ) : Convex ℝ (band k) :=
  (convex_Icc _ _).prod convex_univ

theorem add_int_mem_band {k : ℤ} {q : ℝ × ℝ} (h : q ∈ band k) (n : ℤ) :
    (q.1, q.2 + n) ∈ band k :=
  ⟨h.1, mem_univ _⟩

open Classical in
/-- The direction at the point of a slit with the height `v` from its middle. -/
def slitAngle (v : ℝ) : ℝ :=
  if h : ∃ θ ∈ Icc (-(π / 2)) (π / 2), bankHeight (Circle.exp θ) = v then h.choose else 0

theorem bankHeight_exp_half_pi : bankHeight (Circle.exp (π / 2)) = 1 / 4 := by
  rw [bankHeight, re_exp, im_exp, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

theorem bankHeight_exp_neg_half_pi : bankHeight (Circle.exp (-(π / 2))) = -(1 / 4) := by
  rw [bankHeight, re_exp, im_exp, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  norm_num

theorem exists_bankHeight_eq {v : ℝ} (hv : |v| ≤ 1 / 4) :
    ∃ θ ∈ Icc (-(π / 2)) (π / 2), bankHeight (Circle.exp θ) = v :=
  intermediate_value_Icc (by linarith [Real.pi_pos])
    (continuous_bankHeight.comp Circle.exp.continuous).continuousOn
    (show v ∈ Icc _ _ by
      rw [comp_apply, comp_apply, bankHeight_exp_neg_half_pi, bankHeight_exp_half_pi]
      exact ⟨(abs_le.1 hv).1, (abs_le.1 hv).2⟩)

theorem exp_slitAngle {θ : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    Circle.exp (slitAngle (bankHeight (Circle.exp θ))) = Circle.exp θ := by
  have h : ∃ t ∈ Icc (-(π / 2)) (π / 2), bankHeight (Circle.exp t) = bankHeight (Circle.exp θ) :=
    ⟨θ, hθ, rfl⟩
  rw [slitAngle, dif_pos h]
  refine eq_of_bankHeight_eq h.choose_spec.2 ?_
  rw [re_exp, re_exp]
  exact mul_nonneg (Real.cos_nonneg_of_mem_Icc h.choose_spec.1) (Real.cos_nonneg_of_mem_Icc hθ)

theorem slitAngle_mem (v : ℝ) : slitAngle v ∈ Icc (-(π / 2)) (π / 2) := by
  unfold slitAngle
  split_ifs with h
  · exact h.choose_spec.1
  · constructor <;> linarith [Real.pi_pos]

/-- The point of the band over a point of a small half disc at a spot of height zero. -/
def bandPolar (k : ℤ) (right : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < q.1 then liftPoint (sideSpot k right + q.1 * (sideDir right q.2 : ℂ))
  else ((sideSpot k right).re, 1 / 2 + bankHeight (Circle.exp q.2))

theorem continuousOn_bandPolar (k : ℤ) (right : Bool) :
    ContinuousOn (bandPolar k right) (Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)) := by
  have hdir := continuous_sideDir right
  rintro ⟨q, θ⟩ ⟨hq, hθ⟩
  rcases hq.1.eq_or_lt with h0 | h0
  · obtain rfl : q = 0 := h0.symm
    refine ((?_ : ContinuousWithinAt (bandPolar k right) ({0} ×ˢ univ) (0, θ)).union
      (?_ : ContinuousWithinAt (bandPolar k right) (Ioi 0 ×ˢ univ) (0, θ))).mono ?_
    · refine ContinuousWithinAt.congr
        (f := fun x : ℝ × ℝ => ((sideSpot k right).re, 1 / 2 + bankHeight (Circle.exp x.2))) ?_
        (fun x hx => ?_) ?_
      · refine (continuous_const.prodMk ?_).continuousWithinAt
        have := continuous_bankHeight
        fun_prop
      · rw [bandPolar, hx.1, if_neg (lt_irrefl _)]
      · rw [bandPolar, if_neg (lt_irrefl _)]
    · have hval : bandPolar k right (0, θ) = ((sideSpot k right).re,
          (sideSpot k right).im + 1 / 2 + bankHeight (sideDir right θ)) := by
        rw [bandPolar, if_neg (lt_irrefl _)]
        cases right
        · simp [sideSpot, sideDir]
        · simp only [sideSpot, sideDir, cond_true, bankHeight_exp_pi_sub]
          simp
      rw [ContinuousWithinAt, hval]
      refine Tendsto.congr' ?_
        ((tendsto_liftPoint_bank (sideSpot_mem k right) (sideDir right θ)).comp
          (?_ : Tendsto (fun x : ℝ × ℝ => (x.1, sideDir right x.2))
            (𝓝[Ioi 0 ×ˢ univ] ((0 : ℝ), θ)) (𝓝[>] 0 ×ˢ 𝓝 (sideDir right θ))))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (if_pos hx.1).symm
      · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Tendsto.prodMap tendsto_id (hdir.tendsto θ)
    · rintro ⟨x, y⟩ ⟨hx, -⟩
      rcases hx.1.eq_or_lt with e | e
      · exact Or.inl ⟨e.symm, trivial⟩
      · exact Or.inr ⟨e, trivial⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have hev : (fun x : ℝ × ℝ => liftPoint (sideSpot k right + x.1 * (sideDir right x.2 : ℂ))) =ᶠ[
        𝓝 (q, θ)] bandPolar k right := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h0] with x hx
      exact (if_pos hx).symm
    refine ContinuousAt.congr ?_ hev
    exact ContinuousAt.comp' (continuousAt_liftPoint ((side_point_mem k right hq hθ).2 h0))
      (continuous_sidePoint k right).continuousAt

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β)

open Classical in
/-- The chart on the band over a strip, continued by the banks on the slits. -/
def bandMap (k : ℤ) (q : ℝ × ℝ) : M :=
  if q ∈ slits then
    Φ.bank (sideSpot k false) (Circle.exp (slitAngle (Int.fract q.2 - 1 / 2)))
  else Φ.chart ⟨q.1, collapse q.1 q.2⟩

theorem bandMap_of_notMem {k : ℤ} {q : ℝ × ℝ} (h : q ∉ slits) :
    Φ.bandMap k q = Φ.chart ⟨q.1, collapse q.1 q.2⟩ :=
  if_neg h

theorem bandMap_liftPoint {k : ℤ} {z : ℂ} (hz : z ∉ spots) :
    Φ.bandMap k (liftPoint z) = Φ.chart z := by
  rw [Φ.bandMap_of_notMem (liftPoint_notMem hz)]
  congr 1
  exact Complex.ext rfl (collapse_liftPoint z)

theorem bank_sideSpot (k : ℤ) (right : Bool) (θ : ℝ) :
    Φ.bank (sideSpot k right) (sideDir right θ) =
      Φ.bank (sideSpot k false) (Circle.exp θ) := by
  cases right
  · rfl
  · rw [show sideSpot k true = sideSpot k false + ((1 / 2 : ℝ) : ℂ) from
      Complex.ext (by simp [sideSpot]; ring) (by simp [sideSpot])]
    exact Φ.bank_half _ (sideSpot_mem k false) _ _
      (by rw [sideDir_re, re_exp, cond_true]) (by rw [sideDir_im, im_exp])

theorem bandMap_slit {k n : ℤ} {x : ℝ} (hx : Real.sin (2 * π * x) = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    Φ.bandMap k (x, n + 1 / 2 + bankHeight (Circle.exp θ)) =
      Φ.bank (sideSpot k false) (Circle.exp θ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_bankHeight_le (Circle.exp θ))
  have hfr : Int.fract ((n : ℝ) + 1 / 2 + bankHeight (Circle.exp θ)) - 1 / 2 =
      bankHeight (Circle.exp θ) := by
    rw [Int.fract, Int.floor_eq_iff.2 (⟨by linarith, by linarith⟩ :
      ((n : ℤ) : ℝ) ≤ n + 1 / 2 + bankHeight (Circle.exp θ) ∧
        (n : ℝ) + 1 / 2 + bankHeight (Circle.exp θ) < n + 1)]
    ring
  rw [bandMap, if_pos ⟨hx, (cos_nonpos_iff _).2 (by rw [hfr]; exact abs_bankHeight_le _)⟩, hfr,
    exp_slitAngle hθ]

theorem bandMap_bandPolar (k : ℤ) (right : Bool) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)) :
    Φ.bandMap k (bandPolar k right q) = Φ.polarChart k right q := by
  obtain ⟨x, θ⟩ := q
  rcases hq.1.1.eq_or_lt with h0 | h0
  · obtain rfl : x = 0 := h0.symm
    rw [bandPolar, polarChart, if_neg (lt_irrefl _), if_neg (lt_irrefl _), Φ.bank_sideSpot,
      ← Φ.bandMap_slit (n := 0) (x := (sideSpot k right).re) ?_ hq.2, Int.cast_zero, zero_add]
    obtain ⟨m, _, hm, _⟩ := sideSpot_mem k right
    rw [hm, show 2 * π * ((m : ℝ) / 2) = m * π by ring, Real.sin_int_mul_pi]
  · rw [bandPolar, polarChart, if_pos h0, if_pos h0,
      Φ.bandMap_liftPoint ((side_point_mem k right hq.1 hq.2).2 h0)]

/-- The band map has the vertical period of the frame. -/
theorem bandMap_add_int (k : ℤ) (q : ℝ × ℝ) (n : ℤ) :
    Φ.bandMap k (q.1, q.2 + n) = Φ.bandMap k q := by
  have hiff : (q.1, q.2 + n) ∈ slits ↔ q ∈ slits := by
    simpa using add_int_mem_slits_iff q.1 q.2 0 n
  by_cases h : q ∈ slits
  · rw [bandMap, if_pos (hiff.2 h), bandMap, if_pos h, Int.fract_add_intCast]
  · rw [Φ.bandMap_of_notMem (mt hiff.1 h), Φ.bandMap_of_notMem h, collapse_add_int]
    refine ((Φ.chart_eq_iff _ (mt (collapse_mem_spots_iff q.1 q.2).1 h) _ ?_).2
      ⟨0, n, Complex.ext (by simp) (by simp)⟩).symm
    exact fun hs => h (hiff.1 ((collapse_mem_spots_iff q.1 (q.2 + n)).1
      (by rwa [collapse_add_int])))

/-- **The band map is continuous.** -/
theorem continuousOn_bandMap [T2Space M] (k : ℤ) : ContinuousOn (Φ.bandMap k) (band k) := by
  intro q hq
  by_cases hs : q ∈ slits
  swap
  · refine ContinuousAt.continuousWithinAt ?_
    have hopen : IsOpen slitsᶜ :=
      ((isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
        continuous_const).inter (isClosed_le (Real.continuous_cos.comp
          (continuous_const.mul continuous_snd)) continuous_const)).isOpen_compl
    refine ContinuousAt.congr (f := fun p : ℝ × ℝ => Φ.chart ⟨p.1, collapse p.1 p.2⟩) ?_
      ((hopen.eventually_mem hs).mono fun p hp => (Φ.bandMap_of_notMem hp).symm)
    refine ContinuousAt.comp' (g := Φ.chart)
      (f := fun p : ℝ × ℝ => (⟨p.1, collapse p.1 p.2⟩ : ℂ))
      (Φ.continuousAt_chart (mt (collapse_mem_spots_iff q.1 q.2).1 hs))
      (Continuous.continuousAt ?_)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk continuous_collapse)
  -- a neighbourhood of a slit is covered by half a disc
  set n := ⌊q.2⌋
  obtain ⟨right, hx⟩ : ∃ right, q.1 = (sideSpot k right).re := by
    obtain ⟨m, hm⟩ := (width_eq_zero_iff q.1).1 (abs_eq_zero.2 hs.1)
    obtain ⟨h1, h2⟩ := mem_band.1 hq
    rw [hm] at h1 h2
    have a : k ≤ m := by exact_mod_cast (by linarith : (k : ℝ) ≤ m)
    have b : m ≤ k + 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ k + 1)
    rcases (show m = k ∨ m = k + 1 by omega) with rfl | rfl
    · exact ⟨false, hm⟩
    · exact ⟨true, by rw [hm]; simp [sideSpot]⟩
  set v := Int.fract q.2 - 1 / 2
  have hv : |v| ≤ 1 / 4 := (cos_nonpos_iff q.2).1 hs.2
  set S : Set (ℝ × ℝ) := Icc 0 (1 / 8) ×ˢ Icc (-(π / 2)) (π / 2)
  have him : ContinuousOn (Φ.bandMap k) (bandPolar k right '' S) :=
    continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc) (continuousOn_bandPolar k right)
      ((Φ.continuousOn_polarChart k right).congr fun p hp => Φ.bandMap_bandPolar k right hp)
  have hc : collapse q.1 (q.2 - n) = 0 := by
    rw [show q.2 - n = ((0 : ℤ) : ℝ) + 1 / 2 + v by
        show q.2 - n = _ + (Int.fract q.2 - 1 / 2)
        rw [← Int.self_sub_floor]
        push_cast
        ring,
      collapse_of_mem _ _ (by linarith [(abs_le.1 hv).1]) (by linarith [(abs_le.1 hv).2]),
      show width q.1 = 0 from abs_eq_zero.2 hs.1, stretch_zero_left, clamp_of_mem hv]
    simp
  set q₀ : ℝ × ℝ := (q.1, q.2 - n)
  have hnear : bandPolar k right '' S ∈ 𝓝[band k] q₀ := by
    have hz : Tendsto (fun p : ℝ × ℝ => (⟨p.1, collapse p.1 p.2⟩ : ℂ)) (𝓝[band k] q₀)
        (𝓝 (sideSpot k right)) := by
      rw [show sideSpot k right = (⟨q.1, collapse q.1 (q.2 - n)⟩ : ℂ) from
        Complex.ext hx.symm (by rw [hc]; rfl)]
      exact ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk continuous_collapse)).tendsto _).mono_left nhdsWithin_le_nhds
    have hv' : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[band k] q₀) (𝓝 (q.2 - n)) :=
      (continuous_snd.tendsto q₀).mono_left nhdsWithin_le_nhds
    have hψ : q.2 - n ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := abs_le.1 hv
      simp only [v, Int.fract, n] at h1 h2 ⊢
      constructor <;> linarith
    filter_upwards [hz (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8)),
      hv' (isOpen_Ioo.mem_nhds hψ), self_mem_nhdsWithin] with p hp hp2 hpb
    rw [mem_preimage, mem_ball, dist_eq_norm] at hp
    by_cases hps : p ∈ slits
    · -- on the slit itself
      have hpv := (cos_nonpos_iff p.2).1 hps.2
      obtain ⟨θ, hθ, he⟩ := exists_bankHeight_eq hpv
      refine ⟨(0, θ), ⟨⟨le_rfl, by norm_num⟩, hθ⟩, ?_⟩
      rw [bandPolar, if_neg (lt_irrefl _), he, Int.fract, Int.floor_eq_iff.2
        (⟨by simpa using hp2.1.le, by simpa using hp2.2⟩ : ((0 : ℤ) : ℝ) ≤ p.2 ∧ p.2 < (0 : ℤ) + 1)]
      refine Prod.ext ?_ (by simp)
      obtain ⟨m, hm⟩ := (width_eq_zero_iff p.1).1 (abs_eq_zero.2 hps.1)
      obtain ⟨j, _, hj, _⟩ := sideSpot_mem k right
      have hd := (Complex.abs_re_le_norm _).trans_lt hp
      rw [Complex.sub_re, hj, hm, ← sub_div, abs_div, abs_two] at hd
      have : m = j := by
        rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
        have : |(m : ℝ) - j| < 1 := by linarith
        exact_mod_cast this
      show (sideSpot k right).re = p.1
      rw [hj, hm, this]
    · set w := (⟨p.1, collapse p.1 p.2⟩ : ℂ) - sideSpot k right with hw
      have hw0 : w ≠ 0 := fun h => hps ((collapse_mem_spots_iff p.1 p.2).1
        (by rw [sub_eq_zero.1 (hw.symm.trans h)]; exact sideSpot_mem k right))
      obtain ⟨θ, hθ, he⟩ := exists_polar_half (w := ⟨(cond right (-1 : ℝ) 1) * w.re, w.im⟩) (by
        obtain ⟨h1, h2⟩ := mem_band.1 hpb
        cases right <;> simp [hw, sideSpot] <;> linarith)
      have hnorm : ‖(⟨(cond right (-1 : ℝ) 1) * w.re, w.im⟩ : ℂ)‖ = ‖w‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        congr 1
        cases right <;> simp [Complex.normSq_apply]
      rw [hnorm] at he
      refine ⟨(‖w‖, θ), ⟨⟨norm_nonneg _, hp.le⟩, hθ⟩, ?_⟩
      rw [bandPolar, if_pos (norm_pos_iff.2 hw0), show sideSpot k right +
        ((‖w‖ : ℝ) : ℂ) * (sideDir right θ : ℂ) = ⟨p.1, collapse p.1 p.2⟩ from ?_,
        liftPoint_collapse hps]
      have her := congrArg Complex.re he
      have hei := congrArg Complex.im he
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, re_exp, im_exp] at her hei
      rw [sub_eq_iff_eq_add'.1 hw.symm]
      refine congrArg _ (Complex.ext ?_ ?_)
      · rw [Complex.re_ofReal_mul, sideDir_re]
        cases right <;> simp at her ⊢ <;> linarith
      · rw [Complex.im_ofReal_mul, sideDir_im]
        linarith
  have h0 : ContinuousWithinAt (Φ.bandMap k) (band k) q₀ :=
    (him q₀ (mem_of_mem_nhdsWithin (by exact ⟨hq.1, trivial⟩) hnear)).mono_of_mem_nhdsWithin hnear
  refine ContinuousWithinAt.congr (f := Φ.bandMap k ∘ fun p : ℝ × ℝ => (p.1, p.2 - n)) ?_
    (fun p _ => ?_) ?_
  · exact ContinuousWithinAt.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - n)) (x := q) h0
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousWithinAt
      fun p hp => ⟨hp.1, trivial⟩
  all_goals
    simp only [comp_apply, sub_eq_add_neg, ← Int.cast_neg, Φ.bandMap_add_int]

/-- The band map keeps to the part of the level. -/
theorem bandMap_mem [T2Space M] {k : ℤ} {q : ℝ × ℝ} (hq : q ∈ band k) :
    Φ.bandMap k q ∈ Φ.part (stripPart k) ∩ L := by
  have hk0 : stripPart k ≠ 0 := by unfold stripPart; split_ifs <;> decide
  by_cases hs : q ∈ slits
  · obtain ⟨W, hW, -, hlifts⟩ := Φ.part_winding _ hk0
    obtain ⟨ℓ, hℓ, hWℓ, hends⟩ := hlifts k rfl
    rw [bandMap, if_pos hs]
    exact ((Φ.exists_bankLift rfl hW hℓ hWℓ hends).1 false _ (slitAngle_mem _)).2
  · have hns := mt (collapse_mem_spots_iff q.1 q.2).1 hs
    rw [Φ.bandMap_of_notMem hs]
    exact ⟨Φ.image_strip k ⟨_, ⟨mem_band.1 hq, hns⟩, rfl⟩, (Φ.chart_mem hns).1⟩

/-- The band map into the level, continued beyond the band. -/
def bandLift [T2Space M] (k : ℤ) : C(ℝ × ℝ, L) where
  toFun q := ⟨Φ.bandMap k
      ((projIcc ((k : ℝ) / 2) ((k + 1) / 2) (by linarith) q.1 : ℝ), q.2),
    (Φ.bandMap_mem (mem_band.2 (Subtype.coe_prop _))).2⟩
  continuous_toFun := by
    refine ((Φ.continuousOn_bandMap k).comp_continuous ?_ fun q =>
      mem_band.2 (Subtype.coe_prop _)).subtype_mk _
    exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      continuous_snd

theorem bandLift_coe [T2Space M] {k : ℤ} {q : ℝ × ℝ} (hq : q ∈ band k) :
    (Φ.bandLift k q : M) = Φ.bandMap k q := by
  simp [bandLift, projIcc_of_mem _ (mem_band.1 hq)]

/-- The image of the segment of the band between two points. -/
def bandPath [T2Space M] (k : ℤ) (q q' : ℝ × ℝ) : Path (Φ.bandLift k q) (Φ.bandLift k q') :=
  (Path.segment q q').map (Φ.bandLift k).continuous

/-- A path in the band has the image of the segment up to homotopy. -/
theorem bandPath_homotopic [T2Space M] {k : ℤ} {q q' : ℝ × ℝ} (p : Path q q') :
    (p.map (Φ.bandLift k).continuous).Homotopic (Φ.bandPath k q q') :=
  (SimplyConnectedSpace.paths_homotopic p (Path.segment q q')).map (Φ.bandLift k)

/-- The bank at height `3/4` is one point on all edges. -/
theorem bandMap_corner (k m n : ℤ) :
    Φ.bandMap k ((m : ℝ) / 2, n + 3 / 4) =
      Φ.bank (sideSpot 0 false) (Circle.exp (π / 2)) := by
  have hθ : π / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [show (n : ℝ) + 3 / 4 = n + 1 / 2 + bankHeight (Circle.exp (π / 2)) by
    rw [bankHeight_exp_half_pi]; ring, Φ.bandMap_slit ?_ hθ]
  · have hstep : ∀ j : ℤ, Φ.bank (sideSpot (j + 1) false) (Circle.exp (π / 2)) =
        Φ.bank (sideSpot j false) (Circle.exp (π / 2)) := fun j => by
      have h := Φ.bank_sideSpot j true (π / 2)
      rwa [show sideSpot j true = sideSpot (j + 1) false by simp [sideSpot],
        sideDir, cond_true, show π - π / 2 = π / 2 by ring] at h
    induction k with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih =>
      rw [← ih]
      exact ((congrArg (fun j => Φ.bank (sideSpot j false) (Circle.exp (π / 2)))
        (sub_add_cancel (-(i : ℤ)) 1)).symm.trans (hstep _)).symm
  · rw [show 2 * π * ((m : ℝ) / 2) = m * π by ring, Real.sin_int_mul_pi]

end LevelFrame

end Manifold3.SeifertIsotopy

end
