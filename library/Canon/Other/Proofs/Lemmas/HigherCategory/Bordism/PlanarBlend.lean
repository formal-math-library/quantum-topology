import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProfileTurn
import Mathlib.Topology.UnitInterval

/-!
# Turning a steep profile back

The turn of a profile on the grid of bands whose graph crosses the window in one sense only is
deformed to the turn which does nothing: the new time goes linearly to the clamp of the first
planar time while the angle goes to zero.

## Main definitions

* `Canon.Bordism.PlanarProfile.IsCrossing`: graphs crossing in the sense given by the orientation.
* `Canon.Bordism.PlanarProfile.blend`: the turn at a stage of the deformation.

## Main results

* `Canon.Bordism.PlanarProfile.isTurnOn_blend`: every stage is a turn over the grid of bands.
-/

open CategoryTheory Set Real
open scoped ContDiff

noncomputable section

namespace Canon.Bordism

variable {j r l : ℕ} {k : Fin (r + 2 + j) → ℕ}

namespace PlanarProfile

variable {a b : ℕ} {I : IntervalFamily a l} {J : IntervalFamily b l}

/-- Measured by the orientation, the graph does not rise, starts above the middle of the window
and ends below it. -/
structure IsCrossing (P : PlanarProfile I J) (ε : ℝ) : Prop where
  mul_deriv_nonpos : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ε * deriv (fun t ↦ P.fn (t, s)) t ≤ 0
  start : ∀ s, 0 < ε * (P.fn (0, s) - 1 / 2)
  finish : ∀ s, ε * (P.fn (1, s) - 1 / 2) < 0

theorem IsCrossing.reindex {d c : SimplexCategory} {I : IntervalFamily a d.len}
    {J : IntervalFamily b d.len} {P : PlanarProfile I J} {ε : ℝ} (h : P.IsCrossing ε)
    {a' b' : ℕ} (g : Fin (a' + 1) →o Fin (a + 1)) (g' : Fin (b' + 1) →o Fin (b + 1))
    (f : c ⟶ d) : (P.reindex g g' f).IsCrossing ε :=
  ⟨fun s ↦ h.mul_deriv_nonpos (TopologicalSimplex.map f s),
    fun s ↦ h.start (TopologicalSimplex.map f s), fun s ↦ h.finish (TopologicalSimplex.map f s)⟩

variable (P : PlanarProfile I J) (ε : ℝ) (u : C(TopologicalSimplex l, unitInterval))

/-- The new time at a stage of the deformation. -/
def blendTime (y : (ℝ × ℝ) × TopologicalSimplex l) : ℝ :=
  (1 - (u y.2 : ℝ)) * P.time ε y + u y.2 * bandClamp y.1.1

/-- The turn of a profile at a stage of the deformation. -/
def blend (j r : ℕ) : PlanarTurn j r l where
  time := P.blendTime ε u
  angle x := (1 - (u x.2 : ℝ)) * (ε * (π / 2) * min 1 (2 * lowerWeight x))
  weight x := middleWeight (P.blendTime ε u (planarPair x)) * max 0 (2 * lowerWeight x - 1)
  smooth := by
    have h := IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.1 + z.2 * bandClamp z.1.2)
      (((contDiff_const.sub contDiff_snd).mul (contDiff_fst.comp contDiff_fst)).add
        (contDiff_snd.mul (contDiff_bandClamp.comp (contDiff_snd.comp contDiff_fst))))
      (φ := fun s ↦ (u s : ℝ)) (continuous_subtype_val.comp u.continuous) univ
    have h' := IsSmoothAlongFibres.comp h ((P.isSmoothAlongFibres_time ε).prodMk
      (IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst)) isOpen_univ isOpen_univ
      (mapsTo_univ _ _)
    exact h'
  mem_Ioo y := by
    obtain ⟨h₀, h₁⟩ := P.time_mem_Ioo ε y
    obtain ⟨h₂, h₃⟩ := bandClamp_mem_Ioo y.1.1
    obtain ⟨hu₀, hu₁⟩ := (u y.2).2
    unfold blendTime
    constructor <;> rcases hu₀.eq_or_lt with h | h <;> nlinarith
  continuous_angle := ((continuous_const.sub (continuous_subtype_val.comp
      (u.continuous.comp continuous_snd))).mul (continuous_const.mul
        (continuous_const.min (continuous_const.mul continuous_lowerWeight))))
  continuous_weight := by
    refine (continuous_middleWeight.comp ?_).mul
      (continuous_const.max ((continuous_const.mul continuous_lowerWeight).sub continuous_const))
    have hu : Continuous fun x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l ↦ (u x.2 : ℝ) :=
      continuous_subtype_val.comp (u.continuous.comp continuous_snd)
    exact ((continuous_const.sub hu).mul
      ((continuousOn_univ.1 (P.isSmoothAlongFibres_time ε).continuousOn).comp
        continuous_planarPair)).add (hu.mul (contDiff_bandClamp.continuous.comp
          ((continuous_apply _).comp continuous_fst)))

theorem slopes_blend (x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l) :
    (P.blend ε u j r).slopeFst x = (1 - (u x.2 : ℝ)) * fibreDeriv (P.time ε) (planarPair x) (1, 0) +
        u x.2 * deriv bandClamp (x.1 (planarFst j r)) ∧
      (P.blend ε u j r).slopeSnd x =
        (1 - (u x.2 : ℝ)) * fibreDeriv (P.time ε) (planarPair x) (0, 1) := by
  have hc : HasFDerivAt (fun e : ℝ × ℝ ↦ bandClamp e.1)
      (deriv bandClamp (planarPair x).1.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) (planarPair x).1 :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) _
      ((contDiff_bandClamp.differentiable (by simp)) _).hasDerivAt hasFDerivAt_fst
  have h : HasFDerivAt (fun e : ℝ × ℝ ↦ P.blendTime ε u (e, x.2)) _ (planarPair x).1 :=
    (((P.isSmoothAlongFibres_time ε).hasFDerivAt (q := planarPair x) (mem_univ _)).const_mul
      (1 - (u x.2 : ℝ))).add (hc.const_mul (u x.2 : ℝ))
  have e : fibreDeriv (P.blend ε u j r).time (planarPair x) = _ := h.fderiv
  simp only [PlanarTurn.slopeFst, PlanarTurn.slopeSnd, e]
  simp [planarPair]

end PlanarProfile

namespace PlanarProfile

variable {P : PlanarProfile (bandIntervals (k (planarFst j r)) l)
    (bandIntervals (k (planarSnd j r)) l)} {ε : ℝ}
    {x : (Fin (r + 2 + j) → ℝ) × TopologicalSimplex l}

theorem band_mem_Icc {a : ℕ} (ha : a ≠ 0) {s : TopologicalSimplex l} {t : ℝ} (p : Fin (a + 1))
    (ht : t ∈ Icc ((bandIntervals a l).lo p s) ((bandIntervals a l).hi p s)) :
    t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  by_cases hp : p = 0
  · exact Or.inl (ht.2.trans_eq (if_pos ⟨hp, ha⟩))
  · exact Or.inr ((le_of_eq (if_neg hp).symm).trans ht.1)

/-- A crossing profile takes the new time to the clamp over both bands. -/
theorem time_eq_bandClamp (hε : ε * ε = 1) (hP : P.IsCrossing ε) (hk : k (planarFst j r) ≠ 0)
    (hx : x ∈ (bandGrid k l).box) (ht : x.1 (planarFst j r) ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 (planarFst j r)) :
    P.time ε (planarPair x) = bandClamp (x.1 (planarFst j r)) := by
  obtain ⟨ht₀, ht₁⟩ := mem_box_bandGrid_iff.1 hx (planarFst j r)
  obtain ⟨hs₀, hs₁⟩ := mem_box_bandGrid_iff.1 hx (planarSnd j r)
  have hw := P.width_pos x.2
  have hscale : ∀ d : ℝ, d ≤ -P.width x.2 → d * (P.width x.2)⁻¹ + 1 / 2 ≤ 0 := fun d hd ↦ by
    have := mul_le_mul_of_nonneg_right hd (inv_pos.2 hw).le
    rw [neg_mul, mul_inv_cancel₀ hw.ne'] at this
    linarith
  have hlast : Fin.last (k (planarFst j r)) ≠ 0 := fun e ↦ hk (by simpa [Fin.ext_iff] using e)
  rcases ht with ht | ht
  · rw [bandClamp_of_le_quarter ht]
    refine time_of_across_nonpos (hscale _ ?_)
    have hI : ∀ t ∈ Icc (0 : ℝ) (1 / 4), t ∈ Icc ((bandIntervals (k (planarFst j r)) l).lo 0 x.2)
        ((bandIntervals (k (planarFst j r)) l).hi 0 x.2) := fun t h ↦ by
      simpa [bandIntervals, hk] using h
    have h₀ := hP.start x.2
    rcases P.side x.2 0 with h | h
    all_goals
      have a₀ := h 0 (hI 0 (by norm_num))
      have a₁ := h _ (hI _ ⟨ht₀.le, ht⟩)
      simp only [bandIntervals_lo_zero, bandIntervals_hi_last] at a₀ a₁
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp only [planarPair] <;> linarith
  · rw [bandClamp_of_le ht]
    refine time_of_one_le_across ?_
    have hI : ∀ t ∈ Icc (3 / 4 : ℝ) 1,
        t ∈ Icc ((bandIntervals (k (planarFst j r)) l).lo (Fin.last _) x.2)
          ((bandIntervals (k (planarFst j r)) l).hi (Fin.last _) x.2) := fun t h ↦ by
      simpa [bandIntervals, hlast] using h
    have h₁ := hP.finish x.2
    suffices -(ε * (x.1 (planarSnd j r) - P.fn (x.1 (planarFst j r), x.2))) ≤ -P.width x.2 by
      have := hscale _ this
      simp only [across, planarPair]
      linarith
    rcases P.side x.2 (Fin.last _) with h | h
    all_goals
      have a₀ := h 1 (hI 1 (by norm_num))
      have a₁ := h _ (hI _ ⟨ht, ht₁.le⟩)
      simp only [bandIntervals_lo_zero, bandIntervals_hi_last] at a₀ a₁
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> linarith

/-- Every stage of the deformation is a turn over the grid of bands. -/
theorem isTurnOn_blend (hε : ε * ε = 1) (hP : P.IsCrossing ε)
    (u : C(TopologicalSimplex l, unitInterval))
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → k i ≠ 0) :
    (P.blend ε u j r).IsTurnOn (bandGrid k l) := by
  have hband : ∀ x ∈ (bandGrid k l).box,
      (x.1 (planarFst j r) ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 (planarFst j r)) →
      (P.blend ε u j r).time (planarPair x) = bandClamp (x.1 (planarFst j r)) := fun x hx ht ↦ by
    show P.blendTime ε u (planarPair x) = _
    rw [blendTime, P.time_eq_bandClamp hε hP (hk _ le_rfl) hx ht]
    simp only [planarPair]
    ring
  have hmid : ∀ x ∈ (bandGrid k l).box,
      (P.blend ε u j r).time (planarPair x) ∈ Ioo (5 / 16 : ℝ) (11 / 16) →
      x.1 (planarFst j r) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun x hx h ↦ by
    by_contra hc
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hc
    rw [hband x hx hc] at h
    rcases hc with hc | hc
    · rw [bandClamp_of_le_quarter hc] at h
      norm_num at h
    · rw [bandClamp_of_le hc] at h
      norm_num at h
  have hslope : ∀ x ∈ (bandGrid k l).box,
      (P.blend ε u j r).time (planarPair x) ∈ Ioo (5 / 16 : ℝ) (11 / 16) →
      ∃ K, 0 ≤ K ∧ fibreDeriv (P.time ε) (planarPair x) (0, 1) = ε * K ∧
        0 ≤ fibreDeriv (P.time ε) (planarPair x) (1, 0) ∧
        0 < deriv bandClamp (x.1 (planarFst j r)) ∧ ((u x.2 : ℝ) = 0 → 0 < K) := fun x hx h ↦ by
    have hS := smoothTransition.monotone.deriv_nonneg (x := P.across ε (planarPair x))
    have hσ := inv_pos.2 (P.width_pos x.2)
    refine ⟨3 / 4 * deriv smoothTransition (P.across ε (planarPair x)) * (P.width x.2)⁻¹,
      by positivity, ?_, ?_, deriv_bandClamp_pos (hmid x hx h).1 (hmid x hx h).2, fun hu ↦ ?_⟩
    · rw [fibreDeriv_time_apply]
      simp only [planarPair]
      ring
    · rw [fibreDeriv_time_apply]
      have hd := hP.mul_deriv_nonpos x.2 (x.1 (planarFst j r))
        ⟨(hmid x hx h).1.le.trans' (by norm_num), (hmid x hx h).2.le.trans (by norm_num)⟩
      simp only [planarPair] at hd hS ⊢
      have := mul_nonneg (mul_nonneg hS hσ.le) (neg_nonneg.2 hd)
      nlinarith
    · have e : (P.blend ε u j r).time (planarPair x) = P.time ε (planarPair x) := by
        show P.blendTime ε u (planarPair x) = _
        simp [blendTime, planarPair, hu]
      rw [e] at h
      obtain ⟨h₀, h₁⟩ := across_mem_Ioo (P := P) (y := planarPair x)
        ⟨lt_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩
      have := deriv_smoothTransition_pos h₀ h₁
      positivity
  refine
    { lower := fun x _ i hi p hp ↦ ⟨i, le_rfl, ?_⟩
      fst := fun x hx p hp hM ↦ ?_
      snd := fun x hx p _ hM ↦ ?_
      weight_eq_one := fun x _ hM ↦ ?_
      det_pos := fun x hx ↦ ?_ }
  · exact (band_mem_Icc (hk i hi.le) p hp).imp (fun h ↦ h.trans (by norm_num))
      fun h ↦ le_trans (by norm_num) h
  · have h := hmid x hx ⟨lt_trans (by norm_num) hM.2.1, lt_trans hM.2.2 (by norm_num)⟩
    rcases band_mem_Icc (hk _ le_rfl) p hp with h' | h' <;> linarith [h.1, h.2]
  · obtain ⟨K, -, hsnd, hfst, hc, hK⟩ :=
      hslope x hx ⟨lt_trans (by norm_num) hM.2.1, lt_trans hM.2.2 (by norm_num)⟩
    rw [(P.slopes_blend ε u x).1]
    rcases (u x.2).2.1.eq_or_lt with hu | hu
    · rw [← hu]
      have hreg := P.regular x.2 (x.1 (planarFst j r)) ⟨(hx _).1.le, (hx _).2.le⟩ p
        (x.1 (planarSnd j r)) ‹_› (abs_sub_lt_width hε (y := planarPair x) ?_)
      · have hK := hK hu.symm
        rw [fibreDeriv_time_apply] at hsnd
        simp only [planarPair] at hsnd
        rw [fibreDeriv_time_apply]
        simp only [planarPair, sub_zero, one_mul, zero_mul, add_zero, mul_one, zero_sub, mul_neg,
          neg_ne_zero]
        refine mul_ne_zero ?_ hreg
        intro e
        rw [mul_zero, sub_zero, mul_one, e] at hsnd
        rcases mul_eq_zero.1 hsnd.symm with h | h
        · simp [h] at hε
        · exact hK.ne' h
      · have e : (P.blend ε u j r).time (planarPair x) = P.time ε (planarPair x) := by
          show P.blendTime ε u (planarPair x) = _
          simp [blendTime, planarPair, ← hu]
        obtain ⟨-, h₀, h₁⟩ := hM
        exact ⟨lt_trans (by norm_num) (e ▸ h₀), lt_trans (e ▸ h₁) (by norm_num)⟩
    · have : 0 < (u x.2 : ℝ) * deriv bandClamp (x.1 (planarFst j r)) := mul_pos hu hc
      have := mul_nonneg (sub_nonneg.2 (u x.2).2.2) hfst
      exact ne_of_gt (by linarith)
  · obtain ⟨hl, h₀, h₁⟩ := hM
    show middleWeight _ * max 0 (2 * lowerWeight x - 1) = 1
    rw [lowerWeight_eq_one hl,
      show middleWeight (P.blendTime ε u (planarPair x)) = 1 from middleWeight_eq_one h₀.le h₁.le]
    norm_num
  · rw [PlanarTurn.det_eq]
    set w := (P.blend ε u j r).weight x with hw
    have hw₀ : 0 ≤ w := mul_nonneg (middleWeight_mem_Icc _).1 (le_max_left _ _)
    have hw₁ : w ≤ 1 := mul_le_one₀ (middleWeight_mem_Icc _).2 (le_max_left _ _)
      (max_le zero_le_one (by linarith [lowerWeight_le_one x]))
    rcases hw₀.eq_or_lt with hz | hpos
    · rw [← hz]
      norm_num
    have hne : middleWeight (P.blendTime ε u (planarPair x)) ≠ 0 := fun e ↦
      hpos.ne' (by simp [hw, blend, e])
    have hτ : 0 < 2 * lowerWeight x - 1 := by
      by_contra hc
      exact hpos.ne' (by simp [hw, blend, max_eq_left (not_lt.1 hc)])
    obtain ⟨K, hK₀, hsnd, hfst, hc, hK⟩ := hslope x hx (mem_Ioo_of_middleWeight_ne_zero hne)
    rw [(P.slopes_blend ε u x).1, (P.slopes_blend ε u x).2, hsnd]
    obtain ⟨hu₀, hu₁⟩ := (u x.2).2
    set c := cos ((1 - (u x.2 : ℝ)) * (π / 2)) with hcdef
    set d := sin ((1 - (u x.2 : ℝ)) * (π / 2)) with hddef
    have hd₀ : 0 ≤ d := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (by linarith) (by positivity)) (by nlinarith [pi_pos])
    have hang : (P.blend ε u j r).angle x = ε * ((1 - (u x.2 : ℝ)) * (π / 2)) := by
      simp only [blend, min_eq_left (show (1 : ℝ) ≤ 2 * lowerWeight x by linarith)]
      ring
    have hcs : cos (ε * ((1 - (u x.2 : ℝ)) * (π / 2))) = c ∧
        sin (ε * ((1 - (u x.2 : ℝ)) * (π / 2))) = ε * d := by
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp [hcdef, hddef]
    rw [hang, hcs.1, hcs.2]
    suffices 0 < c * ((1 - (u x.2 : ℝ)) * fibreDeriv (P.time ε) (planarPair x) (1, 0) +
        u x.2 * deriv bandClamp (x.1 (planarFst j r))) + ε * d * ((1 - u x.2) * (ε * K)) by
      nlinarith [mul_pos hpos this]
    rw [show ε * d * ((1 - (u x.2 : ℝ)) * (ε * K)) = ε * ε * (d * ((1 - u x.2) * K)) by ring, hε,
      one_mul]
    have hrest : 0 ≤ d * ((1 - (u x.2 : ℝ)) * K) :=
      mul_nonneg hd₀ (mul_nonneg (by linarith) hK₀)
    rcases hu₀.eq_or_lt with hu | hu
    · have hK := hK hu.symm
      simp [hcdef, hddef, ← hu]
      exact hK
    · have hcpos : 0 < c := cos_pos_of_mem_Ioo
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
      have : 0 < c * ((1 - (u x.2 : ℝ)) * fibreDeriv (P.time ε) (planarPair x) (1, 0) +
          u x.2 * deriv bandClamp (x.1 (planarFst j r))) :=
        mul_pos hcpos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hfst) (mul_pos hu hc))
      linarith

end PlanarProfile

end Canon.Bordism
