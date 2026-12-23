import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlShadows
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Windings

/-!
# The turn back of the curl is a graph

The smoothing that runs through the curl backwards goes left to behind the moving side, back up
and to the right over it, down, and on as the base. A small shift to the right on the way back
makes its shadow strict, and then a linear change of the height moves it to a graph that passes the
moving side on the other side.

## Main results

* `Canon.PretzelTwoThree.levelMoves_backKnot_graphLoop`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n a : ℤ} {z : ℝ}

/-- The shadow of the turn back by the times of the knot that crosses itself. -/
private def backShadow (n a : ℤ) (z : ℝ) : ℝ × ℝ :=
  planeShadow (isSelfCrossing_curlCrossing n a).backKnot (z - 166 / 1000)

private lemma backShadow_add_int (z : ℝ) (m : ℤ) :
    backShadow n a (z + m) = backShadow n a z + ((m : ℝ) * n, (m : ℝ)) := by
  have h := planeShadow_unitRepeat_add_int n 1 (fun t => turnBack (curlCrossing n a)
    (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100) (325 / 1000)
    (17 / 100 - 4 / 1000 + 1 * t)) (z - 166 / 1000) m
  rw [Int.cast_one, mul_one] at h
  simpa [backShadow, IsSelfCrossing.backKnot, show z + (m : ℝ) - 166 / 1000 = z - 166 / 1000 + m by
    ring] using h

private lemma backShadow_of_mem (hz : z ∈ Ico (166 / 1000 : ℝ) (1166 / 1000)) {p v : ℝ × ℝ}
    (hp : planeShadow (turnBack (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100)
      (2 / 1000) (17 / 100) (325 / 1000)) z = p)
    (hv : HasDerivAt (planeShadow (turnBack (curlCrossing n a)
      (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100) (325 / 1000))) v z) :
    backShadow n a z = p ∧ HasDerivAt (backShadow n a) v z := by
  have hI : z - 166 / 1000 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have e : 17 / 100 - 4 / 1000 + 1 * Int.fract (z - 166 / 1000) = z := by
    rw [Int.fract_eq_self.2 hI]; ring
  rw [← e] at hp hv
  obtain ⟨h1, h2⟩ :=
    hasDerivAt_planeShadow_unitRepeat (isSelfCrossing_curlCrossing n a).turnBack_fit hp hv
  rw [Int.floor_eq_zero_iff.2 hI] at h1
  simp only [Int.cast_zero, zero_mul, Prod.mk_zero_zero, add_zero] at h1
  rw [one_smul] at h2
  exact ⟨h1, h2.comp_sub_const z (166 / 1000)⟩

/-- Before the way back the turn back rises, and is low unless it is behind the moving side. -/
private lemma backShadow_early (hz : z ∈ Icc (166 / 1000 : ℝ) (20 / 100)) :
    let p := backShadow n a z
    (∃ v : ℝ × ℝ, HasDerivAt (backShadow n a) v z ∧ 0 ≤ v.2) ∧
      p.1 ∈ Icc (2 / 3 + (a : ℝ)) (5 / 6 + a) ∧ p.2 ∈ Icc (166 / 1000 : ℝ) (35 / 100) ∧
      (z < 195 / 1000 → p.2 < 1 / 4) ∧ (195 / 1000 ≤ z → p.1 = 2 / 3 + a) ∧
      (17 / 100 < p.2 → ∃ τ ∈ Icc (295 / 1000 : ℝ) (310 / 1000),
        p = (5 / 6 + a + curlAside τ, curlRise τ)) := by
  intro p
  have h := isSelfCrossing_curlCrossing n a
  have hI : z ∈ Ico (166 / 1000 : ℝ) (1166 / 1000) := ⟨hz.1, by linarith [hz.2]⟩
  rcases lt_or_ge z (169 / 1000) with c | c
  · obtain ⟨hp, hv⟩ := hasDerivAt_planeShadow_shift (n := n) (a := a) (z := z) (c := 0)
      (f := turnBack (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100)
        (325 / 1000))
      (by simpa using h.turnBack_eventuallyEq_before (by linarith))
      ⟨by linarith [hz.1], by linarith⟩
    obtain ⟨e, d⟩ := backShadow_of_mem hI hp hv
    rw [add_zero] at e d
    rw [curlAside_of_off (.inl (by linarith)), curlRise_of_le (by linarith), add_zero] at e
    refine ⟨⟨_, d, (deriv_curlRise_pos (.inl (by linarith))).le⟩, ?_⟩
    simp only [p, e]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨hz.1, by linarith⟩, fun _ => by linarith, fun g => by linarith,
      fun g => by linarith⟩
  rcases le_or_gt z (171 / 1000) with d | d
  · obtain ⟨u, w, u', w', hu, hw, su, sw, -, hw', -, hp, hv⟩ :=
      hasDerivAt_planeShadow_corner (z := z) neg_one_mul_self (one_mul 1) (one_mul 1)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
        (turnBack_eventuallyEq_corner (M := curlCrossing n a)
          (x := (5 / 6 + (a : ℝ), 17 / 100, 20 / 100)) (t₁ := 325 / 1000)
          (show z ∈ Ioo (17 / 100 - 2 / 1000) (17 / 100 + 2 / 1000) from
            ⟨by linarith, by linarith⟩))
    obtain ⟨e, d'⟩ := backShadow_of_mem hI hp hv
    obtain ⟨u1, u2⟩ := abs_lt.1 hu
    obtain ⟨w1, w2⟩ := abs_lt.1 hw
    refine ⟨⟨_, d', by simpa using hw'⟩, ?_⟩
    simp only [p, e]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun _ => by linarith,
      fun g => by linarith, fun g => by linarith⟩
  · have hf := h.turnBack_eventuallyEq_middle (z := z) ⟨by linarith, by linarith [hz.2]⟩
    set τ := 17 / 100 + 325 / 1000 - z with hτ
    have h1 : 295 / 1000 ≤ τ := by linarith [hz.2]
    have h2 : τ < 324 / 1000 := by linarith
    obtain ⟨hp, hv⟩ :=
      hasDerivAt_planeShadow_curlCrossing (n := n) (a := a) (τ := τ) ⟨by linarith, by linarith⟩
    have hf' := planeShadow_eventuallyEq hf
    obtain ⟨e, d'⟩ := backShadow_of_mem hI (hf'.eq_of_nhds.trans hp)
      ((hv.comp_const_sub (17 / 100 + 325 / 1000) z).congr_of_eventuallyEq hf')
    refine ⟨⟨_, d', ?_⟩, ?_⟩
    · simp only [Prod.snd_neg]
      rw [deriv_curlRise_fall ⟨by linarith, by linarith⟩, neg_neg]
      exact mul_nonneg (by norm_num)
        (deriv_step_nonneg (p := 290 / 1000) (q := 310 / 1000) (by norm_num) τ)
    · obtain ⟨r1, r2⟩ := curlRise_fall_mem (t := τ) ⟨by linarith, by linarith⟩
      obtain ⟨a1, a2⟩ := curlAside_mem τ
      have a3 : curlAside τ ≤ 0 := by
        rcases le_or_gt τ (310 / 1000) with g | g
        · linarith [curlAside_lt_neg_twelfth (t := τ) ⟨by linarith, g⟩]
        rcases le_or_gt τ (321 / 1000) with g' | g'
        · linarith [(curlAside_mid_mem (t := τ) ⟨h1, g'⟩).2]
        · rw [curlAside_of_late ⟨g'.le, by linarith⟩, step_of_le (by norm_num) (by linarith)]
          linarith
      simp only [p, e]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun g => ?_, fun g => ?_,
        fun g => ⟨τ, ⟨h1, ?_⟩, rfl⟩⟩
      · exact curlRise_lt_quarter ⟨by linarith, by linarith⟩
      · rw [curlAside_of_early (by linarith), step_of_ge (by norm_num) h1]
        ring
      · by_contra hh
        push Not at hh
        rw [curlRise_of_climb hh.le, step_of_le (by norm_num) (by linarith)] at g
        linarith

/-- On the way back the turn back goes to the right. -/
private lemma backShadow_middle (hz : z ∈ Icc (20 / 100 : ℝ) (35 / 100)) :
    let p := backShadow n a z
    (∃ v : ℝ × ℝ, HasDerivAt (backShadow n a) v z ∧ 0 ≤ v.1) ∧
      p.1 ∈ Icc (2 / 3 + (a : ℝ)) (11 / 12 + a) ∧ p.2 ∈ Icc (17 / 100 : ℝ) (35 / 100) ∧
      (20 / 100 < z → z ≤ 22 / 100 → 1 / 4 < p.2) ∧ (22 / 100 < z → 3 / 4 + (a : ℝ) < p.1) ∧
      (p.1 < 3 / 4 + a → ∃ τ ∈ Icc (274 / 1000 : ℝ) (295 / 1000), p.2 = curlRise τ) := by
  intro p
  have h := isSelfCrossing_curlCrossing n a
  have hI : z ∈ Ico (166 / 1000 : ℝ) (1166 / 1000) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_ge z (324 / 1000) with c | c
  · have hf := h.turnBack_eventuallyEq_middle (z := z) ⟨by linarith [hz.1], by linarith⟩
    set τ := 17 / 100 + 325 / 1000 - z with hτ
    have h1 : 171 / 1000 < τ := by linarith
    have h2 : τ ≤ 295 / 1000 := by linarith [hz.1]
    obtain ⟨hp, hv⟩ :=
      hasDerivAt_planeShadow_curlCrossing (n := n) (a := a) (τ := τ) ⟨by linarith, by linarith⟩
    have hf' := planeShadow_eventuallyEq hf
    obtain ⟨e, d'⟩ := backShadow_of_mem hI (hf'.eq_of_nhds.trans hp)
      ((hv.comp_const_sub (17 / 100 + 325 / 1000) z).congr_of_eventuallyEq hf')
    refine ⟨⟨_, d', ?_⟩, ?_⟩
    · simp only [Prod.fst_neg]
      rw [deriv_curlAside_early (by linarith), neg_neg]
      exact mul_nonneg (by norm_num)
        (deriv_step_nonneg (p := 255 / 1000) (q := 295 / 1000) (by norm_num) τ)
    · obtain ⟨a1, a2⟩ := curlAside_mem τ
      have hW : curlRise τ ∈ Icc (17 / 100 : ℝ) (35 / 100) := by
        rcases le_or_gt τ (262 / 1000) with g | g
        · rw [curlRise_of_le g]; exact ⟨by linarith, by linarith⟩
        rcases le_or_gt τ (290 / 1000) with g' | g'
        · obtain ⟨r1, r2⟩ := curlRise_turn_mem ⟨g.le, g'⟩
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨r1, r2⟩ := curlRise_fall_mem (t := τ) ⟨g'.le, by linarith⟩
          exact ⟨r1, by linarith⟩
      simp only [p, e]
      refine ⟨⟨by linarith, by linarith⟩, hW, fun g g' => ?_, fun g => ?_,
        fun g => ⟨τ, ⟨?_, h2⟩, rfl⟩⟩
      · exact quarter_lt_curlRise ⟨by linarith, by linarith⟩
      · linarith [neg_twelfth_lt_curlAside (t := τ) (by linarith)]
      · by_contra hh
        push Not at hh
        linarith [neg_twelfth_lt_curlAside (t := τ) (by linarith)]
  rcases le_or_gt z (326 / 1000) with d | d
  · obtain ⟨u, w, u', w', hu, hw, -, sw, hu', -, -, hp, hv⟩ :=
      hasDerivAt_planeShadow_corner (z := z) (one_mul 1) neg_one_mul_self (one_mul 1)
        (abs_lt.2 ⟨by linarith, by linarith⟩)
        (h.turnBack_eventuallyEq_corner' ⟨by linarith, by linarith⟩)
    obtain ⟨e, d'⟩ := backShadow_of_mem hI hp hv
    obtain ⟨u1, u2⟩ := abs_lt.1 hu
    obtain ⟨w1, w2⟩ := abs_lt.1 hw
    refine ⟨⟨_, d', by simpa using hu'⟩, ?_⟩
    simp only [p, e]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun _ g => by linarith,
      fun g => by linarith, fun g => by linarith⟩
  · obtain ⟨hp, hv⟩ := hasDerivAt_planeShadow_shift (n := n) (a := a) (z := z) (c := 0)
      (f := turnBack (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100)
        (325 / 1000))
      (by simpa using h.turnBack_eventuallyEq_after (by linarith))
      ⟨by linarith, by linarith [hz.2]⟩
    obtain ⟨e, d'⟩ := backShadow_of_mem hI hp hv
    rw [add_zero] at e d'
    have hA : 0 ≤ curlAside z ∧ curlAside z ≤ 1 / 12 := by
      obtain ⟨a1, a2⟩ := curlAside_late_mem (t := z) ⟨by linarith, by linarith [hz.2]⟩
      exact ⟨by linarith, a2⟩
    have hW : curlRise z ∈ Icc (17 / 100 : ℝ) (35 / 100) := by
      obtain ⟨r1, r2⟩ := curlRise_climb_mem (t := z) (by linarith)
      exact ⟨r1, by linarith [hz.2]⟩
    refine ⟨⟨_, d', ?_⟩, ?_⟩
    · show 0 ≤ deriv curlAside z
      rcases lt_or_ge z (345 / 1000) with g | g
      · exact (deriv_curlAside_pos ⟨by linarith, g⟩).le
      · rw [(hasDerivAt_curlAside z).deriv,
          deriv_step_of_off (p := 255 / 1000) (by norm_num) (.inr (by linarith)),
          deriv_step_of_off (p := 305 / 1000) (by norm_num) (.inr (by linarith)),
          deriv_step_of_off (p := 329 / 1000) (by norm_num) (.inr g),
          deriv_step_of_off (p := 350 / 1000) (by norm_num) (.inl (by linarith [hz.2])),
          step_of_ge (a := 305 / 1000) (by norm_num) (by linarith : _ ≤ z),
          step_of_ge (a := 329 / 1000) (by norm_num) g]
        norm_num
    · simp only [p, e]
      exact ⟨⟨by linarith, by linarith⟩, hW, fun _ g => by linarith,
        fun _ => by linarith, fun g => by linarith⟩

/-- After the way back the turn back is at the height of the time. -/
private lemma backShadow_late (hz : z ∈ Ico (35 / 100 : ℝ) (1166 / 1000)) :
    (∃ v : ℝ × ℝ, HasDerivAt (backShadow n a) v z ∧ v.2 = 1 ∨
        z = 35 / 100) ∧ (backShadow n a z).2 = z ∧
      (z ∈ Icc (65 / 100 : ℝ) (85 / 100) → (backShadow n a z).1 = 5 / 6 + a + 1) := by
  have h := isSelfCrossing_curlCrossing n a
  have hI : z ∈ Ico (166 / 1000 : ℝ) (1166 / 1000) := ⟨by linarith [hz.1], hz.2⟩
  set T := turnBack (curlCrossing n a) (5 / 6 + (a : ℝ), 17 / 100, 20 / 100) (2 / 1000) (17 / 100)
    (325 / 1000)
  have hf : planeShadow T =ᶠ[𝓝 z] planeShadow (curlCrossing n a) :=
    planeShadow_eventuallyEq (h.turnBack_eventuallyEq_after (by linarith [hz.1]))
  have hd : DifferentiableAt ℝ (planeShadow (curlCrossing n a)) z :=
    (h.knot.smooth.fst.prodMk h.knot.smooth.snd.fst).differentiable (by simp) _
  have key : ∀ u ∈ Icc (35 / 100 : ℝ) (1255 / 1000), (planeShadow (curlCrossing n a) u).2 = u :=
    fun u hu => by
    rcases lt_or_ge u (365 / 1000) with c | c
    · obtain ⟨e, -⟩ := hasDerivAt_planeShadow_curlCrossing (n := n) (a := a) (τ := u)
        ⟨by linarith [hu.1], by linarith⟩
      rw [e, curlRise_of_ge (by linarith [hu.1])]
    · simp [planeShadow, curlCrossing_of_late ⟨c, hu.2⟩]
  obtain ⟨e, d⟩ := backShadow_of_mem hI rfl (hd.hasDerivAt.congr_of_eventuallyEq hf)
  rw [hf.eq_of_nhds] at e
  refine ⟨⟨_, (hz.1.eq_or_lt).symm.imp (fun c => ⟨d, ?_⟩) Eq.symm⟩,
    (congrArg Prod.snd e).trans (key z ⟨hz.1, by linarith [hz.2]⟩), fun g => ?_⟩
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).unique
      ((hasDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds c (show z < 1255 / 1000 by linarith [hz.2])] with u hu
    exact key u ⟨hu.1.le, hu.2.le⟩
  · rw [e]
    simp [planeShadow, curlCrossing_of_late ⟨(by linarith [g.1] : _ ≤ z), by linarith [g.2]⟩,
      curlGraph_of_upper g]

/-- The push to the right on the way back. -/
private def backPush (z : ℝ) : ℝ := stair (20 / 100) (35 / 100) z - stair (40 / 100) (50 / 100) z

private lemma contDiff_backPush : ContDiff ℝ ∞ backPush :=
  (contDiff_stair (by norm_num) (by norm_num) (by norm_num)).sub
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num))

private lemma backPush_eq (hz : z ∈ Icc (-1 / 2 : ℝ) (12 / 10)) :
    backPush z = step (20 / 100) (35 / 100) z - step (40 / 100) (50 / 100) z := by
  rw [backPush, stair_of_mem (by norm_num) (by norm_num) (by norm_num)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    stair_of_mem (by norm_num) (by norm_num) (by norm_num)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩]

/-- The turn back moves to every graph that passes the moving side on the left of the base. -/
theorem levelMoves_backKnot_graphLoop {g : ℝ → ℝ} (hg : IsGraph n (a - 1) (a + 1) g) :
    LevelMoves ∅ (planeShadow (isSelfCrossing_curlCrossing n a).backKnot) (graphLoop g) := by
  have h := isSelfCrossing_curlCrossing n a
  set B := backShadow n a
  have hk := h.isStraightKnot_backKnot
  have hsm : ContDiff ℝ ∞ B :=
    (hk.1.smooth.fst.prodMk hk.1.smooth.snd.fst).comp (contDiff_id.sub contDiff_const)
  set F : ℝ → ℝ → ℝ × ℝ := fun r z =>
    ((B z).1 + r * (1 / 100 * backPush z), (1 - r) * (B z).2 + r * (z + 5 / 100))
  set g₁ : ℝ → ℝ := fun w => (F 1 (w - 5 / 100)).1
  have hFint : ∀ r z, ∀ m : ℤ, F r (z + m) = F r z + ((m : ℝ) * n, (m : ℝ)) := fun r z m => by
    simp only [F, B, backShadow_add_int, backPush, stair_add_int, add_sub_add_right_eq_sub]
    ext <;> simp <;> ring
  have hg₁ : IsGraph n (a - 1) (a + 1) g₁ :=
    { smooth := (hsm.fst.add (contDiff_const.mul (contDiff_const.mul contDiff_backPush))).comp
        (contDiff_id.sub contDiff_const)
      add_one := fun w => by
        have e := congrArg Prod.fst (hFint 1 (w - 5 / 100) 1)
        simp only [g₁]
        rw [show w + 1 - 5 / 100 = w - 5 / 100 + ((1 : ℤ) : ℝ) by push_cast; ring, e]
        simp
      quarter := by
        have e := (backShadow_early (n := n) (a := a) (z := 20 / 100) (by norm_num)).2.2.2.2.1
          (by norm_num)
        have e' : backPush (20 / 100) = 0 := by
          rw [backPush_eq (by norm_num), step_of_le (by norm_num) le_rfl,
            step_of_le (by norm_num) (by norm_num), sub_zero]
        simp only [g₁, F, show (1 / 4 : ℝ) - 5 / 100 = 20 / 100 by norm_num, B, e, e']
        push_cast
        constructor <;> linarith
      threeQuarters := by
        have e := (backShadow_late (n := n) (a := a) (z := 70 / 100) (by norm_num)).2.2
          (by norm_num)
        have e' : backPush (70 / 100) = 0 := by
          rw [backPush_eq (by norm_num), step_of_ge (by norm_num) (by norm_num),
            step_of_ge (by norm_num) (by norm_num), sub_self]
        simp only [g₁, F, show (3 / 4 : ℝ) - 5 / 100 = 70 / 100 by norm_num, B, e, e']
        push_cast
        constructor <;> linarith }
  have loop : ∀ r ∈ Icc (0 : ℝ) 1, 0 < r → IsLevelLoop fun t => F r (t + 166 / 1000) := by
    intro r hr hr0
    have hFs : ContDiff ℝ ∞ (F r) :=
      (hsm.fst.add (contDiff_const.mul (contDiff_const.mul contDiff_backPush))).prodMk
        ((contDiff_const.mul hsm.snd).add (contDiff_const.mul (contDiff_id.add contDiff_const)))
    have norm1 : ∀ z, ∃ m : ℤ, ∃ y ∈ Ico (166 / 1000 : ℝ) (1166 / 1000), z = y + m := fun z =>
      ⟨⌊z - 166 / 1000⌋, z - ⌊z - 166 / 1000⌋, ⟨by linarith [Int.floor_le (z - 166 / 1000)],
        by linarith [Int.lt_floor_add_one (z - 166 / 1000)]⟩, by ring⟩
    have hlow : ∀ y ∈ Ico (166 / 1000 : ℝ) (35 / 100),
        (B y).1 ∈ Icc (2 / 3 + (a : ℝ)) (11 / 12 + a) ∧ (B y).2 ∈ Icc (166 / 1000 : ℝ) (35 / 100) :=
      fun y hy => by
      rcases le_or_gt y (20 / 100) with c | c
      · obtain ⟨-, ⟨x1, x2⟩, hw, -⟩ := backShadow_early (n := n) (a := a) ⟨hy.1, c⟩
        exact ⟨⟨x1, by linarith⟩, hw⟩
      · obtain ⟨-, hx, ⟨w1, w2⟩, -⟩ := backShadow_middle (n := n) (a := a) ⟨c.le, hy.2.le⟩
        exact ⟨hx, by linarith, w2⟩
    have hW : ∀ y ∈ Ico (166 / 1000 : ℝ) (1166 / 1000), 166 / 1000 ≤ (B y).2 ∧
        (B y).2 < 1166 / 1000 ∧ ((B y).2 ≤ 35 / 100 ∨ (B y).2 = y) := fun y hy => by
      rcases lt_or_ge y (35 / 100) with c | c
      · obtain ⟨-, w1, w2⟩ := hlow y ⟨hy.1, c⟩
        exact ⟨w1, by linarith, .inl w2⟩
      · rw [(backShadow_late (n := n) (a := a) ⟨c, hy.2⟩).2.1]
        exact ⟨hy.1, hy.2, .inr rfl⟩
    have hpush : ∀ y ∈ Icc (166 / 1000 : ℝ) (35 / 100),
        backPush y = step (20 / 100) (35 / 100) y := fun y hy => by
      rw [backPush_eq ⟨by linarith [hy.1], by linarith [hy.2]⟩,
        step_of_le (a := 40 / 100) (by norm_num) (by linarith [hy.2]), sub_zero]
    have hlowmono : StrictMonoOn (fun y => (F r y).2) (Icc (166 / 1000) (20 / 100)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hFs.snd.continuous.continuousOn fun y hy =>
        ?_
      rw [interior_Icc] at hy
      obtain ⟨⟨v, hv, hv2⟩, -⟩ := backShadow_early (n := n) (a := a) (Ioo_subset_Icc_self hy)
      have hd : HasDerivAt (fun y => (F r y).2) ((1 - r) * v.2 + r * 1) y :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hv).const_mul (1 - r)).add
          (((hasDerivAt_id y).add_const _).const_mul r)
      rw [hd.deriv]
      linarith [mul_nonneg (sub_nonneg.2 hr.2) hv2]
    have hmidmono : StrictMonoOn (fun y => (F r y).1) (Icc (20 / 100) (35 / 100)) := by
      intro y hy y' hy' hlt
      have m1 : MonotoneOn (fun y => (B y).1) (Icc (20 / 100) (35 / 100)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hsm.fst.continuous.continuousOn
          (hsm.fst.differentiable (by simp)).differentiableOn fun x hx => ?_
        rw [interior_Icc] at hx
        obtain ⟨⟨v, hv, hv1⟩, -⟩ := backShadow_middle (n := n) (a := a) (Ioo_subset_Icc_self hx)
        rwa [(show HasDerivAt (fun y => (B y).1) v.1 x from
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hv).deriv]
      have m2 := step_strictMonoOn (a := 20 / 100) (b := 35 / 100) (by norm_num) hy hy' hlt
      simp only [F]
      rw [hpush y ⟨by linarith [hy.1], hy.2⟩, hpush y' ⟨by linarith [hy'.1], hy'.2⟩]
      linarith [m1 hy hy' hlt.le, mul_lt_mul_of_pos_left m2 hr0]
    have inj : ∀ y ∈ Ico (166 / 1000 : ℝ) (1166 / 1000), ∀ y' ∈ Ico (166 / 1000 : ℝ) (1166 / 1000),
        y < y' → ∀ k l : ℤ, F r y ≠ F r y' + ((k : ℝ), (l : ℝ)) := by
      intro y hy y' hy' hlt k l e
      have e1 : (B y).1 + r * (1 / 100 * backPush y) =
          (B y').1 + r * (1 / 100 * backPush y') + k := congrArg Prod.fst e
      have e2 : (1 - r) * (B y).2 + r * (y + 5 / 100) =
          (1 - r) * (B y').2 + r * (y' + 5 / 100) + l := congrArg Prod.snd e
      obtain ⟨w1, w2, w3⟩ := hW y hy
      obtain ⟨w1', w2', -⟩ := hW y' hy'
      have hl : l = 0 := by
        have p1 := mul_le_mul_of_nonneg_left
          (show (B y).2 - (B y').2 ≤ 1 by linarith) (sub_nonneg.2 hr.2)
        have p2 := mul_lt_mul_of_pos_left (show y - y' < 1 by linarith [hy.2, hy'.1]) hr0
        have p3 := mul_le_mul_of_nonneg_left
          (show -1 ≤ (B y).2 - (B y').2 by linarith) (sub_nonneg.2 hr.2)
        have p4 := mul_lt_mul_of_pos_left (show -1 < y - y' by linarith [hy'.2, hy.1]) hr0
        have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
        have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
        omega
      subst hl
      rw [Int.cast_zero, add_zero] at e2
      have lt2 : (B y).2 ≤ (B y').2 → False := fun le =>
        absurd e2 (ne_of_lt (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left le (sub_nonneg.2 hr.2))
          (mul_lt_mul_of_pos_left (by linarith) hr0)))
      rcases le_or_gt (35 / 100) y' with c | c
      · rw [(backShadow_late (n := n) (a := a) ⟨c, hy'.2⟩).2.1] at lt2
        rcases w3 with g | g <;> exact lt2 (by linarith)
      have hk : k = 0 := by
        obtain ⟨⟨x1, x2⟩, -⟩ := hlow y ⟨hy.1, by linarith⟩
        obtain ⟨⟨x1', x2'⟩, -⟩ := hlow y' ⟨hy'.1, c⟩
        rw [hpush y ⟨hy.1, by linarith⟩, hpush y' ⟨hy'.1, c.le⟩] at e1
        have p : ∀ x, 0 ≤ r * (1 / 100 * step (20 / 100) (35 / 100) x) ∧
            r * (1 / 100 * step (20 / 100) (35 / 100) x) ≤ 1 / 100 := fun x =>
          ⟨mul_nonneg hr.1 (mul_nonneg (by norm_num) (step_nonneg _ _ _)),
            (mul_le_of_le_one_left (mul_nonneg (by norm_num) (step_nonneg _ _ _)) hr.2).trans
              (mul_le_of_le_one_right (by norm_num) (step_le_one _ _ _))⟩
        have a1 : (-1 : ℤ) < k := by
          exact_mod_cast (show (-1 : ℝ) < k by linarith [(p y).1, (p y').2])
        have a2 : k < 1 := by
          exact_mod_cast (show (k : ℝ) < 1 by linarith [(p y).2, (p y').1])
        omega
      subst hk
      rw [Int.cast_zero, add_zero] at e1
      rcases le_or_gt y' (20 / 100) with c2 | c2
      · exact absurd e2 (hlowmono ⟨hy.1, by linarith⟩ ⟨hy'.1, c2⟩ hlt).ne
      rcases le_or_gt (20 / 100) y with c1 | c1
      · exact absurd e1 (hmidmono ⟨c1, by linarith⟩ ⟨c2.le, c.le⟩ hlt).ne
      obtain ⟨-, ⟨X1, X2⟩, -, -, -, high⟩ := backShadow_early (n := n) (a := a) ⟨hy.1, c1.le⟩
      obtain ⟨-, -, ⟨W1', W2'⟩, -, -, left⟩ :=
        backShadow_middle (n := n) (a := a) ⟨c2.le, c.le⟩
      by_cases hh : (B y).2 ≤ 17 / 100
      · exact lt2 (hh.trans W1')
      obtain ⟨τ, ⟨t1, t2⟩, eτ⟩ := high (lt_of_not_ge hh)
      rw [hpush y ⟨hy.1, by linarith⟩, step_of_le (by norm_num) c1.le,
        hpush y' ⟨hy'.1, c.le⟩] at e1
      simp only [B] at e1 lt2
      rw [eτ] at e1 lt2
      have a3 := curlAside_lt_neg_twelfth (t := τ) ⟨by linarith, t2⟩
      obtain ⟨τ', ⟨s1, s2⟩, eτ'⟩ := left (by
        linarith [mul_nonneg hr.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)
          (step_nonneg (20 / 100) (35 / 100) y'))])
      refine lt2 ?_
      rw [eτ', curlRise_of_fall ⟨s1, by linarith⟩]
      simp only
      rw [curlRise_of_fall ⟨by linarith, by linarith⟩]
      linarith [step_mono (a := 290 / 1000) (b := 310 / 1000) (by norm_num) (s2.trans t1)]
    refine
      { smooth := hFs.comp (contDiff_id.add contDiff_const)
        periodic := ⟨n, 1, fun t => by
          rw [show t + 1 + 166 / 1000 = t + 166 / 1000 + ((1 : ℤ) : ℝ) by push_cast; ring, hFint]
          simp⟩
        injective := fun s t ⟨k, l, e⟩ => ?_
        moving := fun t e => ?_
        free := fun t k l => ?_ }
    · obtain ⟨m, y, hy, es⟩ := norm1 (s + 166 / 1000)
      obtain ⟨m', y', hy', et⟩ := norm1 (t + 166 / 1000)
      simp only [es, et, hFint] at e
      have e' : F r y = F r y' + (((k + (m' - m) * n : ℤ) : ℝ), ((l + (m' - m) : ℤ) : ℝ)) := by
        rw [eq_sub_of_add_eq e]
        ext <;> simp <;> ring
      rcases lt_trichotomy y y' with c | c | c
      · exact absurd e' (inj y hy y' hy' c _ _)
      · exact ⟨m' - m, by push_cast; linarith⟩
      · refine absurd ?_ (inj y' hy' y hy c (-(k + (m' - m) * n)) (-(l + (m' - m))))
        rw [e']
        ext <;> simp <;> ring
    · rw [deriv_comp_add_const] at e
      obtain ⟨m, y, hy, ey⟩ := norm1 (t + 166 / 1000)
      have e' : deriv (F r) y = 0 := by
        rw [ey] at e
        have : (fun x => F r (x + m)) = fun x => F r x + ((m : ℝ) * n, (m : ℝ)) :=
          funext fun x => hFint r x m
        rwa [← deriv_comp_add_const, this, deriv_add_const] at e
      have hp : ∀ {v : ℝ × ℝ}, HasDerivAt B v y →
          v.1 + r * (1 / 100 * deriv backPush y) = 0 ∧ (1 - r) * v.2 + r * 1 = 0 := fun {v} hv => by
        have hd : HasDerivAt (F r)
            (v.1 + r * (1 / 100 * deriv backPush y), (1 - r) * v.2 + r * 1) y :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hv).add
            ((((contDiff_backPush.differentiable (by simp)) y).hasDerivAt.const_mul _).const_mul
              r)).prodMk
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hv).const_mul
            (1 - r)).add
            (((hasDerivAt_id y).add_const _).const_mul r))
        rw [hd.deriv, Prod.mk_eq_zero] at e'
        exact e'
      rcases le_or_gt y (20 / 100) with c | c
      · obtain ⟨⟨v, hv, hv2⟩, -⟩ := backShadow_early (n := n) (a := a) ⟨hy.1, c⟩
        linarith [(hp hv).2, mul_nonneg (sub_nonneg.2 hr.2) hv2]
      rcases lt_or_ge y (35 / 100) with c' | c'
      · obtain ⟨⟨v, hv, hv1⟩, -⟩ := backShadow_middle (n := n) (a := a) ⟨c.le, c'.le⟩
        have hd : deriv backPush y = deriv (step (20 / 100) (35 / 100)) y := by
          refine EventuallyEq.deriv_eq ?_
          filter_upwards [Ioo_mem_nhds c c'] with x hx
          exact hpush x ⟨by linarith [hx.1], hx.2.le⟩
        have := (hp hv).1
        rw [hd] at this
        linarith [mul_pos hr0 (mul_pos (by norm_num : (0 : ℝ) < 1 / 100)
          (deriv_step_pos (p := 20 / 100) (q := 35 / 100) (by norm_num) ⟨c, c'⟩))]
      obtain ⟨⟨v, hv | rfl⟩, -⟩ := backShadow_late (n := n) (a := a) ⟨c', hy.2⟩
      · have := (hp hv.1).2
        rw [hv.2] at this
        linarith
      · obtain ⟨⟨w, hw, hw1⟩, -⟩ :=
          backShadow_middle (n := n) (a := a) (z := 35 / 100) ⟨by norm_num, le_rfl⟩
        have hm : HasDerivAt (fun x => (B x).2) w.2 (35 / 100) :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hw
        have h1 : w.2 = 1 := (uniqueDiffWithinAt_Ici (35 / 100 : ℝ)).eq_deriv _
          hm.hasDerivWithinAt ((hasDerivWithinAt_id _ _).congr_of_eventuallyEq (by
            filter_upwards [Icc_mem_nhdsGE (show (35 / 100 : ℝ) < 1 by norm_num)] with x hx
            exact (backShadow_late (n := n) (a := a) ⟨hx.1, by linarith [hx.2]⟩).2.1)
            (backShadow_late (n := n) (a := a) ⟨le_rfl, by norm_num⟩).2.1)
        have := (hp hw).2
        rw [h1] at this
        linarith
    · obtain ⟨m, y, hy, ey⟩ := norm1 (t + 166 / 1000)
      rw [ey, hFint]
      refine (show IsSideFree (F r y + ((m : ℝ) * n, (m : ℝ))) from ?_) k l
      rw [show ((m : ℝ) * n, (m : ℝ)) = (((m * n : ℤ) : ℝ), ((m : ℤ) : ℝ)) by simp]
      refine (isSideShear_translate (m * n) m).isSideFree fun k l => ?_
      obtain ⟨w1, w2, -⟩ := hW y hy
      constructor <;> intro e
      · have e1 : (B y).1 + r * (1 / 100 * backPush y) = 3 / 4 + k := congrArg Prod.fst e
        have e2 : (1 - r) * (B y).2 + r * (y + 5 / 100) = 1 / 4 + l := congrArg Prod.snd e
        have hl : l = 0 := by
          have p1 := mul_le_mul_of_nonneg_left w2.le (sub_nonneg.2 hr.2)
          have p2 := mul_le_mul_of_nonneg_left w1 (sub_nonneg.2 hr.2)
          have p3 := mul_le_mul_of_nonneg_left hy.2.le hr.1
          have p4 := mul_le_mul_of_nonneg_left hy.1 hr.1
          have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [hr.2])
          have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith [hr.2])
          omega
        subst hl
        rw [Int.cast_zero, add_zero] at e2
        rcases le_or_gt (35 / 100) y with c | c
        · rw [(backShadow_late (n := n) (a := a) ⟨c, hy.2⟩).2.1] at e2
          linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.2 hr.2),
            mul_le_mul_of_nonneg_left c hr.1]
        rw [hpush y ⟨hy.1, c.le⟩] at e1
        rcases le_or_gt y (20 / 100) with c1 | c1
        · obtain ⟨-, -, -, low, side, -⟩ := backShadow_early (n := n) (a := a) ⟨hy.1, c1⟩
          rcases lt_or_ge y (195 / 1000) with c2 | c2
          · linarith [mul_le_mul_of_nonneg_left (low c2).le (sub_nonneg.2 hr.2),
              mul_lt_mul_of_pos_left (show y + 5 / 100 < 1 / 4 by linarith) hr0]
          · simp only [B] at e1
            rw [side c2, step_of_le (by norm_num) c1] at e1
            exact int_add_ne_of_mem (c := (3 / 4 : ℝ)) (m := a - 1) (k := k) (x := 2 / 3 + (a : ℝ))
              ⟨by push_cast; linarith, by push_cast; linarith⟩ (by linarith)
        · obtain ⟨-, ⟨x1, x2⟩, -, high, right, -⟩ :=
            backShadow_middle (n := n) (a := a) ⟨c1.le, c.le⟩
          rcases le_or_gt y (22 / 100) with c2 | c2
          · linarith [mul_le_mul_of_nonneg_left (high c1 c2).le (sub_nonneg.2 hr.2),
              mul_lt_mul_of_pos_left (show 1 / 4 < y + 5 / 100 by linarith) hr0]
          · have p0 : 0 ≤ r * (1 / 100 * step (20 / 100) (35 / 100) y) :=
              mul_nonneg hr.1 (mul_nonneg (by norm_num) (step_nonneg _ _ _))
            have p1 : r * (1 / 100 * step (20 / 100) (35 / 100) y) ≤ 1 / 100 :=
              (mul_le_of_le_one_left (mul_nonneg (by norm_num) (step_nonneg _ _ _)) hr.2).trans
                (mul_le_of_le_one_right (by norm_num) (step_le_one _ _ _))
            exact int_add_ne_of_mem (c := (3 / 4 : ℝ)) (m := a) (k := k)
              ⟨by linarith [right c2], by linarith⟩ e1.symm
      · have e1 : (B y).1 + r * (1 / 100 * backPush y) = 1 / 4 + k := congrArg Prod.fst e
        have e2 : (1 - r) * (B y).2 + r * (y + 5 / 100) = 3 / 4 + l := congrArg Prod.snd e
        have hl : l = 0 := by
          have p1 := mul_le_mul_of_nonneg_left w2.le (sub_nonneg.2 hr.2)
          have p2 := mul_le_mul_of_nonneg_left w1 (sub_nonneg.2 hr.2)
          have p3 := mul_le_mul_of_nonneg_left hy.2.le hr.1
          have p4 := mul_le_mul_of_nonneg_left hy.1 hr.1
          have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [hr.2])
          have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith [hr.2])
          omega
        subst hl
        rw [Int.cast_zero, add_zero] at e2
        rcases lt_or_ge y (35 / 100) with c | c
        · obtain ⟨-, -, w3⟩ := hlow y ⟨hy.1, c⟩
          linarith [mul_le_mul_of_nonneg_left w3 (sub_nonneg.2 hr.2),
            mul_le_mul_of_nonneg_left c.le hr.1, hr.2]
        rw [(backShadow_late (n := n) (a := a) ⟨c, hy.2⟩).2.1] at e2
        have hy70 : y ∈ Icc (70 / 100 : ℝ) (75 / 100) := by
          constructor <;> linarith [mul_le_of_le_one_left (show (0 : ℝ) ≤ 5 / 100 by norm_num) hr.2,
            mul_nonneg hr.1 (show (0 : ℝ) ≤ 5 / 100 by norm_num)]
        simp only [B] at e1
        rw [(backShadow_late (n := n) (a := a) ⟨c, hy.2⟩).2.2
            ⟨by linarith [hy70.1], by linarith [hy70.2]⟩,
          backPush_eq ⟨by linarith, by linarith [hy70.2]⟩,
          step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith [hy70.1])]
          at e1
        exact int_add_ne_of_mem (c := (1 / 4 : ℝ)) (m := a + 1) (k := k)
          (x := 5 / 6 + (a : ℝ) + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩ (by linarith)
  have m₁ : LevelMove ∅ (planeShadow h.backKnot) fun t => graphLoop g₁ (t + 216 / 1000) := by
    refine ⟨fun x => F x.1 (x.2 + 166 / 1000), ?_, fun r hr => ?_, fun r _ t ht => ht.elim,
      fun t => by simp [F, B, backShadow], fun t => ?_⟩
    · have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 + 166 / 1000 := contDiff_snd.add contDiff_const
      exact ((hsm.fst.comp hs).add (contDiff_fst.mul
        (contDiff_const.mul (contDiff_backPush.comp hs)))).prodMk
          (((contDiff_const.sub contDiff_fst).mul (hsm.snd.comp hs)).add
            (contDiff_fst.mul (hs.add contDiff_const)))
    · rcases hr.1.eq_or_lt with rfl | hr0
      · simpa [F, B, backShadow] using isLevelLoop_planeShadow (K := n) (J := 1) hk.1 hk.2
          time_backKnot (fun t => unitRepeat_add_one _ _ t)
      · exact loop r hr hr0
    · simp only [graphLoop, g₁, show t + 216 / 1000 - 5 / 100 = t + 166 / 1000 by ring]
      refine Prod.ext rfl ?_
      simp only [F]
      ring
  have m₂ : LevelMove ∅ (fun t => graphLoop g₁ (t + 216 / 1000)) fun t => graphLoop g₁ t :=
    levelMove_reparam hg₁.isLevelLoop (contDiff_id.add contDiff_const) contDiff_id
      (fun t => add_right_comm _ _ _) (fun _ => rfl) (fun t => by simp) (fun t => by simp)
      fun t ht => ht.elim
  exact (m₁.moves.trans m₂.moves).trans (levelMove_graph hg₁ hg fun t ht => ht.elim).moves

end Canon.PretzelTwoThree

end
