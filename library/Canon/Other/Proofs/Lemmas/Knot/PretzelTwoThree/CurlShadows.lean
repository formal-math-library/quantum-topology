import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlModel

/-!
# The shadows of the smoothed curls

The three smoothings of the curl with one crossing are at one time. Their shadows are loops of
the level, and their speeds are those of the curl outside the box and those of the corners inside.

## Main definitions

* `Canon.PretzelTwoThree.planeShadow`
* `Canon.PretzelTwoThree.curlGraph`

## Main results

* `Canon.PretzelTwoThree.isLevelLoop_planeShadow`
* `Canon.PretzelTwoThree.time_shortKnot`, `Canon.PretzelTwoThree.time_loopKnot`,
  `Canon.PretzelTwoThree.time_backKnot`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The two angles of a curve in straight coordinates. -/
def planeShadow (c : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ := ((c t).1, (c t).2.1)

lemma hasDerivAt_fst_of {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt c c' t) :
    HasDerivAt (fun u => (c u).1) c'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_snd_fst_of {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {t : ℝ} (h : HasDerivAt c c' t) :
    HasDerivAt (fun u => (c u).2.1) c'.2.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    |>.comp_hasDerivAt t h

lemma hasDerivAt_planeShadow {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt c c' t) : HasDerivAt (planeShadow c) (c'.1, c'.2.1) t :=
  (hasDerivAt_fst_of h).prodMk (hasDerivAt_snd_fst_of h)

/-- Curves that agree round a time have shadows that agree round it. -/
lemma planeShadow_eventuallyEq {f g : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    planeShadow f =ᶠ[𝓝 t] planeShadow g := by
  filter_upwards [h] with u hu
  simp [planeShadow, hu]

/-- The shadow of a knot at one time that avoids the sides is a loop. -/
theorem isLevelLoop_planeShadow {c : ℝ → ℝ × ℝ × ℝ} {θ : ℝ} {K J : ℤ} (hc : IsStraightKnot c)
    (ha : AvoidsSides c) (hθ : ∀ t, (c t).2.2 = θ)
    (hper : ∀ t, c (t + 1) = c t + ((K : ℝ), (J : ℝ), 0)) : IsLevelLoop (planeShadow c) where
  smooth := hc.smooth.fst.prodMk hc.smooth.snd.fst
  periodic := ⟨K, J, fun t => by simp [planeShadow, hper]⟩
  injective s t := fun ⟨k, l, e⟩ => by
    simp only [planeShadow, Prod.mk_add_mk, Prod.mk.injEq] at e
    exact hc.injective s t ⟨k, l, Prod.ext e.1 (Prod.ext e.2 (by simp [hθ]))⟩
  moving t e := by
    have h : HasDerivAt (planeShadow c) ((deriv c t).1, (deriv c t).2.1) t :=
      hasDerivAt_planeShadow (hc.smooth.differentiable (by simp) t).hasDerivAt
    rw [h.deriv, Prod.mk_eq_zero] at e
    rcases hc.moving t with m | m
    exacts [m e.1, m e.2]
  free t := ha t

/-- A curve at one time is the level curve over its shadow. -/
lemma levelCurve_planeShadow {c : ℝ → ℝ × ℝ × ℝ} {θ : ℝ} (hθ : ∀ t, (c t).2.2 = θ) :
    levelCurve θ (planeShadow c) = c :=
  funext fun t => Prod.ext rfl (Prod.ext rfl (hθ t).symm)

lemma planeShadow_unitRepeat_add_int (K J : ℤ) (f : ℝ → ℝ × ℝ × ℝ) (t : ℝ) (m : ℤ) :
    planeShadow (unitRepeat ((K : ℝ), (J : ℝ), 0) f) (t + m) =
      planeShadow (unitRepeat ((K : ℝ), (J : ℝ), 0) f) t + ((m : ℝ) * K, (m : ℝ) * J) := by
  simp only [planeShadow, unitRepeat, Int.fract_add_intCast, Int.floor_add_intCast]
  ext <;> simp <;> ring

/-- The shadow of a path that repeats with an advance, and its speed. -/
lemma hasDerivAt_planeShadow_unitRepeat {C : ℝ → ℝ × ℝ × ℝ} {K J : ℤ} {c P t : ℝ} {p v : ℝ × ℝ}
    (hfit : ∀ᶠ y in 𝓝 (0 : ℝ), C (c + P * (y + 1)) = C (c + P * y) + ((K : ℝ), (J : ℝ), 0))
    (hp : planeShadow C (c + P * Int.fract t) = p)
    (hv : HasDerivAt (planeShadow C) v (c + P * Int.fract t)) :
    planeShadow (unitRepeat ((K : ℝ), (J : ℝ), 0) fun y => C (c + P * y)) t =
        p + ((⌊t⌋ : ℝ) * K, (⌊t⌋ : ℝ) * J) ∧
      HasDerivAt (planeShadow (unitRepeat ((K : ℝ), (J : ℝ), 0) fun y => C (c + P * y)))
        (P • v) t := by
  have e : planeShadow (unitRepeat ((K : ℝ), (J : ℝ), 0) fun y => C (c + P * y)) =ᶠ[𝓝 t]
      fun u => planeShadow C (c + P * (u - ⌊t⌋)) + ((⌊t⌋ : ℝ) * K, (⌊t⌋ : ℝ) * J) := by
    filter_upwards [eventually_unitRepeat (f := fun y => C (c + P * y)) hfit t] with u hu
    simp only [planeShadow, hu]
    ext <;> simp
  refine ⟨?_, ?_⟩
  · rw [e.eq_of_nhds, ← hp]
    rfl
  · have d : HasDerivAt (fun u : ℝ => c + P * (u - ⌊t⌋)) P t :=
      ((((hasDerivAt_id t).sub_const _).const_mul _).const_add _).congr_deriv (by ring)
    exact ((hv.scomp_of_eq t d rfl).add_const _).congr_of_eventuallyEq e

/-- The base of the curl as a graph. -/
def curlGraph (n a : ℤ) : ℝ → ℝ := unitRepeat (n : ℝ) (curlBase n a)

variable {n a : ℤ} {t z τ : ℝ}

lemma curlCrossing_of_mem (h : τ ∈ Ico (0 : ℝ) 1) : curlCrossing n a τ = curlLift n a τ := by
  simp [curlCrossing, unitRepeat, Int.fract_eq_self.2 h, Int.floor_eq_zero_iff.2 h]

lemma curlGraph_of_mem (h : τ ∈ Ico (0 : ℝ) 1) : curlGraph n a τ = curlBase n a τ := by
  simp [curlGraph, unitRepeat, Int.fract_eq_self.2 h, Int.floor_eq_zero_iff.2 h]

lemma curlGraph_of_flat (h : τ ∈ Icc (0 : ℝ) (45 / 100)) : curlGraph n a τ = 5 / 6 + a := by
  rw [curlGraph_of_mem ⟨h.1, by linarith [h.2]⟩, curlBase_of_le h.2]

lemma curlGraph_of_upper (h : τ ∈ Icc (65 / 100 : ℝ) (85 / 100)) :
    curlGraph n a τ = 5 / 6 + a + 1 := by
  rw [curlGraph_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩, curlBase,
    step_of_ge (a := 45 / 100) (by norm_num) h.1, step_of_le (a := 85 / 100) (by norm_num) h.2]
  ring

/-- After the curl the knot is the graph at the time of the box. -/
lemma curlCrossing_of_late (h : τ ∈ Icc (365 / 1000 : ℝ) (1255 / 1000)) :
    curlCrossing n a τ = (curlGraph n a τ, τ, 20 / 100) := by
  have key : ∀ {u : ℝ}, u ∈ Ico (0 : ℝ) 1 → (u ≤ 255 / 1000 ∨ 365 / 1000 ≤ u) →
      curlLift n a u = (curlBase n a u, u, 20 / 100) := fun {u} hu hoff => by
    simp only [curlLift, curlPlane, curlAside_of_off hoff, add_zero]
    rcases hoff with c | c
    · rw [curlRise_of_le (by linarith), bend_eq_zero_off (le_abs.2 (.inr (by linarith)))]
      simp
    · rw [curlRise_of_ge (by linarith), bend_eq_zero_off (le_abs.2 (.inl (by linarith)))]
      simp
  rcases lt_or_ge τ 1 with c | c
  · rw [curlCrossing_of_mem ⟨by linarith [h.1], c⟩, key ⟨by linarith [h.1], c⟩ (.inr h.1),
      curlGraph_of_mem ⟨by linarith [h.1], c⟩]
  · have hf : Int.fract τ = τ - 1 := Int.fract_eq_iff.2 ⟨by linarith, by linarith [h.2], 1, by simp⟩
    have hfl : ⌊τ⌋ = 1 := Int.floor_eq_iff.2 ⟨by simpa using c, by push_cast; linarith [h.2]⟩
    simp only [curlCrossing, curlGraph, unitRepeat, hf, hfl]
    rw [key ⟨by linarith, by linarith [h.2]⟩ (.inl (by linarith [h.2]))]
    simp

/-- Up to the first rise of the base the shadow of the curl is the curl right of the moving
side. -/
lemma hasDerivAt_planeShadow_curlCrossing (h : τ ∈ Ioo (0 : ℝ) (45 / 100)) :
    planeShadow (curlCrossing n a) τ = (5 / 6 + a + curlAside τ, curlRise τ) ∧
      HasDerivAt (planeShadow (curlCrossing n a)) (deriv curlAside τ, deriv curlRise τ) τ := by
  have e : planeShadow (curlCrossing n a) =ᶠ[𝓝 τ]
      fun u => (5 / 6 + a + curlAside u, curlRise u) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
    simp [planeShadow, curlCrossing_of_mem ⟨hu.1.le, (by linarith [hu.2] : u < 1)⟩, curlLift,
      curlPlane, curlBase_of_le hu.2.le]
  exact ⟨e.eq_of_nhds, ((((hasDerivAt_curlAside τ).differentiableAt.hasDerivAt.const_add _).prodMk
    (hasDerivAt_curlRise τ).differentiableAt.hasDerivAt).congr_of_eventuallyEq e)⟩

/-- A curve that follows the curl at a shift of the time. -/
lemma hasDerivAt_planeShadow_shift {f : ℝ → ℝ × ℝ × ℝ} {c : ℝ}
    (hf : f =ᶠ[𝓝 z] fun y => curlCrossing n a (y + c)) (h : z + c ∈ Ioo (0 : ℝ) (45 / 100)) :
    planeShadow f z = (5 / 6 + a + curlAside (z + c), curlRise (z + c)) ∧
      HasDerivAt (planeShadow f) (deriv curlAside (z + c), deriv curlRise (z + c)) z := by
  obtain ⟨e, d⟩ := hasDerivAt_planeShadow_curlCrossing (n := n) (a := a) h
  have hf' := planeShadow_eventuallyEq hf
  exact ⟨hf'.eq_of_nhds.trans e, (d.comp_add_const z c).congr_of_eventuallyEq hf'⟩

/-- A curve in the box that follows a corner: each angle moves one way, and the speeds add up
to one. -/
lemma hasDerivAt_planeShadow_corner {f : ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ} {s A B E c : ℝ}
    (hA : A * A = 1) (hB : B * B = 1) (hE : E * E = 1) (hz : |z - c| < s)
    (hf : f =ᶠ[𝓝 z] fun y => x + cornerPoint s A B E (y - c)) :
    ∃ u w u' w' : ℝ, |u| < s ∧ |w| < s ∧ 0 ≤ A * E * u ∧ B * E * w ≤ 0 ∧
      0 ≤ u' ∧ 0 ≤ w' ∧ u' + w' = 1 ∧ planeShadow f z = (x.1 + u, x.2.1 + w) ∧
      HasDerivAt (planeShadow f) (A * u', B * w') z := by
  have hs : 0 < s := (abs_nonneg _).trans_lt hz
  obtain ⟨hu, hw, -⟩ := cornerPoint_mem hs hA hB hE hz
  set D := deriv (roundedDist s) (z - c)
  have hD : |E * D| ≤ 1 := by
    rw [abs_mul, show |E| = 1 by rcases mul_self_eq_one_iff.1 hE with rfl | rfl <;> simp, one_mul]
    exact abs_deriv_roundedDist_le hs _
  obtain ⟨D1, D2⟩ := abs_le.1 hD
  have hf' := planeShadow_eventuallyEq hf
  obtain ⟨q1, q2⟩ : -roundedDist s (z - c) ≤ E * (z - c) ∧ E * (z - c) ≤ roundedDist s (z - c) := by
    refine abs_le.1 ?_
    rw [abs_mul, show |E| = 1 by rcases mul_self_eq_one_iff.1 hE with rfl | rfl <;> simp, one_mul]
    exact abs_le_roundedDist hs _
  refine ⟨_, _, (1 + E * D) / 2, (1 - E * D) / 2, hu, hw, ?_, ?_, by linarith, by linarith, by ring,
    hf'.eq_of_nhds, ?_⟩
  · rw [show A * E * (cornerPoint s A B E (z - c)).1 =
        A * A * (E * (z - c) + E * E * roundedDist s (z - c)) / 2 by simp [cornerPoint]; ring,
      hA, hE]
    linarith
  · rw [show B * E * (cornerPoint s A B E (z - c)).2.1 =
        B * B * (E * (z - c) - E * E * roundedDist s (z - c)) / 2 by simp [cornerPoint]; ring,
      hB, hE]
    linarith
  have hd := ((((contDiff_cornerPoint hs A B E).differentiable (by simp) (z - c)).hasDerivAt
    |>.comp_sub_const z c).const_add x)
  refine ((hasDerivAt_planeShadow hd).congr_of_eventuallyEq hf').congr_deriv ?_
  rw [deriv_cornerPoint hs]
  exact Prod.ext (by simp [D, mul_div_assoc]) (by simp [D, mul_div_assoc])

/-- Far from the box the curl is at the time of the box. -/
lemma time_curlCrossing_of_far (h : τ ∈ farTimes (2 / 1000) (4 / 1000) (17 / 100) (325 / 1000)) :
    (curlCrossing n a τ).2.2 = 20 / 100 := by
  obtain ⟨⟨h1, h2⟩, -, h4⟩ := h
  rcases lt_or_ge τ 1 with c | c
  · rw [curlCrossing_of_mem ⟨by linarith, c⟩, curlLift, bend_eq_zero_off (by linarith)]
    simp
  · rw [curlCrossing_of_late ⟨by linarith, by linarith⟩]

lemma time_shortKnot (t : ℝ) : ((isSelfCrossing_curlCrossing n a).shortKnot t).2.2 = 20 / 100 := by
  have h := isSelfCrossing_curlCrossing n a
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  simp only [IsSelfCrossing.shortKnot, unitRepeat, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero]
  rcases h.shortcut_cases (h.shortTime_mem ht).1 (h.shortTime_mem ht).2 with
    ⟨τ, hτ, e, -⟩ | ⟨-, e⟩ <;> rw [e]
  · exact time_curlCrossing_of_far hτ
  · simp [cornerPoint]

lemma time_loopKnot (t : ℝ) : ((isSelfCrossing_curlCrossing n a).loopKnot t).2.2 = 20 / 100 := by
  have h := isSelfCrossing_curlCrossing n a
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  simp only [IsSelfCrossing.loopKnot, unitRepeat, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero]
  rcases h.cutLoop_cases (h.loopTime_mem ht) with ⟨τ, hτ, e, -⟩ | ⟨-, e⟩ <;> rw [e]
  · exact time_curlCrossing_of_far hτ
  · simp [cornerPoint]

lemma time_backKnot (t : ℝ) : ((isSelfCrossing_curlCrossing n a).backKnot t).2.2 = 20 / 100 := by
  have h := isSelfCrossing_curlCrossing n a
  have ht : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  simp only [IsSelfCrossing.backKnot, unitRepeat, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero]
  rcases h.turnBack_cases (backTime_mem ht) with ⟨τ, hτ, e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact time_curlCrossing_of_far hτ
  · simp [cornerPoint]
  · simp [cornerPoint]

end Canon.PretzelTwoThree

end
