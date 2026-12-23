import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# The band between two concentric circles

In the polar chart the band between two concentric circles is flat, and banding the inner one to a
copy of the outer one gives the crescent.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.SurgeryExamples

open SpatialFramedLink

/-- Points at angle less than `π / 3` from the first axis lie in the chart's cube. -/
lemma mem_chart_cube {a α : ℝ} (ha : |a| ≤ 2) (hα : |α| < π / 3) :
    !₂[exp a * cos α, exp a * sin α, 0] ∈ chart '' bandCube := by
  have hp := pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hα
  have hy : |tan α| ≤ 2 := by
    have m := strictMonoOn_tan.monotoneOn
    have b1 : tan α ≤ √3 := by
      rw [← tan_pi_div_three]; exact m ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2.le
    have b2 : -√3 ≤ tan α := by
      rw [← tan_pi_div_three, ← tan_neg]
      exact m ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1.le
    have : √3 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨!₂[a, tan α, 0], fun i => by fin_cases i <;> simp [ha, hy], ?_⟩
  ext i
  fin_cases i <;> simp [chart, arctan_tan (by linarith : -(π / 2) < α) (by linarith)]

/-- A crescent point at neither radius lies in the chart's cube. -/
lemma crescent_mem_of_abs_lt {t : ℝ} (h : |cos (2 * π * t)| < 1 / 4) :
    crescent t ∈ chart '' bandCube := by
  have hp := pi_pos
  have ha : |step (cos (2 * π * t))| ≤ 2 := by
    have := smoothTransition.nonneg (2 * cos (2 * π * t) + 1 / 2)
    have := smoothTransition.le_one (2 * cos (2 * π * t) + 1 / 2)
    rw [abs_le, step]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hq := sin_sq_add_cos_sq (2 * π * t)
  have b := abs_le.1 (abs_sin_le_one (2 * π * t))
  rcases le_total 0 (sin (2 * π * t)) with hn | hn
  · have : 15 / 16 < sin (2 * π * t) := by nlinarith
    convert mem_chart_cube ha (α := crescentAngle t - 2 * π)
      (abs_lt.2 ⟨by unfold crescentAngle; nlinarith, by unfold crescentAngle; nlinarith⟩) using 1
    simp [crescent, crescentRadius]
  · have : sin (2 * π * t) < -(15 / 16) := by nlinarith
    convert mem_chart_cube ha (α := crescentAngle t)
      (abs_lt.2 ⟨by unfold crescentAngle; nlinarith, by unfold crescentAngle; nlinarith⟩) using 1
    simp [crescent, crescentRadius]

/-- The chart's cube meets a circle at height zero in a side of the band. -/
lemma preimage_circle (a : ℝ) (ha : |a| ≤ 2) :
    chart ⁻¹' Set.range (circle (exp a) 0) ∩ bandCube = bandSide a := by
  ext q
  constructor
  · rintro ⟨⟨t, ht⟩, hq⟩
    have hu := congrArg unchart ht
    rw [unchart_chart] at hu
    have h0 : q 0 = a := by
      rw [← hu]
      simp [unchart, circle]
      rw [show (exp a * cos (2 * π * t)) ^ 2 + (exp a * sin (2 * π * t)) ^ 2 = exp a ^ 2 by
        linear_combination exp a ^ 2 * sin_sq_add_cos_sq (2 * π * t), log_pow, log_exp]
      simp
    exact ⟨h0, hq 1, by rw [← hu]; simp [unchart, circle]⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨arctan (q 1) / (2 * π), ?_⟩, fun i => ?_⟩
    · rw [circle_eq_of_angle]; simp [chart, h0, h2]
    · fin_cases i <;> simp [h0, h1, h2, ha]

lemma isVertical (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsVerticalInCube chart γ fun _ => ez :=
  fun t q _ _ => ⟨1, one_pos, by simpa [ez] using (fderiv_chart_ez q).symm⟩

lemma before_isParallelWidth : before.IsParallelWidth (1 : Fin 2) 3 := by
  refine ⟨by norm_num, fun s _ t => ?_, fun s _ r _ t u h => ?_, fun k hk s _ t u h => ?_⟩
  · rw [pushOff_before, LinearIndependent.pair_iff]
    intro a b hab
    have h2 : b = 0 := by
      simpa [deriv_circle, before, ez] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hab
    subst h2
    refine ⟨?_, rfl⟩
    simpa [deriv_circle_ne_zero (exp_ne_zero 1) (-3 + s) t] using hab
  · rw [pushOff_before, pushOff_before] at h
    obtain ⟨-, hz, hk⟩ := circle_eq_imp (exp_pos _) (exp_pos _) h
    exact ⟨by linarith, hk⟩
  · obtain rfl : k = (0 : Fin 2) :=
      (by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) k hk
    rw [pushOff_before] at h
    have := exp_injective (circle_eq_imp (exp_pos _) (exp_pos _) h).1
    norm_num at this

lemma crescent_range_diff :
    Set.range crescent \ chart '' bandCube =
      (Set.range (circle (exp (-1)) 0) ∪ Set.range (circle (exp 1) 0)) \ chart '' bandCube := by
  have hp := pi_pos
  ext p
  constructor
  · rintro ⟨⟨t, rfl⟩, hn⟩
    refine ⟨?_, hn⟩
    rcases le_or_gt (1 / 4) |cos (2 * π * t)| with h | h
    · rcases le_abs'.1 h with h | h
      · left
        refine ⟨crescentAngle t / (2 * π), ?_⟩
        rw [circle_eq_of_angle]; simp [crescent, crescentRadius, step_of_le h]
      · right
        refine ⟨crescentAngle t / (2 * π), ?_⟩
        rw [circle_eq_of_angle]; simp [crescent, crescentRadius, step_of_ge h]
    · exact absurd (crescent_mem_of_abs_lt h) hn
  · rintro ⟨hc, hn⟩
    refine ⟨?_, hn⟩
    obtain ⟨a, ha, s, rfl⟩ : ∃ a, (a = -1 ∨ a = 1) ∧ ∃ s, circle (exp a) 0 s = p := by
      rcases hc with h | h
      exacts [⟨-1, .inl rfl, h⟩, ⟨1, .inr rfl, h⟩]
    have habs : |a| ≤ 2 := by rcases ha with rfl | rfl <;> norm_num
    set α := toIcoMod two_pi_pos 0 (2 * π * s) with hα
    have hαm : α ∈ Set.Ico 0 (2 * π) := by
      simpa using toIcoMod_mem_Ico two_pi_pos 0 (2 * π * s)
    have hpα : circle (exp a) 0 s = !₂[exp a * cos α, exp a * sin α, 0] := by
      have e : 2 * π * s = α + toIcoDiv two_pi_pos 0 (2 * π * s) * (2 * π) := by
        rw [← zsmul_eq_mul]; exact (toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 (2 * π * s)).symm
      rw [circle, e]
      simp [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rw [hpα] at hn ⊢
    have hlo : π / 3 ≤ α := le_of_not_gt fun h =>
      hn (mem_chart_cube habs (abs_lt.2 ⟨by linarith [hαm.1], h⟩))
    have hhi : α ≤ 5 * π / 3 := le_of_not_gt fun h => hn (by
      convert mem_chart_cube habs (α := α - 2 * π)
        (abs_lt.2 ⟨by linarith, by linarith [hαm.2]⟩) using 1
      simp)
    set u := (α - π) / (3 * π / 4) with hu
    have hu1 : -(8 / 9) ≤ u := by rw [hu, le_div_iff₀ (by positivity)]; linarith
    have hu2 : u ≤ 8 / 9 := by rw [hu, div_le_iff₀ (by positivity)]; linarith
    have hc' : 1 / 4 ≤ cos (arcsin u) := by
      rw [cos_arcsin, le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    have key : ∀ β : ℝ, sin β = u → step (cos β) = a →
        crescent (β / (2 * π)) = !₂[exp a * cos α, exp a * sin α, 0] := by
      intro β h1 h2
      have he : 2 * π * (β / (2 * π)) = β := mul_div_cancel₀ _ (by positivity)
      have hθ : π + 3 * π / 4 * u = α := by rw [hu]; field_simp; ring
      simp [crescent, crescentRadius, crescentAngle, he, h1, h2, hθ]
    have hsin : sin (arcsin u) = u := sin_arcsin (by linarith) (by linarith)
    rcases ha with rfl | rfl
    · exact ⟨_, key (π - arcsin u) (by rw [sin_pi_sub, hsin])
        (step_of_le (by rw [cos_pi_sub]; linarith))⟩
    · exact ⟨_, key (arcsin u) hsin (step_of_ge hc')⟩

lemma crescent_inside :
    chart ⁻¹' Set.range crescent ∩ bandCube ⊆ {q | q 1 ≠ 0 ∧ q 2 = 0} := by
  rintro q ⟨⟨t, ht⟩, -⟩
  have hp := pi_pos
  have hu := congrArg unchart ht
  rw [unchart_chart] at hu
  refine ⟨fun h1 => ?_, by rw [← hu]; simp [unchart, crescent]⟩
  have hy : exp (q 0) * sin (arctan (q 1)) = crescentRadius t * sin (crescentAngle t) := by
    simpa [chart, crescent] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) ht.symm
  have hx : exp (q 0) * cos (arctan (q 1)) = crescentRadius t * cos (crescentAngle t) := by
    simpa [chart, crescent] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) ht.symm
  simp [h1] at hx hy
  rcases hy with hy | hy
  · exact exp_ne_zero _ hy
  have b := abs_le.1 (abs_sin_le_one (2 * π * t))
  have h0 : 3 * π / 4 * sin (2 * π * t) = 0 := by
    rw [crescentAngle, sin_add] at hy
    simp at hy
    exact (sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hy
  rw [crescentAngle, h0] at hx
  simp at hx
  have := exp_pos (q 0)
  have : 0 < crescentRadius t := exp_pos _
  linarith

lemma circle_outside {z : ℝ} (hz : z < -2) (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ bandCube)
    (t : ℝ) : circle (exp 1) z t ≠ chart q := fun h => by
  have h2 : q 2 = z := by
    simpa [circle, chart] using (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h).symm
  have := (abs_le.1 (hq 2)).1
  linarith

/-- The inner circle is banded to a copy of the circle below it, giving the crescent, whatever
further circles of radius `e` lie below. -/
lemma isBandedAlong_crescent {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents} (hij : i ≠ j)
    (hi : A.curve i = circle (exp (-1)) 0) (hj : A.curve j = circle (exp 1) (-3))
    (hk : ∀ k, k ≠ i → ∃ z < -2, A.curve k = circle (exp 1) z) (hpar : A.IsParallelWidth j 3)
    (hA : ∀ k t, A.framing k t = ez) (hB : ∀ t, B.framing (e i) t = ez)
    (hrange : Set.range (B.curve (e i)) = Set.range crescent)
    (hsame : ∀ k, k ≠ i → B.curve (e k) = A.curve k ∧ B.framing (e k) = A.framing k) :
    A.IsBandedAlong B e i j 3 chart := by
  have hpush : ∀ s, A.pushOff j s = circle (exp 1) (-3 + s) := fun s => by
    funext t
    ext l
    fin_cases l <;> simp [SpatialFramedLink.pushOff, hj, hA, circle, ez]
  have hfB : B.framing (e i) = fun _ => ez := funext hB
  have hfA : ∀ k, A.framing k = fun _ => ez := fun k => funext (hA k)
  refine ⟨hij, hpar, contDiff_chart, Function.LeftInverse.injective unchart_chart,
    fderiv_chart_injective, hsame, fun k h => ?_, ?_, ?_, fun r hr t q hq h0 h => ?_, ?_, ?_,
    hfA i ▸ isVertical _, hfA j ▸ isVertical _, hfB ▸ isVertical _,
    fun _ _ _ _ => ⟨1, one_pos, by simp [hA, hB]⟩, fun _ _ _ _ => ⟨1, one_pos, by simp [hA, hB]⟩⟩
  · obtain ⟨z, hz, hc⟩ := hk k h
    rw [hc, Set.disjoint_left]
    rintro - ⟨t, rfl⟩ ⟨q, hq, hq'⟩
    exact circle_outside hz q hq t hq'.symm
  · rw [hi]; exact preimage_circle (-1) (by norm_num)
  · rw [hpush]; norm_num; exact preimage_circle 1 (by norm_num)
  · rw [hpush] at h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [chart, circle, h0] at this
    linarith [hr.2]
  · rw [hrange, hi, hpush]; norm_num; exact crescent_range_diff
  · rw [hrange]; exact crescent_inside

/-- Two circles are banded to any framed link made of the crescent, in either direction, and the
outer circle. -/
lemma isBandedAlong_before {B : SpatialFramedLink}
    {e : Fin before.numComponents ≃ Fin B.numComponents}
    (hrange : Set.range (B.curve (e (0 : Fin 2))) = Set.range crescent)
    (hB : ∀ t, B.framing (e (0 : Fin 2)) t = ez) (h1 : B.curve (e (1 : Fin 2)) = circle (exp 1)
      (-3))
    (hf1 : B.framing (e (1 : Fin 2)) = fun _ => ez) :
    before.IsBandedAlong B e (0 : Fin 2) (1 : Fin 2) 3 chart :=
  isBandedAlong_crescent (by decide : (0 : Fin 2) ≠ 1) rfl rfl
    (fun k hk => ⟨-3, by norm_num, by
      obtain rfl : k = (1 : Fin 2) := (by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) k hk
      rfl⟩)
    before_isParallelWidth (fun _ _ => rfl) hB hrange fun k hk => by
      obtain rfl : k = (1 : Fin 2) := (by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) k hk
      exact ⟨h1, hf1⟩

/-- On the inner circle the reversed crescent moves with the circle. -/
lemma deriv_reversed_crescent {u s : ℝ} (h : crescent u = circle (exp (-1)) 0 s) :
    ∃ c : ℝ, 0 < c ∧
      deriv (fun t => crescent (-t)) (-u) = c • deriv (circle (exp (-1)) 0) s := by
  have hp := pi_pos
  have hx : crescentRadius u * cos (crescentAngle u) = exp (-1) * cos (2 * π * s) := by
    simpa [crescent, circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hy : crescentRadius u * sin (crescentAngle u) = exp (-1) * sin (2 * π * s) := by
    simpa [crescent, circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have hr : crescentRadius u = exp (-1) := by
    refine (sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).1 ?_
    show crescentRadius u ^ 2 = exp (-1) ^ 2
    linear_combination (crescentRadius u * cos (crescentAngle u) + exp (-1) * cos
      (2 * π * s)) * hx +
      (crescentRadius u * sin (crescentAngle u) + exp (-1) * sin (2 * π * s)) * hy -
      crescentRadius u ^ 2 * sin_sq_add_cos_sq (crescentAngle u) +
      exp (-1) ^ 2 * sin_sq_add_cos_sq (2 * π * s)
  have hc : cos (2 * π * u) < 0 := by
    have hs : step (cos (2 * π * u)) = -1 := exp_injective hr
    rcases lt_trichotomy (cos (2 * π * u)) 0 with hc | hc | hc
    · exact hc
    · rw [hc] at hs
      have hz : 0 < smoothTransition (2 * 0 + 1 / 2 : ℝ) :=
        smoothTransition.pos_of_pos (by norm_num)
      unfold step at hs
      linarith
    · exact absurd (step_pos hc) (by linarith)
  rw [hr] at hx hy
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  have hθ : HasDerivAt crescentAngle (3 * π / 4 * (cos (2 * π * u) * (2 * π))) u :=
    ((hl.sin).const_mul _).const_add _
  have hρ : HasDerivAt crescentRadius 0 u := by
    have hd : DifferentiableAt ℝ crescentRadius u :=
      ((contDiff_exp.comp (contDiff_step.comp
        (contDiff_cos.comp (contDiff_const.mul contDiff_id)))).differentiable (by simp)) u
    have hmin : IsLocalMin crescentRadius u := Filter.Eventually.of_forall fun t => by
      rw [hr]
      refine exp_le_exp.2 ?_
      have := smoothTransition.nonneg (2 * cos (2 * π * t) + 1 / 2)
      unfold step
      linarith
    simpa [hmin.deriv_eq_zero] using hd.hasDerivAt
  refine ⟨-(3 * π / 4 * (cos (2 * π * u) * (2 * π))) / (2 * π),
    div_pos (neg_pos.2 (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos hc (by positivity)))) (by positivity), ?_⟩
  have hd := ((contDiff_crescent.differentiable (by simp)) u).hasDerivAt
  have e : deriv (fun t => crescent (-t)) (-u) = -deriv crescent u := by
    rw [deriv_comp_neg, neg_neg]
  rw [e, deriv_circle]
  ext j
  have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt u hd
  have key : ∀ (g : ℝ → ℝ) (g' : ℝ), (∀ t, crescent t j = g t) → HasDerivAt g g' u →
      deriv crescent u j = g' := fun g g' hg hg' =>
    (hj.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hg t).symm)).unique hg'
  have hx' : cos (crescentAngle u) = cos (2 * π * s) := mul_left_cancel₀ (exp_ne_zero _) hx
  have hy' : sin (crescentAngle u) = sin (2 * π * s) := mul_left_cancel₀ (exp_ne_zero _) hy
  fin_cases j
  · have := key _ _ (fun t => by simp [crescent]) (hρ.mul hθ.cos)
    simp at this ⊢
    rw [this, hr, hy']
    field_simp
  · have := key _ _ (fun t => by simp [crescent]) (hρ.mul hθ.sin)
    simp at this ⊢
    rw [this, hr, hx']
    field_simp
  · have := key _ _ (fun t => by simp [crescent]) (hasDerivAt_const u (0 : ℝ))
    simp at this ⊢
    exact this

/-- A band leaves some point of the circle that it joins free. -/
lemma exists_circle_notMem {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r z a : ℝ}
    (hr : 0 < r) (hφ : IsBandChart φ) (hpre : φ ⁻¹' Set.range
      (circle r z) ∩ bandCube = bandSide a) :
    ∃ s, circle r z s ∉ φ '' bandCube := by
  by_contra hall
  push Not at hall
  have hq : ∀ t, ∃ q ∈ bandSide a, φ q = circle r z t := fun t => by
    obtain ⟨q, hq, e⟩ := hall t
    exact ⟨q, hpre.subset ⟨⟨t, e.symm⟩, hq⟩, e⟩
  choose q hside hval using hq
  have hinv : ∀ t, Function.invFun φ (circle r z t) = q t := fun t => by
    rw [← hval t]
    exact Function.leftInverse_invFun hφ.injective (q t)
  have hc : Continuous q := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rw [funext fun u => (hinv u).symm]
    exact (hval t ▸ hφ.continuous_invFun (q t)).comp (contDiff_circle _ _).continuous.continuousAt
  refine IsSimpleLoop.false_of_real (f := fun t => q t 1)
    ⟨by fun_prop, fun t => ?_, fun s t h => ?_⟩
  · show q (t + 1) 1 = q t 1
    rw [← hinv, ← hinv, circle_periodic _ _ t]
  · have e : q s = q t := by
      ext k
      fin_cases k
      · exact (hside s).1.trans (hside t).1.symm
      · exact h
      · exact (hside s).2.2.trans (hside t).2.2.symm
    exact (circle_eq_imp hr hr
      ((hval s).symm.trans ((congrArg φ e).trans (hval t)))).2.2

end Canon.SurgeryExamples

end
