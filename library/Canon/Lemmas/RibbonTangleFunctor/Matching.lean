import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Topology.RibbonTangle.Bands

/-!
# Ribbon tangles with prescribed ends

Every matching of the ends of two words, in which the two ends of a pair fit together, is that of
the bands of a ribbon tangle. Each band leaves its level straight, goes to a plane of its own, moves
to the place of its other end there, and comes back. Over one colour there is such a matching if and
only if the words have the same degree, the number of upward ends less that of downward ends.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.Matching.band`: a band between two places.
* `ComparisonTheorems.RibbonTangleFunctor.Matching.degree`: the degree of a word.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.Matching.exists_of_slot`
* `ComparisonTheorems.RibbonTangleFunctor.Matching.exists_tangle_iff`
-/

open Real Set Topology unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor.Matching

universe w

/-- A smooth step: `0` up to `1/3` and `1` from `2/3` on. -/
def step (t : ℝ) : ℝ := smoothTransition (3 * t - 1)

/-- A smooth function that is `0` near `0` and `1` and is `1` from `1/4` to `3/4`. -/
def bump (t : ℝ) : ℝ := smoothTransition (8 * t - 1) * smoothTransition (7 - 8 * t)

/-- The height of a band with both ends at the bottom. -/
def depth (t : ℝ) : ℝ := t + step t * (1 - 2 * t)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) step :=
  (smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bump :=
  ((smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    ((smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The step is `0` up to `1/3`. -/
theorem step_of_le {t : ℝ} (h : t ≤ 1 / 3) : step t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `2/3` on. -/
theorem step_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : step t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The step does not decrease. -/
theorem step_mono : Monotone step := fun _ _ h => smoothTransition.monotone (by linarith)

/-- The step is symmetric about the middle: its values at `t` and `1 - t` add up to `1`. -/
theorem step_one_sub (t : ℝ) : step (1 - t) = 1 - step t := by
  rw [step, step, ← smoothTransition_one_sub]
  ring_nf

/-- Before the middle the step is below `1/2`. -/
theorem step_lt_half {t : ℝ} (h : t < 1 / 2) : step t < 1 / 2 :=
  smoothTransition_lt_half (by linarith)

/-- The bump is `0` up to `1/8`. -/
theorem bump_of_le {t : ℝ} (h : t ≤ 1 / 8) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The bump is `0` from `7/8` on. -/
theorem bump_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (x := 7 - 8 * t) (by linarith), mul_zero]

/-- The bump is `1` between `1/4` and `3/4`. -/
theorem bump_of_mem {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : bump t = 1 := by
  rw [bump, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), mul_one]

/-- A band with both ends at the bottom comes down as it went up. -/
theorem depth_one_sub (t : ℝ) : depth (1 - t) = depth t := by
  rw [depth, depth, step_one_sub]
  ring

/-- A band with both ends at the bottom climbs until the middle. -/
theorem depth_lt {t u : ℝ} (h : t < u) (hu : u ≤ 1 / 2) : depth t < depth u := by
  have h₁ := mul_pos (sub_pos.2 h)
    (show 0 < 1 - 2 * step t by linarith [step_lt_half (h.trans_le hu)])
  have h₂ := mul_nonneg (sub_nonneg.2 (step_mono h.le)) (show 0 ≤ 1 - 2 * u by linarith)
  rw [depth, depth]
  linarith

/-- A height is reached twice, at times that are symmetric about the middle. -/
theorem eq_or_eq_of_depth_eq {t u : ℝ} (h : depth t = depth u) : t = u ∨ t = 1 - u := by
  have key {t u : ℝ} (ht : t ≤ 1 / 2) (hu : u ≤ 1 / 2) (h : depth t = depth u) : t = u := by
    rcases lt_trichotomy t u with h' | h' | h'
    · exact absurd h (depth_lt h' hu).ne
    · exact h'
    · exact absurd h.symm (depth_lt h' ht).ne
  rcases le_total t (1 / 2) with ht | ht <;> rcases le_total u (1 / 2) with hu | hu
  · exact Or.inl (key ht hu h)
  · exact Or.inr (key ht (by linarith) (h.trans (depth_one_sub u).symm))
  · exact Or.inr (by linarith [key (t := 1 - t) (by linarith) hu ((depth_one_sub t).trans h)])
  · have h' : 1 - t = 1 - u := key (by linarith) (by linarith)
      ((depth_one_sub t).trans (h.trans (depth_one_sub u).symm))
    exact Or.inl (by linarith)

/-- The step has a slope everywhere. -/
theorem hasDerivAt_step (t : ℝ) : HasDerivAt step (deriv step t) t :=
  (contDiff_step.differentiable (by simp) t).hasDerivAt

/-- The slope of the step in the middle. -/
theorem deriv_step_half : deriv step (1 / 2) = 6 := by
  have h : HasDerivAt (fun t : ℝ => 3 * t - 1) (3 * 1) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h' : HasDerivAt smoothTransition 2 (3 * (1 / 2) - 1) := by
    convert smoothTransition_hasDerivAt_half using 1
    norm_num
  exact (h'.comp (1 / 2 : ℝ) h).deriv.trans (by norm_num)

/-- The surface that is ruled by the horizontal lines of direction `θ` through the points of the
curve `(a, b, h)`. -/
def ruled (a b θ h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a p.1 + (p.2 - 1 / 2) / 2 * cos (θ p.1), b p.1 + (p.2 - 1 / 2) / 2 * sin (θ p.1), h p.1)

/-- A surface ruled along a smooth curve, in directions that turn smoothly, is smooth. -/
theorem contDiff_ruled {a b θ h : ℝ → ℝ} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ruled a b θ h) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (p.2 - 1 / 2) / 2 := by fun_prop
  exact ((ha.comp contDiff_fst).add (hs.mul (contDiff_cos.comp (hθ.comp contDiff_fst)))).prodMk
    (((hb.comp contDiff_fst).add (hs.mul (contDiff_sin.comp (hθ.comp contDiff_fst)))).prodMk
      (hh.comp contDiff_fst))

/-- A ruled surface is immersed where the curve climbs, or moves faster across its ruling than the
ruling turns. -/
theorem injective_fderiv_ruled {a b θ h : ℝ → ℝ} {a' b' θ' h' t s : ℝ}
    (hr : DifferentiableAt ℝ (ruled a b θ h) (t, s)) (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hh : HasDerivAt h h' t)
    (H : h' ≠ 0 ∨ a' * sin (θ t) - b' * cos (θ t) - (s - 1 / 2) / 2 * θ' ≠ 0) :
    Function.Injective (fderiv ℝ (ruled a b θ h) (t, s)) := by
  have hs (c : ℝ) : HasDerivAt (fun s' : ℝ => (s' - 1 / 2) / 2 * c) (1 / 2 * c) s :=
    (((hasDerivAt_id s).sub_const (1 / 2)).div_const 2).mul_const c
  refine RibbonTangle.injective_fderiv_of_partial hr
    ((ha.add (hθ.cos.const_mul ((s - 1 / 2) / 2))).prodMk
      ((hb.add (hθ.sin.const_mul ((s - 1 / 2) / 2))).prodMk hh))
    (((hs (cos (θ t))).const_add (a t)).prodMk (((hs (sin (θ t))).const_add (b t)).prodMk
      (hasDerivAt_const s (h t)))) fun u v e => ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at e
  obtain ⟨e₁, e₂, e₃⟩ := e
  have hu : u = 0 := by
    rcases H with H | H
    · exact (mul_eq_zero.1 (by linarith)).resolve_right H
    · refine (mul_eq_zero.1 ?_).resolve_right H
      linear_combination sin (θ t) * e₁ - cos (θ t) * e₂ +
        u * ((s - 1 / 2) / 2 * θ') * sin_sq_add_cos_sq (θ t)
  subst hu
  refine ⟨rfl, ?_⟩
  linear_combination 2 * cos (θ t) * e₁ + 2 * sin (θ t) * e₂ - v * sin_sq_add_cos_sq (θ t)

/-- The height at the distance `z` from the bottom (`false`) or from the top (`true`). -/
def height (c : Bool) (z : ℝ) : ℝ := if c then 1 - z else z

/-- A height that is nearer than `1/4` to a level is not between `1/4` and `3/4`. -/
theorem height_notMem {c : Bool} {z : ℝ} (hz : z < 1 / 4) :
    height c z ∉ Icc (1 / 4 : ℝ) (3 / 4) := by
  rintro ⟨h₁, h₂⟩
  cases c
  · exact absurd h₁ (not_le.2 hz)
  · exact absurd (show 1 - z ≤ 3 / 4 from h₂) (by linarith)

/-- A height determines the level that is nearer to it than `1/4`. -/
theorem eq_of_height_eq {c c' : Bool} {z z' : ℝ} (hz : z < 1 / 4) (hz' : z' < 1 / 4)
    (h : height c z = height c' z') : c = c' := by
  cases c <;> cases c' <;> simp [height] at h ⊢ <;> linarith

variable (P : Bool → ℕ × Bool)

/-- The part of a half turn that the band from `P false` to `P true` has made at the time `t`: it
turns if it ends at the level from which it comes. -/
def turn (t : ℝ) : ℝ := if (P false).2 = (P true).2 then step t else 0

/-- The position of a band over the levels. -/
def shadow (t : ℝ) : ℝ :=
  (P false).1 + ((P true).1 - (P false).1) * ((1 - cos (π * step t)) / 2)

/-- The direction of the rulings of a band. -/
def angle (t : ℝ) : ℝ := π * ((if (P false).2 then 1 else 0) + turn P t)

/-- The height of a band. -/
def rise (t : ℝ) : ℝ := height (P false).2 (t + turn P t * (1 - 2 * t))

/-- The band from the place `P false` to the place `P true`, through the plane `y = y₀`. A place is
a slot of the bottom level (`false`) or of the top level (`true`). -/
def band (y₀ : ℝ) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  ruled (shadow P) (fun t => y₀ * bump t) (angle P) (rise P)

/-- A band turns smoothly. -/
theorem contDiff_turn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (turn P) := by
  unfold turn
  split_ifs
  exacts [contDiff_step, contDiff_const]

/-- A band is smooth. -/
theorem contDiff_band (y₀ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (band P y₀) := by
  refine contDiff_ruled ?_ (contDiff_const.mul contDiff_bump)
    (contDiff_const.mul (contDiff_const.add (contDiff_turn P))) ?_
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_const.sub
      (contDiff_cos.comp (contDiff_const.mul contDiff_step))).div_const 2))
  · have h := (contDiff_turn P).mul
      ((contDiff_const (c := (1 : ℝ))).sub (contDiff_const (c := (2 : ℝ)).mul contDiff_id))
    unfold rise height
    split_ifs
    exacts [contDiff_const.sub (contDiff_id.add h), contDiff_id.add h]

/-- Near an end the band stands over or under its place, and faces the front. -/
theorem near (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - (if e then 1 else 0)| < 1 / 4) :
    shadow P t = (P e).1 ∧ rise P t = height (P e).2 |t - (if e then 1 else 0)| ∧
      cos (angle P t) = (if (P e).2 == e then 1 else -1) ∧ sin (angle P t) = 0 := by
  rcases e with _ | _
  · rw [if_neg (by simp), sub_zero, abs_of_nonneg ht.1] at h ⊢
    have hs : step t = 0 := step_of_le (by linarith)
    rcases hc : (P false).2 <;> simp [shadow, rise, angle, turn, hs, hc]
  · rw [if_pos rfl, abs_of_nonpos (by linarith [ht.2])] at h ⊢
    have hs : step t = 1 := step_of_ge (by linarith)
    rcases hc : (P false).2 <;> rcases hd : (P true).2 <;>
      simp [shadow, rise, angle, turn, hs, hc, hd, height]
    · ring
    · have h₂ : π * (1 + 1) = 2 * π := by ring
      rw [h₂, cos_two_pi, sin_two_pi]
      exact ⟨by ring, rfl, rfl⟩

/-- Very near an end a band is straight. -/
theorem band_eq (y₀ : ℝ) (e : Bool) {t : I} (h : |(t : ℝ) - (if e then 1 else 0)| < 1 / 8) (s : I) :
    band P y₀ ((t : ℝ), (s : ℝ)) = ribbonEnd (P e).1 ((P e).2 == e)
      (height (P e).2 |(t : ℝ) - (if e then 1 else 0)|) s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := near P e t.2 (h.trans (by norm_num))
  have h₅ : bump t = 0 := by
    cases e
    · rw [if_neg Bool.false_ne_true, sub_zero] at h
      exact bump_of_le (abs_lt.1 h).2.le
    · rw [if_pos rfl] at h
      exact bump_of_ge (by linarith [(abs_lt.1 h).1])
  rw [band, ruled, ribbonEnd, h₁, h₂, h₃, h₄, h₅, mul_zero, mul_zero, add_zero]
  congr 1
  ring

/-- Away from its ends a band is near the plane `y = y₀`, and far from the levels. -/
theorem middle (y₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) (s : I) :
    |(band P y₀ (t, (s : ℝ))).2.1 - y₀| ≤ 1 / 4 ∧ rise P t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  constructor
  · have h₁ : |(s : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have h₂ := mul_le_mul h₁ (abs_sin_le_one (angle P t)) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₂
    rw [band, ruled, bump_of_mem ht, show y₀ * 1 + ((s : ℝ) - 1 / 2) / 2 * sin (angle P t) - y₀ =
      ((s : ℝ) - 1 / 2) * sin (angle P t) / 2 by ring, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  · have h : t + turn P t * (1 - 2 * t) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      have h₀ : 0 ≤ turn P t ∧ turn P t ≤ 1 := by
        unfold turn
        split_ifs
        exacts [⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ⟨le_rfl, zero_le_one⟩]
      constructor <;> nlinarith [ht.1, ht.2, h₀.1, h₀.2]
    unfold rise height
    split_ifs
    exacts [⟨by linarith [h.2], by linarith [h.1]⟩, h]

/-- Two different places of one level are at least at the distance `1`. -/
theorem one_le_abs_sub {P : Bool → ℕ × Bool} (hP : P false ≠ P true)
    (h : (P false).2 = (P true).2) : 1 ≤ |((P true).1 : ℝ) - (P false).1| := by
  have h' : ((P true).1 : ℤ) - (P false).1 ≠ 0 :=
    sub_ne_zero.2 fun e => hP (Prod.ext (Nat.cast_injective e).symm h)
  exact_mod_cast Int.one_le_abs h'

/-- A band between two different places is immersed. -/
theorem injective_fderiv_band {P : Bool → ℕ × Bool} (hP : P false ≠ P true) (y₀ t : ℝ) (s : I) :
    Function.Injective (fderiv ℝ (band P y₀) (t, (s : ℝ))) := by
  have hσ := hasDerivAt_step t
  obtain ⟨ρ, hρ⟩ : ∃ ρ, HasDerivAt (turn P) ρ t :=
    ⟨_, ((contDiff_turn P).differentiable (by simp) t).hasDerivAt⟩
  have hr := (((hasDerivAt_id t).add
    (hρ.mul (((hasDerivAt_id t).const_mul 2).const_sub 1))).const_mul
      (if (P false).2 then -1 else 1 : ℝ)).const_add (if (P false).2 then 1 else 0)
  have e : rise P = fun t => (if (P false).2 then 1 else 0) +
      (if (P false).2 then -1 else 1) * (t + turn P t * (1 - 2 * t)) := by
    funext t
    unfold rise height
    split_ifs <;> ring
  refine injective_fderiv_ruled ((contDiff_band P y₀).differentiable (by simp) _)
    (((((hσ.const_mul π).cos.const_sub 1).div_const 2).const_mul _).const_add _)
    ((contDiff_bump.differentiable (by simp) t).hasDerivAt.const_mul y₀)
    ((hρ.const_add _).const_mul π) (e ▸ hr) ?_
  have h₀ : (if (P false).2 then -1 else 1 : ℝ) ≠ 0 := by split_ifs <;> norm_num
  by_cases h : (P false).2 = (P true).2
  · have hT : turn P = step := funext fun t => if_pos h
    obtain rfl : ρ = deriv step t := by rw [← hT, hρ.deriv]
    have hn : 0 ≤ deriv step t := step_mono.deriv_nonneg
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · refine Or.inl (mul_ne_zero h₀ (ne_of_gt ?_))
      have := mul_nonneg hn (show 0 ≤ 1 - 2 * t by linarith)
      simp only [hT, id]
      linarith [step_lt_half ht]
    · have hh : step (1 / 2) = 1 / 2 := by
        have := step_one_sub (1 / 2)
        norm_num at this ⊢
        linarith
      have ha : cos (angle P (1 / 2)) = 0 ∧ |sin (angle P (1 / 2))| = 1 := by
        unfold angle
        rw [hT, hh]
        split_ifs
        · rw [show π * (1 + 1 / 2) = π / 2 + π by ring, cos_add_pi, sin_add_pi]
          simp
        · rw [zero_add, mul_one_div]
          simp
      right
      rw [ha.1, hh, deriv_step_half, mul_one_div, sin_pi_div_two]
      intro h₁
      have h₂ : (((P true).1 : ℝ) - (P false).1) * sin (angle P (1 / 2)) = (s : ℝ) - 1 / 2 := by
        refine mul_left_cancel₀ (mul_ne_zero three_ne_zero pi_ne_zero) ?_
        linear_combination h₁
      have h₃ := one_le_abs_sub hP h
      rw [← mul_one |_|, ← ha.2, ← abs_mul, h₂, le_abs] at h₃
      rcases h₃ with h₃ | h₃ <;> linarith [s.2.1, s.2.2]
    · refine Or.inl (mul_ne_zero h₀ (ne_of_lt ?_))
      have := mul_nonneg hn (show 0 ≤ 2 * t - 1 by linarith)
      have h₁ := step_lt_half (t := 1 - t) (by linarith)
      rw [step_one_sub] at h₁
      simp only [hT, id]
      linarith
  · have hT : turn P = fun _ => 0 := funext fun t => if_neg h
    obtain rfl : ρ = 0 := by rw [← hρ.deriv, hT, deriv_const]
    exact Or.inl (mul_ne_zero h₀ (by simp [hT]))

/-- A band between two different places does not meet itself. -/
theorem injective_band {P : Bool → ℕ × Bool} (hP : P false ≠ P true) (y₀ : ℝ) {t s t' s' : I}
    (e : band P y₀ ((t : ℝ), (s : ℝ)) = band P y₀ ((t' : ℝ), (s' : ℝ))) : t = t' ∧ s = s' := by
  obtain ⟨e₁, e₂, e₃⟩ : shadow P t + ((s : ℝ) - 1 / 2) / 2 * cos (angle P t) =
      shadow P t' + ((s' : ℝ) - 1 / 2) / 2 * cos (angle P t') ∧
      y₀ * bump t + ((s : ℝ) - 1 / 2) / 2 * sin (angle P t) =
        y₀ * bump t' + ((s' : ℝ) - 1 / 2) / 2 * sin (angle P t') ∧ rise P t = rise P t' := by
    simpa only [band, ruled, Prod.mk.injEq] using e
  have h₁ : (t : ℝ) + turn P t * (1 - 2 * t) = t' + turn P t' * (1 - 2 * t') := by
    unfold rise height at e₃
    split_ifs at e₃ <;> linarith
  have ht : (t : ℝ) = t' := by
    by_cases h : (P false).2 = (P true).2
    · have hT : turn P = step := funext fun t => if_pos h
      rw [hT] at h₁
      refine (eq_or_eq_of_depth_eq h₁).elim id fun h₂ => ?_
      obtain ⟨hc, hc'⟩ : cos (angle P t') = (if (P false).2 then -1 else 1) * cos (π * step t') ∧
          cos (angle P t) = -((if (P false).2 then -1 else 1) * cos (π * step t')) := by
        unfold angle
        rw [hT, h₂, step_one_sub]
        split_ifs
        · rw [show π * (1 + step t') = π * step t' + π by ring,
            show π * (1 + (1 - step t')) = -(π * step t') + 2 * π by ring, cos_add_pi,
            cos_add_two_pi, cos_neg]
          exact ⟨by ring, by ring⟩
        · rw [zero_add, zero_add, mul_sub, mul_one, cos_pi_sub]
          exact ⟨by ring, by ring⟩
      have h₃ : cos (π * step t) = -cos (π * step t') := by
        rw [h₂, step_one_sub, mul_sub, mul_one, cos_pi_sub]
      rw [hc, hc', shadow, shadow, h₃] at e₁
      have h₄ : cos (π * step t') = 0 := by
        by_contra hC
        have h₅ : ((P true).1 : ℝ) - (P false).1 =
            (if (P false).2 then -1 else 1) * (((s : ℝ) + s' - 1) / 2) := by
          refine mul_right_cancel₀ hC ?_
          linear_combination e₁
        have h₆ := one_le_abs_sub hP h
        rw [h₅, le_abs] at h₆
        split_ifs at h₆ <;> rcases h₆ with h₆ | h₆ <;>
          linarith [s.2.1, s.2.2, s'.2.1, s'.2.2]
      have hp {u : ℝ} (hu : u < 1 / 2) : cos (π * step u) ≠ 0 := by
        have h₅ : 0 ≤ π * step u := mul_nonneg pi_pos.le (smoothTransition.nonneg _)
        have h₆ := mul_lt_mul_of_pos_left (step_lt_half hu) pi_pos
        exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
      rcases lt_trichotomy (t' : ℝ) (1 / 2) with h₅ | h₅ | h₅
      · exact absurd h₄ (hp h₅)
      · linarith
      · exact absurd (by rw [h₃, h₄, neg_zero]) (hp (u := t) (by linarith))
    · have hT : turn P = fun _ => 0 := funext fun t => if_neg h
      simpa [hT] using h₁
  obtain rfl := Subtype.ext ht
  refine ⟨rfl, Subtype.ext ?_⟩
  linear_combination 2 * cos (angle P t) * e₁ + 2 * sin (angle P t) * e₂ -
    ((s : ℝ) - s') * sin_sq_add_cos_sq (angle P t)

/-- The place of an end. -/
def place {m m' : ℕ} : Fin m ⊕ Fin m' → ℕ × Bool :=
  Sum.elim (fun k => (k, false)) fun k => (k, true)

/-- Different ends have different places. -/
theorem place_injective {m m' : ℕ} : Function.Injective (place (m := m) (m' := m')) := by
  rintro (k | k) (l | l) h <;> simp [place, Fin.ext_iff] at h ⊢ <;> exact h

/-- **Every matching of the ends of two words is that of a ribbon tangle.** -/
theorem exists_of_slot {Lab : Type w} {n : ℕ} {source target : List (Lab × Bool)}
    (label : Fin n → Lab) (slot : Fin n × Bool ≃ Fin source.length ⊕ Fin target.length)
    (slot_label : ∀ (b : Fin n) (e : Bool), match slot (b, e) with
      | .inl k => source[k] = (label b, !e)
      | .inr k => target[k] = (label b, e)) :
    ∃ K : RibbonTangle Lab, K.source = source ∧ K.target = target := by
  let P (b : Fin n) (e : Bool) : ℕ × Bool := place (slot (b, e))
  have hP {b b' : Fin n} {e e' : Bool} (h : P b e = P b' e') : b = b' ∧ e = e' :=
    Prod.ext_iff.1 (slot.injective (place_injective h))
  have hP' (b : Fin n) : P b false ≠ P b true := fun h => Bool.false_ne_true (hP h).2
  have cases (t : I) : (∃ e : Bool, |(t : ℝ) - (if e then 1 else 0)| < 1 / 4) ∨
      (t : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    rcases lt_or_ge (t : ℝ) (1 / 4) with h | h
    · exact Or.inl ⟨false, by rw [if_neg (by simp), sub_zero, abs_of_nonneg t.2.1]; exact h⟩
    rcases le_or_gt (t : ℝ) (3 / 4) with h' | h'
    · exact Or.inr ⟨h, h'⟩
    · refine Or.inl ⟨true, ?_⟩
      rw [if_pos rfl, abs_of_nonpos (by linarith [t.2.2])]
      linarith
  refine ⟨RibbonTangle.ofBands source target (fun b => band (P b) b)
    (fun b => contDiff_band (P b) b) (fun b t s => injective_fderiv_band (hP' b) b t s) ?_ label
    slot slot_label ?_ ?_, rfl, rfl⟩
  · intro b b' t s t' s' h
    suffices hb : b = b' by
      subst hb
      exact ⟨rfl, injective_band (hP' b) b h⟩
    have hx : shadow (P b) t + ((s : ℝ) - 1 / 2) / 2 * cos (angle (P b) t) =
        shadow (P b') t' + ((s' : ℝ) - 1 / 2) / 2 * cos (angle (P b') t') :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
    have hz : rise (P b) t = rise (P b') t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    rcases cases t with ⟨e, he⟩ | ht <;> rcases cases t' with ⟨e', he'⟩ | ht'
    · obtain ⟨h₁, h₂, h₃, -⟩ := near (P b) e t.2 he
      obtain ⟨h₁', h₂', h₃', -⟩ := near (P b') e' t'.2 he'
      rw [h₁, h₃, h₁', h₃'] at hx
      rw [h₂, h₂'] at hz
      refine (hP (Prod.ext ?_ ?_ : P b e = P b' e')).1
      · have h₄ : ((P b e).1 : ℝ) < (P b' e').1 + 1 ∧ ((P b' e').1 : ℝ) < (P b e).1 + 1 := by
          constructor <;> split_ifs at hx <;> linarith [s.2.1, s.2.2, s'.2.1, s'.2.2]
        exact le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h₄.1))
          (Nat.lt_succ_iff.1 (by exact_mod_cast h₄.2))
      · exact eq_of_height_eq he he' hz
    · exact absurd (hz ▸ (middle (P b') b' ht' s').2) ((near (P b) e t.2 he).2.1 ▸ height_notMem he)
    · exact absurd (hz ▸ (middle (P b) b ht s).2)
        ((near (P b') e' t'.2 he').2.1 ▸ height_notMem he')
    · have h₁ := abs_le.1 (middle (P b) b ht s).1
      have h₂ := abs_le.1 (middle (P b') b' ht' s').1
      rw [h] at h₁
      have h₄ : ((b : ℕ) : ℝ) < (b' : ℕ) + 1 ∧ ((b' : ℕ) : ℝ) < (b : ℕ) + 1 :=
        ⟨by linarith [h₁.1, h₁.2, h₂.1, h₂.2], by linarith [h₁.1, h₁.2, h₂.1, h₂.2]⟩
      exact Fin.ext (le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h₄.1))
        (Nat.lt_succ_iff.1 (by exact_mod_cast h₄.2)))
  · intro b e t s ht
    have h := band_eq (P b) b e ht s
    rcases hk : slot (b, e) with k | k <;> simpa [P, hk, place, height] using h
  · intro b t s h h'
    change rise (P b) t ∈ _
    rcases cases t with ⟨e, he⟩ | ht
    · have h₁ : 1 / 8 ≤ |(t : ℝ) - (if e then 1 else 0)| := by
        split_ifs
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      rw [(near (P b) e t.2 he).2.1]
      cases (P b e).2
      · exact ⟨h₁, he.le.trans (by norm_num)⟩
      · exact ⟨le_sub_comm.1 (he.le.trans (by norm_num)), sub_le_comm.1 (le_trans (by norm_num) h₁)⟩
    · have h₁ := (middle (P b) b ht s).2
      exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

/-- The number of ends of a word that point upwards less that of those that point downwards. -/
def degree (v : List (Unit × Bool)) : ℤ := (v.map fun x => if x.2 then 1 else -1).sum

/-- A band begins at the upward ends of the bottom and at the downward ends of the top. -/
def IsStart {v w : List (Unit × Bool)} : Fin v.length ⊕ Fin w.length → Bool :=
  Sum.elim (fun k => v[k].2) fun k => !w[k].2

/-- The ends at which bands begin, less those at which bands stop, are the degree of the bottom less
that of the top. -/
theorem sum_isStart (v w : List (Unit × Bool)) :
    ∑ x, (if IsStart (v := v) (w := w) x then 1 else -1 : ℤ) = degree v - degree w := by
  have h (k : Fin w.length) : (if !w[k].2 then 1 else -1 : ℤ) = -(if w[k].2 then 1 else -1) := by
    cases w[k].2 <;> rfl
  rw [Fintype.sum_sum_type, degree, degree, sub_eq_add_neg, ← Fin.sum_univ_fun_getElem,
    ← Fin.sum_univ_fun_getElem, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => h k)

/-- **Two words over one colour are the ends of a ribbon tangle if and only if their degrees
agree.** -/
theorem exists_tangle_iff {v w : List (Unit × Bool)} :
    (∃ K : RibbonTangle Unit, K.source = v ∧ K.target = w) ↔ degree v = degree w := by
  rw [← sub_eq_zero, ← sum_isStart]
  constructor
  · rintro ⟨K, rfl, rfl⟩
    have h (b : Fin K.bands) (e : Bool) : IsStart (K.slot (b, e)) = !e := by
      have h := K.slot_spec b e
      rcases hk : K.slot (b, e) with k | k <;> rw [hk] at h
      · exact congrArg Prod.snd h.1
      · exact congrArg (fun x => !x.2) h.1
    rw [← K.slot.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b _ => by simp [h]
  · intro h
    have hc : Fintype.card {x // IsStart (v := v) (w := w) x = true} =
        Fintype.card {x // ¬IsStart (v := v) (w := w) x = true} := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [nsmul_eq_mul] at h
      omega
    let slot : Fin _ × Bool ≃ Fin v.length ⊕ Fin w.length :=
      (Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans ((Equiv.sumCongr
        (Fintype.equivFin _).symm (Fintype.equivFinOfCardEq hc.symm).symm).trans
          (Equiv.sumCompl fun x => IsStart (v := v) (w := w) x = true)))
    refine exists_of_slot (fun _ => ()) slot fun b e => ?_
    have h₁ : IsStart (slot (b, e)) = !e := by
      cases e
      · exact ((Fintype.equivFin {x // IsStart (v := v) (w := w) x = true}).symm b).2
      · exact Bool.eq_false_of_not_eq_true ((Fintype.equivFinOfCardEq hc.symm).symm b).2
    rcases hk : slot (b, e) with k | k <;> rw [hk] at h₁
    · exact Prod.ext rfl h₁
    · exact Prod.ext rfl (Bool.not_inj h₁)

end ComparisonTheorems.RibbonTangleFunctor.Matching

end
