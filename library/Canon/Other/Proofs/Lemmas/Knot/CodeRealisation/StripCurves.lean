import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# Plane curves in horizontal strips

The pieces from which the drawing of a code is put together: a slide from one place of a line to a
place of the next one, an arch over two places, the four legs of a crossing that rise to the line
above it, and the join of two pieces into one. Near its two ends every piece is affine, so that
joins are smooth.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Canon.CodeRealisation

/-- The smooth step from `0` to `1` on the middle half of the unit interval. -/
def ramp (t : ℝ) : ℝ := smoothTransition (2 * t - 1 / 2)

/-- The step is zero up to a quarter. -/
theorem ramp_of_le {t : ℝ} (h : t ≤ 1 / 4) : ramp t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The step is one from three quarters on. -/
theorem ramp_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : ramp t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The step is not negative. -/
theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := smoothTransition.nonneg _

/-- The step is at most one. -/
theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := smoothTransition.le_one _

/-- The step increases. -/
theorem monotone_ramp : Monotone ramp := fun s t h => by
  rcases le_or_gt (2 * t - 1 / 2) 0 with h₁ | h₁
  · rw [show ramp s = 0 from smoothTransition.zero_of_nonpos (by linarith)]
    exact ramp_nonneg t
  rcases le_or_gt 1 (2 * s - 1 / 2) with h₂ | h₂
  · rw [show ramp t = 1 from smoothTransition.one_of_one_le (by linarith)]
    exact ramp_le_one s
  rcases le_or_gt (2 * s - 1 / 2) 0 with h₃ | h₃
  · rw [show ramp s = 0 from smoothTransition.zero_of_nonpos h₃]
    exact ramp_nonneg t
  rcases le_or_gt 1 (2 * t - 1 / 2) with h₄ | h₄
  · rw [show ramp t = 1 from smoothTransition.one_of_one_le h₄]
    exact ramp_le_one s
  exact smoothTransition_strictMonoOn.monotoneOn ⟨h₃.le, by linarith⟩ ⟨h₁.le, h₄.le⟩ (by linarith)

/-- The step is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step is differentiable. -/
theorem differentiableAt_ramp (t : ℝ) : DifferentiableAt ℝ ramp t :=
  (contDiff_ramp.differentiable (by simp)).differentiableAt

/-- The velocity of the step. -/
theorem deriv_ramp (t : ℝ) : deriv ramp t = 2 * deriv smoothTransition (2 * t - 1 / 2) := by
  have h : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2 : ℝ)
  have hs : HasDerivAt smoothTransition (deriv smoothTransition (2 * t - 1 / 2)) (2 * t - 1 / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hc : HasDerivAt ramp _ t := hs.comp t h
  rw [hc.deriv, mul_comm]

/-- The height of an arch: up from `h`, and down to it again. -/
def archHeight (h t : ℝ) : ℝ := h + (t * (1 - ramp t) + (1 - t) * ramp t)

/-- A slide from the place `a` of the line at height `h` to the place `b` of the next line. -/
def slide (a b h t : ℝ) : ℝ × ℝ := (a + (b - a) * ramp t, h + t)

/-- An arch over the places `a` and `b` of the line at height `h`. -/
def arch (a b h t : ℝ) : ℝ × ℝ := (a + (b - a) * ramp t, archHeight h t)

/-- Slides are smooth. -/
theorem contDiff_slide (a b h : ℝ) : ContDiff ℝ ∞ (slide a b h) :=
  (contDiff_const.add (contDiff_const.mul contDiff_ramp)).prodMk (contDiff_const.add contDiff_id)

/-- Arches are smooth. -/
theorem contDiff_arch (a b h : ℝ) : ContDiff ℝ ∞ (arch a b h) :=
  (contDiff_const.add (contDiff_const.mul contDiff_ramp)).prodMk (contDiff_const.add
    ((contDiff_id.mul (contDiff_const.sub contDiff_ramp)).add
      ((contDiff_const.sub contDiff_id).mul contDiff_ramp)))

/-- A slide is immersed. -/
theorem deriv_slide_ne_zero (a b h t : ℝ) : deriv (slide a b h) t ≠ 0 := by
  have h₁ : HasDerivAt (fun s => a + (b - a) * ramp s) ((b - a) * deriv ramp t) t :=
    ((differentiableAt_ramp t).hasDerivAt.const_mul (b - a)).const_add a
  have h₂ : HasDerivAt (fun s : ℝ => h + s) 1 t := (hasDerivAt_id t).const_add h
  rw [show slide a b h = fun s => (a + (b - a) * ramp s, h + s) from rfl, (h₁.prodMk h₂).deriv]
  exact fun e => one_ne_zero (congrArg Prod.snd e)

/-- A slide starts upright. -/
theorem slide_eventually_zero (a b h : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), slide a b h t = (a, h + t) := by
  filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  simp [slide, ramp_of_le ht]

/-- A slide ends upright. -/
theorem slide_eventually_one (a b h : ℝ) :
    ∀ᶠ t in 𝓝 (1 : ℝ), slide a b h t = (b, h + 1 + (t - 1)) := by
  filter_upwards [eventually_ge_nhds (show (3 : ℝ) / 4 < 1 by norm_num)] with t ht
  simp [slide, ramp_of_ge ht]

/-- Slides that keep the order of the places do not meet. -/
theorem slide_injective {a b a' b' h s t : ℝ} (ha : a < a') (hb : b < b') :
    slide a b h s ≠ slide a' b' h t := by
  intro e
  obtain rfl : s = t := by simpa [slide] using congrArg Prod.snd e
  have e₁ : a + (b - a) * ramp s = a' + (b' - a') * ramp s := congrArg Prod.fst e
  nlinarith [ramp_nonneg s, ramp_le_one s, mul_nonneg (sub_nonneg.2 ha.le) (sub_nonneg.2
    (ramp_le_one s)), mul_nonneg (sub_nonneg.2 hb.le) (ramp_nonneg s)]

/-- An arch over two different places is immersed. -/
theorem deriv_arch_ne_zero {a b : ℝ} (hab : a ≠ b) (h t : ℝ) : deriv (arch a b h) t ≠ 0 := by
  have hr := (differentiableAt_ramp t).hasDerivAt
  have h₁ : HasDerivAt (fun s => a + (b - a) * ramp s) ((b - a) * deriv ramp t) t :=
    (hr.const_mul (b - a)).const_add a
  have h₂ : HasDerivAt (archHeight h)
      ((1 * (1 - ramp t) + t * (-deriv ramp t)) + ((-1) * ramp t + (1 - t) * deriv ramp t)) t :=
    ((((hasDerivAt_id t).mul (hr.const_sub 1)).add
      (((hasDerivAt_id t).const_sub 1).mul hr))).const_add h
  rw [show arch a b h = fun s => (a + (b - a) * ramp s, archHeight h s) from rfl,
    (h₁.prodMk h₂).deriv]
  intro e
  simp only [Prod.mk_eq_zero, mul_eq_zero, sub_eq_zero, hab.symm, false_or] at e
  obtain ⟨e₁, e₂⟩ := e
  rw [e₁] at e₂
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [ramp_of_le ht] at e₂; norm_num at e₂
  rcases le_or_gt (3 / 4) t with ht' | ht'
  · rw [ramp_of_ge ht'] at e₂; norm_num at e₂
  rw [deriv_ramp] at e₁
  linarith [deriv_smoothTransition_pos (show 0 < 2 * t - 1 / 2 by linarith)
    (show 2 * t - 1 / 2 < 1 by linarith)]

/-- An arch starts upright. -/
theorem arch_eventually_zero (a b h : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), arch a b h t = (a, h + t) := by
  filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  simp [arch, archHeight, ramp_of_le ht]

/-- An arch ends pointing down. -/
theorem arch_eventually_one (a b h : ℝ) :
    ∀ᶠ t in 𝓝 (1 : ℝ), arch a b h t = (b, h + (1 - t)) := by
  filter_upwards [eventually_ge_nhds (show (3 : ℝ) / 4 < 1 by norm_num)] with t ht
  simp [arch, archHeight, ramp_of_ge ht]

/-- An arch stays between its places and in its strip. -/
theorem arch_mem_strip {a b : ℝ} (hab : a ≤ b) (h : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arch a b h t).1 ∈ Icc a b ∧ (arch a b h t).2 ∈ Ioo h (h + 1) := by
  have h₀ := ramp_nonneg t
  have h₁ := ramp_le_one t
  simp only [arch, archHeight, mem_Icc, mem_Ioo]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · rcases eq_or_lt_of_le h₁ with e | e
    · rw [e]; linarith [ht.2]
    · nlinarith [mul_pos ht.1 (sub_pos.2 e), mul_nonneg (sub_pos.2 ht.2).le h₀]
  · rcases eq_or_lt_of_le h₁ with e | e
    · rw [e]; linarith [ht.1]
    · nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 e), mul_nonneg ht.1.le h₀]

/-- An arch over two different places is simple. -/
theorem arch_injOn {a b : ℝ} (hab : a ≠ b) (h : ℝ) : InjOn (arch a b h) (Icc 0 1) := by
  intro s _ t _ e
  have er : ramp s = ramp t := by
    have := congrArg Prod.fst e
    simp only [arch, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero, hab.symm, or_false] at this
    exact this
  have e₂ : archHeight h s = archHeight h t := congrArg Prod.snd e
  simp only [archHeight, er] at e₂
  by_contra hne
  have : (s - t) * (1 - 2 * ramp t) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact hne (sub_eq_zero.1 h')
  have hhalf : ∀ u : ℝ, ramp u = 1 / 2 → u = 1 / 2 := by
    intro u hu
    rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
    · linarith [smoothTransition_lt_half (show 2 * u - 1 / 2 < 1 / 2 by linarith),
        show ramp u = smoothTransition (2 * u - 1 / 2) from rfl]
    · rfl
    · rcases le_or_gt (3 / 4) u with h34 | h34
      · rw [ramp_of_ge h34] at hu; norm_num at hu
      have h₂ := smoothTransition_strictMonoOn
        (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
        (show 2 * u - 1 / 2 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)
        (show (1 / 2 : ℝ) < 2 * u - 1 / 2 by linarith)
      rw [smoothTransition_half] at h₂
      linarith [show ramp u = smoothTransition (2 * u - 1 / 2) from rfl]
  exact hne ((hhalf s (by linarith)).trans (hhalf t (by linarith)).symm)

/-- The parameter of a join: twice as long, with unit speed at both ends. -/
def stretch (t : ℝ) : ℝ := t + ramp t

/-- Two pieces run one after the other. -/
def joined (f g : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if stretch t ≤ 1 then f (stretch t) else g (stretch t - 1)

/-- The change of speed increases strictly. -/
theorem strictMono_stretch : StrictMono stretch := fun _ _ h =>
  add_lt_add_of_lt_of_le h (monotone_ramp h.le)

@[simp] theorem stretch_zero : stretch 0 = 0 := by simp [stretch, ramp_of_le]

@[simp] theorem stretch_one : stretch 1 = 2 := by
  simp [stretch, ramp_of_ge (show (3 : ℝ) / 4 ≤ 1 by norm_num)]; norm_num

/-- The change of speed is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ stretch := contDiff_id.add contDiff_ramp

/-- The change of speed has positive derivative. -/
theorem deriv_stretch_pos (t : ℝ) : 0 < deriv stretch t := by
  have h : HasDerivAt stretch (1 + deriv ramp t) t :=
    (hasDerivAt_id t).add (differentiableAt_ramp t).hasDerivAt
  rw [h.deriv]
  linarith [monotone_ramp.deriv_nonneg (x := t)]

/-- The step turned round is the step. -/
theorem ramp_one_sub (t : ℝ) : ramp (1 - t) = 1 - ramp t := by
  have h := smoothTransition.pos_denom (2 * t - 1 / 2)
  simp only [ramp, smoothTransition]
  rw [show 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) by ring, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - (2 * t - 1 / 2))), ← add_div, add_comm, div_self h.ne']

/-- The change of speed turned round. -/
theorem stretch_one_sub (t : ℝ) : stretch (1 - t) = 2 - stretch t := by
  rw [stretch, stretch, ramp_one_sub]
  ring

/-- The middle goes to one. -/
theorem stretch_half : stretch (1 / 2) = 1 := by
  have h := stretch_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- The change of speed does not go back. -/
theorem le_stretch (t : ℝ) : t ≤ stretch t := le_add_of_nonneg_right (ramp_nonneg t)

/-- On the first quarter the change of speed does nothing, so steps there are kept. -/
theorem ramp_four_stretch (t : ℝ) : ramp (4 * stretch t) = ramp (4 * t) := by
  rcases le_or_gt t (1 / 4) with h | h
  · rw [stretch, ramp_of_le h, add_zero]
  · have := le_stretch t
    rw [ramp_of_ge (by linarith), ramp_of_ge (by linarith)]

variable {f g : ℝ → ℝ × ℝ}

/-- Near a point of the parameter a join is one of its pieces. -/
theorem joined_eventuallyEq (hfg : ∀ᶠ u in 𝓝 (1 : ℝ), f u = g (u - 1)) (t : ℝ) :
    (stretch t ≤ 1 ∧ joined f g =ᶠ[𝓝 t] f ∘ stretch) ∨
      (1 < stretch t ∧ joined f g =ᶠ[𝓝 t] fun s => g (stretch s - 1)) := by
  have hc := contDiff_stretch.continuous.continuousAt (x := t)
  rcases lt_trichotomy (stretch t) 1 with h | h | h
  · refine Or.inl ⟨h.le, ?_⟩
    filter_upwards [hc.eventually (eventually_le_nhds h)] with s hs
    simp [joined, hs]
  · refine Or.inl ⟨h.le, ?_⟩
    have hfg' : ∀ᶠ u in 𝓝 (stretch t), f u = g (u - 1) := by rw [h]; exact hfg
    filter_upwards [hc.eventually hfg'] with s hs
    by_cases hs' : stretch s ≤ 1
    · simp [joined, hs']
    · simp [joined, hs', hs]
  · refine Or.inr ⟨h, ?_⟩
    filter_upwards [hc.eventually (eventually_gt_nhds h)] with s hs
    simp [joined, not_le.2 hs]

/-- Two pieces that fit join smoothly. -/
theorem contDiff_joined (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᶠ u in 𝓝 (1 : ℝ), f u = g (u - 1)) : ContDiff ℝ ∞ (joined f g) :=
  contDiff_iff_contDiffAt.2 fun t => by
    rcases joined_eventuallyEq hfg t with ⟨-, h⟩ | ⟨-, h⟩
    · exact (hf.comp contDiff_stretch).contDiffAt.congr_of_eventuallyEq h
    · exact ((hg.comp (contDiff_stretch.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq h

/-- Immersed pieces that fit join to an immersed one. -/
theorem deriv_joined_ne_zero (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᶠ u in 𝓝 (1 : ℝ), f u = g (u - 1))
    (hf' : ∀ u ∈ Icc (0 : ℝ) 1, deriv f u ≠ 0) (hg' : ∀ u ∈ Icc (0 : ℝ) 1, deriv g u ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv (joined f g) t ≠ 0 := by
  have hs := ((contDiff_stretch.differentiable (by simp)) t).hasDerivAt
  have hne := (deriv_stretch_pos t).ne'
  have h0 : 0 ≤ stretch t := stretch_zero ▸ strictMono_stretch.monotone ht.1
  have h2 : stretch t ≤ 2 := stretch_one ▸ strictMono_stretch.monotone ht.2
  rcases joined_eventuallyEq hfg t with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e.deriv_eq]
  · rw [(((hf.differentiable (by simp)) _).hasDerivAt.scomp t hs).deriv]
    exact smul_ne_zero hne (hf' _ ⟨h0, h⟩)
  · have hd : HasDerivAt (fun s => g (stretch s - 1))
        (deriv stretch t • deriv g (stretch t - 1)) t :=
      ((hg.differentiable (by simp)) _).hasDerivAt.scomp t (hs.sub_const 1)
    rw [hd.deriv]
    exact smul_ne_zero hne (hg' _ ⟨by linarith, by linarith⟩)

/-- Near its start a join is its first piece. -/
theorem joined_eventually_zero : joined f g =ᶠ[𝓝 (0 : ℝ)] f := by
  filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  have : stretch t = t := by simp [stretch, ramp_of_le ht]
  simp [joined, this, show t ≤ 1 by linarith]

/-- Near its end a join is its second piece. -/
theorem joined_eventually_one : joined f g =ᶠ[𝓝 (1 : ℝ)] g := by
  filter_upwards [eventually_ge_nhds (show (3 : ℝ) / 4 < 1 by norm_num)] with t ht
  have : stretch t = t + 1 := by simp [stretch, ramp_of_ge ht]
  simp [joined, this, not_le.2 (show (1 : ℝ) < t + 1 by linarith)]

/-- A value of a join at a positive parameter is a value of one of the pieces. -/
theorem joined_cases {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∃ u ∈ Ioc (0 : ℝ) 1, stretch t = u ∧ joined f g t = f u ∧ t < 1) ∨
      (∃ v ∈ Ioc (0 : ℝ) 1, stretch t = v + 1 ∧ joined f g t = g v ∧ (t < 1 → v < 1)) := by
  have h0 : 0 < stretch t := stretch_zero ▸ strictMono_stretch ht.1
  have h2 : stretch t ≤ 2 := stretch_one ▸ strictMono_stretch.monotone ht.2
  by_cases h : stretch t ≤ 1
  · refine Or.inl ⟨_, ⟨h0, h⟩, rfl, by simp [joined, h], lt_of_le_of_ne ht.2 ?_⟩
    rintro rfl
    norm_num at h
  · refine Or.inr ⟨_, ⟨by linarith, by linarith⟩, (sub_add_cancel _ _).symm, by simp [joined, h],
      fun h' => ?_⟩
    have := strictMono_stretch h'
    rw [stretch_one] at this
    linarith

/-- A join starts where its first piece does. -/
theorem joined_zero : joined f g 0 = f 0 := by simp [joined]

/-- A join ends where its second piece does. -/
theorem joined_one : joined f g 1 = g 1 := by simp [joined]; norm_num

/-- The side of a leg: `-1` to the left, `1` to the right. -/
def legSide (i : Fin 4) : ℝ := ![-1, 1, 1, -1] i

/-- Whether a leg leaves downwards (`-1`) or upwards (`1`). -/
def legRise (i : Fin 4) : ℝ := ![-1, -1, 1, 1] i

/-- How far from its crossing a leg reaches the line above. -/
def legWidth (i : Fin 4) : ℝ := ![3, 3, 1 / 4, 1 / 4] i

/-- The four directions at a crossing, anticlockwise from the lower left. -/
def cornerVector (i : Fin 4) : ℝ × ℝ := (legSide i / 4, legRise i / 4)

/-- The step of a leg, on the third quarter of the unit interval. -/
def legRamp (t : ℝ) : ℝ := ramp (2 * t - 3 / 4)

/-- The distance of a leg from the vertical through its crossing. -/
def legOffset (i : Fin 4) (t : ℝ) : ℝ := (1 - legRamp t) * (t / 4) + legRamp t * legWidth i

/-- The height of a leg over its crossing. -/
def legHeight (i : Fin 4) (t : ℝ) : ℝ :=
  (1 - legRamp t) * (legRise i * (t / 4)) + legRamp t * (t - 1 / 2)

/-- The leg `i` from the crossing at `p` up to the line half a unit above it. -/
def leg (p : ℝ × ℝ) (i : Fin 4) (t : ℝ) : ℝ × ℝ :=
  (p.1 + legSide i * legOffset i t, p.2 + legHeight i t)

/-- The step of a leg is zero at its start. -/
theorem legRamp_of_le {t : ℝ} (h : t ≤ 1 / 2) : legRamp t = 0 := ramp_of_le (by linarith)

/-- The step of a leg is one at its end. -/
theorem legRamp_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : legRamp t = 1 := ramp_of_ge (by linarith)

/-- The step of a leg is smooth. -/
theorem contDiff_legRamp : ContDiff ℝ ∞ legRamp :=
  contDiff_ramp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Legs are smooth. -/
theorem contDiff_leg (p : ℝ × ℝ) (i : Fin 4) : ContDiff ℝ ∞ (leg p i) :=
  (contDiff_const.add (contDiff_const.mul (((contDiff_const.sub contDiff_legRamp).mul
    (contDiff_id.div_const _)).add (contDiff_legRamp.mul contDiff_const)))).prodMk
  (contDiff_const.add (((contDiff_const.sub contDiff_legRamp).mul
    (contDiff_const.mul (contDiff_id.div_const _))).add
      (contDiff_legRamp.mul (contDiff_id.sub contDiff_const))))

/-- A leg leaves straight in the direction of its corner. -/
theorem leg_eventually_zero (p : ℝ × ℝ) (i : Fin 4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), leg p i t = p + t • cornerVector i := by
  filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  ext <;> (simp [leg, legOffset, legHeight, cornerVector, legRamp_of_le ht]; ring)

/-- A leg ends upright on the line above. -/
theorem leg_eventually_one (p : ℝ × ℝ) (i : Fin 4) :
    ∀ᶠ t in 𝓝 (1 : ℝ), leg p i t = (p.1 + legSide i * legWidth i, p.2 + 1 / 2 + (t - 1)) := by
  filter_upwards [eventually_ge_nhds (show (3 : ℝ) / 4 < 1 by norm_num)] with t ht
  ext <;> simp [leg, legOffset, legHeight, legRamp_of_ge ht]; ring

/-- Legs are at least a quarter wide. -/
theorem quarter_le_legWidth (i : Fin 4) : 1 / 4 ≤ legWidth i := by
  fin_cases i <;> norm_num [legWidth]

/-- The step of a leg is between zero and one. -/
theorem legRamp_mem (t : ℝ) : legRamp t ∈ Icc (0 : ℝ) 1 := ⟨ramp_nonneg _, ramp_le_one _⟩

/-- A leg is immersed. -/
theorem deriv_leg_ne_zero (p : ℝ × ℝ) (i : Fin 4) {t : ℝ} (ht : t ≤ 1) :
    deriv (leg p i) t ≠ 0 := by
  have hr := ((contDiff_legRamp.differentiable (by simp)) t).hasDerivAt
  have hr₀ : 0 ≤ deriv legRamp t := by
    refine Monotone.deriv_nonneg fun s s' h => monotone_ramp ?_
    linarith
  have h₁ : HasDerivAt (legOffset i) (-deriv legRamp t * (t / 4) + (1 - legRamp t) * (1 / 4) +
      deriv legRamp t * legWidth i) t :=
    ((hr.const_sub 1).mul ((hasDerivAt_id t).div_const 4)).add (hr.mul_const _)
  have h₂ : HasDerivAt (legHeight i) (-deriv legRamp t * (legRise i * (t / 4)) +
      (1 - legRamp t) * (legRise i * (1 / 4)) +
      (deriv legRamp t * (t - 1 / 2) + legRamp t * 1)) t :=
    ((hr.const_sub 1).mul (((hasDerivAt_id t).div_const 4).const_mul (legRise i))).add
      (hr.mul ((hasDerivAt_id t).sub_const (1 / 2)))
  have hd : HasDerivAt (leg p i) _ t := ((h₁.const_mul (legSide i)).const_add p.1).prodMk
    (h₂.const_add p.2)
  rw [hd.deriv]
  intro e
  rw [Prod.mk_eq_zero] at e
  obtain ⟨e₁, e₂⟩ := e
  have hside : legSide i ≠ 0 := by fin_cases i <;> norm_num [legSide]
  replace e₁ := (mul_eq_zero.1 e₁).resolve_left hside
  obtain ⟨hρ₀, hρ₁⟩ := legRamp_mem t
  have hw := quarter_le_legWidth i
  have hA : 0 ≤ deriv legRamp t * (legWidth i - t / 4) := mul_nonneg hr₀ (by linarith)
  have hρ : legRamp t = 1 := by nlinarith
  have h0 : deriv legRamp t = 0 := by
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
    rw [hρ]
    exact (legRamp_mem s).2
  rw [hρ, h0] at e₂
  norm_num at e₂

/-- A leg moves to its side at once. -/
theorem legOffset_pos (i : Fin 4) {t : ℝ} (ht : 0 < t) : 0 < legOffset i t := by
  obtain ⟨h₀, h₁⟩ := legRamp_mem t
  have hw := quarter_le_legWidth i
  rcases eq_or_lt_of_le h₁ with e | e
  · simp [legOffset, e]; linarith
  · unfold legOffset
    nlinarith [mul_pos (sub_pos.2 e) ht, mul_nonneg h₀ (show 0 ≤ legWidth i by linarith)]

/-- A leg stays within its width. -/
theorem legOffset_le (i : Fin 4) {t : ℝ} (ht : t ≤ 1) : legOffset i t ≤ legWidth i := by
  obtain ⟨h₀, h₁⟩ := legRamp_mem t
  have hw := quarter_le_legWidth i
  unfold legOffset
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (show 0 ≤ legWidth i - t / 4 by linarith)]

/-- A leg stays in its strip. -/
theorem legHeight_mem (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    -(1 / 2) < legHeight i t ∧ legHeight i t ≤ 1 / 2 ∧ (t < 1 → legHeight i t < 1 / 2) := by
  obtain ⟨h₀, h₁⟩ := legRamp_mem t
  have hr : legRise i = -1 ∨ legRise i = 1 := by fin_cases i <;> simp [legRise]
  have hz : 0 < legRamp t → 1 / 2 < t := fun h => by
    by_contra h'
    rw [legRamp_of_le (not_lt.1 h')] at h
    exact lt_irrefl _ h
  unfold legHeight
  rcases eq_or_lt_of_le h₀ with e | e
  · rw [← e]
    rcases hr with h | h <;> rw [h] <;> refine ⟨?_, ?_, fun _ => ?_⟩ <;>
      linarith [ht.1, ht.2]
  have := hz e
  refine ⟨?_, ?_, fun h' => ?_⟩ <;> rcases hr with h | h <;> rw [h] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) ht.1, mul_nonneg h₀ (sub_nonneg.2 ht.2),
      mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 ht.2)]

/-- The two legs on one side do not meet: where both are possible the lower one is below. -/
theorem leg_same_side_ne {p : ℝ × ℝ} {i j : Fin 4} (hi : legRise i = -1) (hj : legRise j = 1)
    (hs : legSide i = legSide j) {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Ioc (0 : ℝ) 1) :
    leg p i t ≠ leg p j u := by
  intro e
  have hwi : legWidth i = 3 := by
    fin_cases i <;> revert hi <;> norm_num [legRise, legWidth]
  have hwj : legWidth j = 1 / 4 := by
    fin_cases j <;> revert hj <;> norm_num [legRise, legWidth]
  have hside : legSide j ≠ 0 := by fin_cases j <;> norm_num [legSide]
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [leg, hs, add_right_inj, mul_eq_mul_left_iff, hside, or_false] at e₁ e₂
  have hle := legOffset_le j hu.2
  rw [← e₁, hwj] at hle
  obtain ⟨hρ₀, hρ₁⟩ := legRamp_mem t
  obtain ⟨hσ₀, hσ₁⟩ := legRamp_mem u
  unfold legOffset at hle
  rw [hwi] at hle
  unfold legHeight at e₂
  rw [hi, hj] at e₂
  have hpos : 0 < (1 - legRamp u) * (u / 4) + legRamp u * (u - 1 / 2) := by
    rcases eq_or_lt_of_le hσ₀ with h | h
    · rw [← h]; linarith [hu.1]
    · have : 1 / 2 < u := by
        by_contra h'
        rw [legRamp_of_le (not_lt.1 h')] at h
        exact lt_irrefl _ h
      nlinarith [mul_nonneg (sub_nonneg.2 hσ₁) hu.1.le]
  have hρ : legRamp t ≤ 1 / 12 := by nlinarith [ht.1]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [legRamp_of_le h] at e₂; nlinarith [ht.1]
  · nlinarith [mul_le_mul hρ (show t - 1 / 2 ≤ 1 / 2 by linarith [ht.2]) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 12)]

/-- A leg does not meet itself. -/
theorem leg_injOn (p : ℝ × ℝ) (i : Fin 4) : InjOn (leg p i) (Icc 0 1) := by
  suffices key : ∀ s t : ℝ, t ≤ 1 → s < t → leg p i s ≠ leg p i t by
    intro s hs t ht e
    rcases lt_trichotomy s t with h | h | h
    · exact absurd e (key s t ht.2 h)
    · exact h
    · exact absurd e.symm (key t s hs.2 h)
  intro s t ht hst e
  have hside : legSide i ≠ 0 := by fin_cases i <;> norm_num [legSide]
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [leg, add_right_inj, mul_eq_mul_left_iff, hside, or_false] at e₁ e₂
  have hm : legRamp s ≤ legRamp t := monotone_ramp (by linarith)
  obtain ⟨hρ₀, hρ₁⟩ := legRamp_mem s
  obtain ⟨hσ₀, hσ₁⟩ := legRamp_mem t
  have hw := quarter_le_legWidth i
  unfold legOffset at e₁
  unfold legHeight at e₂
  have hA : 0 ≤ (legRamp t - legRamp s) * (legWidth i - s / 4) :=
    mul_nonneg (sub_nonneg.2 hm) (by linarith)
  have h1 : legRamp t = 1 := by nlinarith
  rw [h1] at e₁ e₂
  have h1' : legRamp s = 1 := by nlinarith
  rw [h1'] at e₂
  linarith

/-- Different legs of one crossing do not meet away from it. -/
theorem leg_ne_leg {p : ℝ × ℝ} {i j : Fin 4} (hij : i ≠ j) {t u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Ioc (0 : ℝ) 1) : leg p i t ≠ leg p j u := by
  by_cases hs : legSide i = legSide j
  · rcases (show legRise i = -1 ∧ legRise j = 1 ∨ legRise j = -1 ∧ legRise i = 1 by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (norm_num [legRise]; done) | norm_num [legSide] at hs) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact leg_same_side_ne h₁ h₂ hs ht hu
    · exact (leg_same_side_ne h₁ h₂ hs.symm hu ht).symm
  · intro e
    have e₁ := congrArg Prod.fst e
    simp only [leg, add_right_inj] at e₁
    have := legOffset_pos i ht.1
    have := legOffset_pos j hu.1
    rcases (show legSide i = -1 ∧ legSide j = 1 ∨ legSide j = -1 ∧ legSide i = 1 by
      revert hs; fin_cases i <;> fin_cases j <;> norm_num [legSide]) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rw [h₁, h₂] at e₁ <;> linarith

/-- Opposite corners have opposite directions. -/
theorem cornerVector_add_two (i : Fin 4) : cornerVector (i + 2) = -cornerVector i := by
  fin_cases i <;> ext <;> simp [cornerVector, legSide, legRise] <;> norm_num

/-- A point turned half round, with `C` the sum of the old and the new ordinate. -/
def halfTurned (C : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, C - p.2)

/-- Half turns are injective. -/
theorem halfTurned_injective (C : ℝ) : Function.Injective (halfTurned C) := fun p q e => by
  simp only [halfTurned, Prod.mk.injEq, neg_inj, sub_right_inj] at e
  exact Prod.ext e.1 e.2

/-- A turned curve is smooth. -/
theorem contDiff_halfTurned_comp (C : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => halfTurned C (f t)) :=
  (contDiff_fst.comp hf).neg.prodMk (contDiff_const.sub (contDiff_snd.comp hf))

/-- A turned curve is immersed. -/
theorem deriv_halfTurned_comp_ne_zero (C : ℝ) (hf : ContDiff ℝ ∞ f) {t : ℝ} (h : deriv f t ≠ 0) :
    deriv (fun u => halfTurned C (f u)) t ≠ 0 := by
  have hd : DifferentiableAt ℝ f t := (hf.differentiable (by simp)) t
  have e : (fun u => halfTurned C (f u)) = fun u => ((0, C) : ℝ × ℝ) + -f u := funext fun u => by
    ext <;> simp [halfTurned, sub_eq_add_neg]
  rw [e, deriv_const_add, deriv.fun_neg]
  exact neg_ne_zero.2 h

/-- A straight start in the direction of a corner turns into one in the opposite direction. -/
theorem halfTurned_eventually_zero (C : ℝ) {p : ℝ × ℝ} {i : Fin 4}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), f t = p + t • cornerVector i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), halfTurned C (f t) = halfTurned C p + t • cornerVector (i + 2) := by
  filter_upwards [h] with t e
  rw [e, cornerVector_add_two]
  ext <;> simp [halfTurned] <;> ring

end Canon.CodeRealisation
