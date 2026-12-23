/-
The move of the smoothing `B` onto the join of the highest and the lowest strand.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Chart
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Moves

/-!
# The second smoothing joins the highest and the lowest strand

West of the crossing the smoothing `B` is moved onto the symmetric hairpin.  East of it the hairpin
through the puncture is opened by a translation along the first coordinate into a graph, and that
graph is straightened onto the middle strand.

## Main statement

* `Skein.RogerYang.Quantum.Middle.moves_smoothedB`.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum.Middle

open PillarSlide (contDiff_plateau)

/-- The second coordinate of the middle strand after the translation. -/
def middleSide (x : ℝ) : ℝ :=
  bump x * (turnOut (16 - 128 * x) / 128 - 1 / 8)

/-- The height of the middle strand after the translation. -/
def middleHeight (x : ℝ) : ℝ :=
  hill (turnOut (16 - 128 * x)) - hill (turnIn (16 - 128 * x)) - 1

/-- The cut-off of the west side of the crossing. -/
def westPart (x : ℝ) : ℝ :=
  Real.smoothTransition (-16 - 128 * x)

/-- The cut-off of the translation east of the crossing. -/
def eastPart (x : ℝ) : ℝ :=
  Real.smoothTransition (128 * x + 16) * Real.smoothTransition (4 - 8 * x)

theorem aroundX_le (t : ℝ) : aroundX t ≤ -(17 / 128) := by
  rw [aroundX]
  linarith [one_le_smoothAbs t]

theorem le_middleX (t : ℝ) : -(15 / 128) ≤ middleX t := by
  rw [middleX]
  linarith [one_le_smoothAbs t]

theorem westPart_aroundX (t : ℝ) : westPart (aroundX t) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [aroundX_le t])

theorem westPart_middleX (t : ℝ) : westPart (middleX t) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [le_middleX t])

theorem abs_lt_of_aroundX {t : ℝ} (h : -(3 / 4) < aroundX t) : t ∈ Icc (-81 : ℝ) 112 := by
  rw [aroundX] at h
  have := abs_le.1 ((abs_le_smoothAbs t).trans (show smoothAbs t ≤ 80 by linarith))
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem abs_aroundSide_le (t : ℝ) : |bump (aroundX t) * (turnIn t / 128 - 1 / 8)| ≤ 1 ∧
    |bump (aroundX t) * (t / 256)| ≤ 1 := by
  rcases le_or_gt (aroundX t) (-(3 / 4)) with h | h
  · simp [bump_of_le_abs (le_abs.2 (Or.inr (by linarith : 3 / 4 ≤ -aroundX t)))]
  · obtain ⟨h1, h2⟩ := abs_lt_of_aroundX h
    obtain ⟨hb0, hb1⟩ := bump_mem (aroundX t)
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    exact ⟨mul_le_one₀ hb1 (abs_nonneg _) (abs_turn_sub_le ⟨h1, h2⟩).1,
      mul_le_one₀ hb1 (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)⟩

theorem abs_middleSide_le {x : ℝ} (hx : 0 ≤ x) : |middleSide x| ≤ 1 := by
  rcases le_or_gt (3 / 4) x with h | h
  · simp [middleSide, bump_of_le_abs (h.trans (le_abs_self x))]
  · obtain ⟨hb0, hb1⟩ := bump_mem x
    rw [middleSide, abs_mul, abs_of_nonneg hb0]
    exact mul_le_one₀ hb1 (abs_nonneg _)
      (abs_turn_sub_le (t := 16 - 128 * x) ⟨by linarith, by linarith⟩).2

theorem middle_of_ge {x : ℝ} (h : 1 / 8 + 3 / 128 < x) :
    middleSide x = -(bump x / 8) ∧ middleHeight x = 0 := by
  obtain ⟨i, o, e, -⟩ := turn_of_lt (show 16 - 128 * x < -3 by linarith)
  rw [middleSide, middleHeight, i, o, e, hill_zero]
  exact ⟨by ring, by ring⟩

theorem middleHeight_mem (x : ℝ) : middleHeight x ∈ Icc (-2 : ℝ) 0 := by
  have hi0 := hill_nonneg (turnIn (16 - 128 * x))
  have hi1 := hill_le_one (turnIn (16 - 128 * x))
  have ho0 := hill_nonneg (turnOut (16 - 128 * x))
  have ho1 := hill_le_one (turnOut (16 - 128 * x))
  constructor <;> simp only [middleHeight] <;> linarith

/-- The step of heights on the west band. -/
theorem aroundRise_eq (t : ℝ) :
    (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) -
      (hill (turnIn t) - hill (turnOut t) - 1 + 2 * step (aroundX t) * hill (turnIn t)) =
    1 - step (aroundX t) := by
  rcases le_or_gt (-(1 / 2)) (aroundX t) with h | h
  · rw [step_of_ge h]
    ring
  · have h' : 3 < |t| := by
      rw [aroundX] at h
      linarith [smoothAbs_le t]
    rcases lt_abs.1 h' with hc | hc
    · obtain ⟨i, o, e, -⟩ := turn_of_gt hc
      rw [i, o, e, hill_zero]
      ring
    · obtain ⟨i, o, e, -⟩ := turn_of_lt (show t < -3 by linarith)
      rw [i, o, e, hill_zero]
      ring

theorem aroundHeight_mem (t : ℝ) :
    hill (turnIn t) - hill (turnOut t) - 1 + 2 * step (aroundX t) * hill (turnIn t) ∈
      Icc (-2 : ℝ) 2 ∧
    (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) ∈ Icc (-2 : ℝ) 2 := by
  obtain ⟨hs0, hs1⟩ := step_mem (aroundX t)
  have hi0 := hill_nonneg (turnIn t)
  have hi1 := hill_le_one (turnIn t)
  have ho0 := hill_nonneg (turnOut t)
  have ho1 := hill_le_one (turnOut t)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem contDiff_cuts :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => plateau (p 1) * levelCut (p 2) :=
  (contDiff_plateau.comp (contDiff_coord 1)).mul (contDiff_levelCut.comp (contDiff_coord 2))

theorem cuts_eq_zero (u : ℝ → ℝ) (hu : ∀ x, 3 ≤ |x| → u x = 0) (p : EuclideanSpace ℝ (Fin 3))
    (hp : ∃ i, 3 ≤ |p i|) : u (p 0) * (plateau (p 1) * levelCut (p 2)) = 0 := by
  obtain ⟨i, hi⟩ := hp
  fin_cases i
  · rw [hu _ (by simpa using hi), zero_mul]
  · simp [plateau_of_three_le (show 3 ≤ |p 1| by simpa using hi)]
  · simp [levelCut_of_le_abs (show 3 ≤ |p 2| by simpa using hi)]

/-- **The translation east of the crossing** carries the hairpin through the puncture onto a
graph. -/
theorem exists_eastMove : ∃ D, IsBallMotion D ∧
    (∀ p : EuclideanSpace ℝ (Fin 3), p 0 ≤ -(1 / 8) → D 1 p = p) ∧
    D 1 '' band (Icc (-400) 16) middleX
        (fun t => bump (middleX t) * (turnOut t / 128 - 1 / 8))
        (fun t => hill (turnOut t) - hill (turnIn t) - 1) =
      band (Icc 0 3) id middleSide middleHeight := by
  have hk := contDiff_coord
  have hst : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => Real.smoothTransition (f p) := fun hf =>
    Real.smoothTransition.contDiff.comp hf
  have hcuts := contDiff_cuts
  have heast : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => eastPart (p 0) :=
    (hst ((contDiff_const.mul (hk 0)).add contDiff_const)).mul
      (hst (contDiff_const.sub (contDiff_const.mul (hk 0))))
  have heast0 : ∀ x : ℝ, 3 ≤ |x| → eastPart x = 0 := fun x hx => by
    rcases le_abs.1 hx with h | h
    · rw [eastPart, Real.smoothTransition.zero_of_nonpos (x := 4 - 8 * x) (by linarith), mul_zero]
    · rw [eastPart, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  obtain ⟨D₃, hD₃, hkeep₃, hfix₃, hmove₃⟩ := exists_isBallMotion_shift
    (b := fun p => eastPart (p 0) * (plateau (p 1) * levelCut (p 2)) * (-2 * p 1))
    ((heast.mul hcuts).mul (contDiff_const.mul (hk 1)))
    (fun p hp => by rw [cuts_eq_zero eastPart heast0 p hp, zero_mul])
    0 (fun _ p _ h1 => by simp [h1])
  refine ⟨_, hD₃, fun p hp => hfix₃ 1 p ?_, ?_⟩
  · simp [eastPart, Real.smoothTransition.zero_of_nonpos (show 128 * p 0 + 16 ≤ 0 by linarith)]
  have hshift : ∀ t ∈ Icc (-32 : ℝ) 16, ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      D₃ 1 !₂[middleX t, bump (middleX t) * (turnOut t / 128 - 1 / 8),
          hill (turnOut t) - hill (turnIn t) - 1 + σ] =
        !₂[1 / 8 - t / 128, middleSide (1 / 8 - t / 128),
          middleHeight (1 / 8 - t / 128) + σ] := by
    intro t ht σ hσ
    have hx1 := le_middleX t
    have hx2 : middleX t ≤ 3 / 8 := by
      rw [middleX]
      linarith [smoothAbs_le t, abs_le.2 (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
        -(32 : ℝ) ≤ t ∧ t ≤ 32)]
    have hn : 0 ≤ turnOut t ∧ turnOut t ≤ 17 := by
      refine ⟨turnOut_nonneg t, ?_⟩
      have h3 := turnOut_sub_turnIn t
      have h4 := turnOut_add_turnIn t
      rcases abs_cases t with ⟨e, -⟩ | ⟨e, -⟩ <;>
        linarith [smoothAbs_le t, ht.2]
    have hb : bump (middleX t) = 1 := bump_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have hb' : bump (1 / 8 - t / 128) = 1 := bump_of_abs_le
      (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    rw [middleSide, middleHeight, hb, hb', show 16 - 128 * (1 / 8 - t / 128) = t by ring]
    refine hmove₃ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
    have r1 : r 1 = turnOut t / 128 - 1 / 8 := by simpa using hr 1 (by decide)
    have r2 : r 2 = hill (turnOut t) - hill (turnIn t) - 1 + σ := by
      simpa using hr 2 (by decide)
    simp [-one_div] at hrk
    have hr0 : -(15 / 128) ≤ r 0 ∧ r 0 ≤ 3 / 8 := by
      rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;> linarith [ht.1, ht.2]
    have hy : |turnOut t / 128 - 1 / 8| ≤ 1 :=
      abs_le.2 ⟨by linarith [hn.1], by linarith [hn.2]⟩
    have hcut : levelCut (hill (turnOut t) - hill (turnIn t) - 1 + σ) = 1 := levelCut_of_mem
      ⟨by linarith [hσ.1, hill_nonneg (turnOut t), hill_le_one (turnIn t)],
        by linarith [hσ.2, hill_le_one (turnOut t), hill_nonneg (turnIn t)]⟩
    simp [-one_div, r1, r2, hcut, eastPart, plateau_of_mem_uIcc hy hy left_mem_uIcc,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 128 * r 0 + 16 by linarith [hr0.1]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - 8 * r 0 by linarith [hr0.2])]
    rw [middleX]
    linear_combination (-(1 / 128) : ℝ) * turnOut_sub_turnIn t +
      (-(1 / 128) : ℝ) * turnOut_add_turnIn t
  have hfixR : ∀ {x y σ : ℝ}, 1 / 2 ≤ x → D₃ 1 !₂[x, y, σ] = !₂[x, y, σ] := fun h =>
    hfix₃ 1 _ (by
      simp [eastPart, Real.smoothTransition.zero_of_nonpos (show 4 - 8 * _ ≤ (0 : ℝ) by
        linarith)])
  have hline : ∀ σ ∈ Icc (-(1 / 4) : ℝ) (1 / 4),
      (fun x => D₃ 1 !₂[x, -(1 / 8), σ]) '' Icc (1 / 8) (1 / 2) =
        (fun x => !₂[x, -(1 / 8), σ]) '' Icc (3 / 8) (1 / 2) := by
    intro σ hσ
    set f : ℝ → ℝ := fun x => D₃ 1 !₂[x, -(1 / 8), σ] 0 with hf
    have hval : ∀ x, D₃ 1 !₂[x, -(1 / 8), σ] = !₂[f x, -(1 / 8), σ] := fun x => by
      ext k
      fin_cases k
      · simp [hf]
      · simpa using hkeep₃ 1 !₂[x, -(1 / 8), σ] 1 (by decide)
      · simpa using hkeep₃ 1 !₂[x, -(1 / 8), σ] 2 (by decide)
    have hinj : Injective f := fun x x' e => by
      have e' := (hD₃.isCompactIsotopy.2.2.1 1).1 (show D₃ 1 !₂[x, -(1 / 8), σ] =
        D₃ 1 !₂[x', -(1 / 8), σ] by rw [hval, hval, e])
      simpa using congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) e'
    have hline : Continuous fun x : ℝ => (!₂[x, -(1 / 8), σ] : EuclideanSpace ℝ (Fin 3)) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp <;> fun_prop
    have hcont : Continuous f :=
      (hk 0).continuous.comp ((hD₃.isCompactIsotopy.1.continuous.comp
        ((Continuous.prodMk_right 1))).comp hline)
    have hl : f (1 / 8) = 3 / 8 := by
      have e : D₃ 1 !₂[1 / 8, -(1 / 8), σ] = !₂[3 / 8, -(1 / 8), σ] := by
        refine hmove₃ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_
        have r1 : r 1 = -(1 / 8) := by simpa using hr 1 (by decide)
        have r2 : r 2 = σ := by simpa using hr 2 (by decide)
        simp [-one_div] at hrk
        rw [uIcc_of_le (by norm_num), mem_Icc] at hrk
        simp [-one_div, r1, r2, eastPart,
          levelCut_of_mem (z := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩,
          plateau_of_mem_uIcc (a := -(1 / 8 : ℝ)) (b := -(1 / 8)) (by norm_num) (by norm_num)
            left_mem_uIcc,
          Real.smoothTransition.one_of_one_le (show 1 ≤ 128 * r 0 + 16 by linarith [hrk.1]),
          Real.smoothTransition.one_of_one_le (show 1 ≤ 4 - 8 * r 0 by linarith [hrk.2])]
        norm_num
      simp only [hf]
      rw [e]
      simp
    have hr : f (1 / 2) = 1 / 2 := by
      simp only [hf]
      rw [hfixR le_rfl]
      simp
    have hmono : StrictMono f := (hcont.strictMono_of_inj hinj).resolve_right fun h => by
      have h' := h (show (1 / 8 : ℝ) < 1 / 2 by norm_num)
      norm_num [hl, hr] at h'
    have himg : f '' Icc (1 / 8) (1 / 2) = Icc (3 / 8) (1 / 2) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hl ▸ hmono.monotone hx.1, hr ▸ hmono.monotone hx.2⟩
      · have h := intermediate_value_Icc (show (1 / 8 : ℝ) ≤ 1 / 2 by norm_num)
          hcont.continuousOn
        rwa [hl, hr] at h
    simp only [hval]
    rw [← himg, image_image]
  have hzero : ∀ x : ℝ, 1 / 8 + 3 / 128 < x →
      middleSide x = -(bump x / 8) ∧ middleHeight x = 0 := fun x => middle_of_ge
  have hpoint : ∀ t ∈ Icc (-400 : ℝ) (-32), ∀ σ : ℝ,
      (!₂[middleX t, bump (middleX t) * (turnOut t / 128 - 1 / 8),
        hill (turnOut t) - hill (turnIn t) - 1 + σ] : EuclideanSpace ℝ (Fin 3)) =
        !₂[-(1 / 8) - t / 128, -(bump (-(1 / 8) - t / 128) / 8), σ] := fun t ht σ => by
    obtain ⟨i, o, e, habs⟩ := turn_of_lt (show t < -3 by linarith [ht.2])
    rw [middleX, habs, i, o, e, hill_zero]
    ext k
    fin_cases k <;> simp <;> ring_nf
  ext p
  simp only [mem_image, mem_band, id]
  constructor
  · rintro ⟨q, ⟨t, ht, e0, e1, e2⟩, rfl⟩
    have hσ := abs_le.1 e2
    set σ := q 2 - (hill (turnOut t) - hill (turnIn t) - 1) with hσdef
    have hq : q = !₂[middleX t, bump (middleX t) * (turnOut t / 128 - 1 / 8),
        hill (turnOut t) - hill (turnIn t) - 1 + σ] := by
      ext k
      fin_cases k <;> simp [hσdef, e0, e1]
    rcases le_total (-32) t with h | h
    · rw [hq, hshift t ⟨h, ht.2⟩ σ hσ]
      exact ⟨1 / 8 - t / 128, ⟨by linarith [ht.2], by linarith⟩, by simp, by simp,
        by simpa using e2⟩
    · rw [hq, hpoint t ⟨ht.1, h⟩]
      rcases le_total (-(1 / 8) - t / 128) (1 / 2) with h' | h'
      · rw [bump_of_abs_le (abs_le.2 ⟨by linarith, h'⟩)]
        obtain ⟨x, hx, e⟩ := (hline σ hσ).subset
          (mem_image_of_mem _ (show -(1 / 8) - t / 128 ∈ Icc (1 / 8 : ℝ) (1 / 2) from
            ⟨by linarith, h'⟩))
        rw [show -((1 : ℝ) / 8) = -(1 / 8) from rfl, ← e]
        obtain ⟨f1, f2⟩ := hzero x (by linarith [hx.1])
        refine ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp, ?_, ?_⟩
        · rw [f1, bump_of_abs_le (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)]
          simp
        · rw [f2]
          simpa using e2
      · rw [hfixR h']
        obtain ⟨f1, f2⟩ := hzero _ (show 1 / 8 + 3 / 128 < -(1 / 8) - t / 128 by linarith)
        exact ⟨-(1 / 8) - t / 128, ⟨by linarith, by linarith [ht.1]⟩, by simp,
          by simp [-one_div, f1], by simpa [-one_div, f2] using e2⟩
  · rintro ⟨x, hx, rfl, e1, e2⟩
    set σ := p 2 - middleHeight (p 0) with hσdef
    have hσ := abs_le.1 e2
    have hp : p = !₂[p 0, middleSide (p 0), middleHeight (p 0) + σ] := by
      ext k
      fin_cases k <;> simp [hσdef, e1]
    rcases le_total (p 0) (3 / 8) with h | h
    · refine ⟨!₂[middleX (16 - 128 * p 0),
          bump (middleX (16 - 128 * p 0)) * (turnOut (16 - 128 * p 0) / 128 - 1 / 8),
          hill (turnOut (16 - 128 * p 0)) - hill (turnIn (16 - 128 * p 0)) - 1 + σ],
        ⟨16 - 128 * p 0, ⟨by linarith, by linarith [hx.1]⟩,
        by simp, by simp, by simpa using e2⟩, ?_⟩
      rw [hshift (16 - 128 * p 0) ⟨by linarith, by linarith [hx.1]⟩ σ hσ,
        show 1 / 8 - (16 - 128 * p 0) / 128 = p 0 by ring]
      exact hp.symm
    · obtain ⟨f1, f2⟩ := hzero (p 0) (by linarith)
      rw [f1, f2, zero_add] at hp
      rcases le_total (p 0) (1 / 2) with h' | h'
      · rw [bump_of_abs_le (abs_le.2 ⟨by linarith, h'⟩)] at hp
        obtain ⟨x, hx', e⟩ := (hline σ hσ).symm.subset
          (mem_image_of_mem _ (show p 0 ∈ Icc (3 / 8 : ℝ) (1 / 2) from ⟨h, h'⟩))
        set t := -128 * (x + 1 / 8) with htdef
        have ht : t ∈ Icc (-400 : ℝ) (-32) :=
          ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
        refine ⟨!₂[middleX t, bump (middleX t) * (turnOut t / 128 - 1 / 8),
          hill (turnOut t) - hill (turnIn t) - 1 + σ],
          ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by simp, by simp,
          by simpa using e2⟩, ?_⟩
        rw [hpoint t ht σ, show -(1 / 8) - t / 128 = x by rw [htdef]; ring,
          bump_of_abs_le (abs_le.2 ⟨by linarith [hx'.1], hx'.2⟩)]
        exact e.trans hp.symm
      · set t := -128 * (p 0 + 1 / 8) with htdef
        have ht : t ∈ Icc (-400 : ℝ) (-32) := ⟨by linarith [hx.2], by linarith⟩
        refine ⟨!₂[middleX t, bump (middleX t) * (turnOut t / 128 - 1 / 8),
          hill (turnOut t) - hill (turnIn t) - 1 + σ],
          ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by simp, by simp,
          by simpa using e2⟩, ?_⟩
        rw [hpoint t ht σ, show -(1 / 8) - t / 128 = p 0 by rw [htdef]; ring, hfixR h']
        exact hp.symm

/-- **The smoothing `B` moves onto the join of the highest and the lowest strand.** -/
theorem moves_smoothedB : Moves smoothedB joinedAround := by
  have hk := contDiff_coord
  have hst : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => Real.smoothTransition (f p) := fun hf =>
    Real.smoothTransition.contDiff.comp hf
  have hwest : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => westPart (p 0) :=
    hst (contDiff_const.sub (contDiff_const.mul (hk 0)))
  have hbump := contDiff_bump.comp (hk 0)
  have hθ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 16 - 128 * p 0 :=
    contDiff_const.sub (contDiff_const.mul (hk 0))
  have hcuts := contDiff_cuts
  have hright : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (8 * p 0 + 1) :=
    hst ((contDiff_const.mul (hk 0)).add contDiff_const)
  -- the moves
  obtain ⟨D₁, hD₁, -, hfix₁, hmove₁⟩ := exists_isBallMotion_shift
    (b := fun p => westPart (p 0) * (1 - step (p 0)) * (plateau (p 1) * levelCut (p 2)))
    ((hwest.mul (contDiff_const.sub (contDiff_step.comp (hk 0)))).mul hcuts)
    (cuts_eq_zero (fun x => westPart x * (1 - step x)) fun x hx => by
      rcases le_abs.1 hx with h | h
      · rw [westPart, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · rw [step_of_le (by linarith), sub_self, mul_zero])
    2 (fun h => absurd rfl h)
  obtain ⟨D₂, hD₂, -, hfix₂, hmove₂⟩ := exists_isBallMotion_shift
    (b := fun p => westPart (p 0) * bump (p 0) * (1 / 8 + (-(1 / 8) - p 0) / 2) *
      (plateau (p 1) * levelCut (p 2)))
    (((hwest.mul hbump).mul (contDiff_const.add ((contDiff_const.sub (hk 0)).div_const 2))).mul
      hcuts)
    (cuts_eq_zero (fun x => westPart x * bump x * (1 / 8 + (-(1 / 8) - x) / 2)) fun x hx => by
      simp [bump_of_le_abs (show 3 / 4 ≤ |x| by linarith)])
    1 (fun _ p h0 _ => by
      simp [h0, westPart, Real.smoothTransition.zero_of_nonpos])
  have hside : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => middleSide (p 0) :=
    hbump.mul (((contDiff_turnOut.comp hθ).div_const 128).sub contDiff_const)
  have hheight : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => middleHeight (p 0) :=
    ((contDiff_hill.comp (contDiff_turnOut.comp hθ)).sub
      (contDiff_hill.comp (contDiff_turnIn.comp hθ))).sub contDiff_const
  have hleft : ∀ {x : ℝ}, x ≤ -(1 / 8) → Real.smoothTransition (8 * x + 1) = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨D₃, hD₃, hfix₃, hband⟩ := exists_eastMove
  obtain ⟨D₄, hD₄, -, hfix₄, hmove₄⟩ := exists_isBallMotion_shift
    (b := fun p => -middleSide (p 0) * Real.smoothTransition (8 * p 0 + 1) *
      (plateau (p 1) * levelCut (p 2)))
    ((hside.neg.mul hright).mul hcuts)
    (cuts_eq_zero (fun x => -middleSide x * Real.smoothTransition (8 * x + 1)) fun x hx => by
      simp [middleSide, bump_of_le_abs (show 3 / 4 ≤ |x| by linarith)])
    1 (fun _ p h0 _ => by
      simp [h0, middleSide, turnOut_of_ge (show (3 : ℝ) / 2 ≤ 16 by norm_num)]
      norm_num)
  obtain ⟨D₅, hD₅, -, hfix₅, hmove₅⟩ := exists_isBallMotion_shift
    (b := fun p => -middleHeight (p 0) * Real.smoothTransition (8 * p 0 + 1) *
      (plateau (p 1) * levelCut (p 2)))
    ((hheight.neg.mul hright).mul hcuts)
    (cuts_eq_zero (fun x => -middleHeight x * Real.smoothTransition (8 * x + 1)) fun x hx => by
      rcases le_abs.1 hx with h | h
      · simp [(middle_of_ge (show 1 / 8 + 3 / 128 < x by linarith)).2]
      · simp [hleft (show x ≤ -(1 / 8) by linarith)])
    2 (fun h => absurd rfl h)
  refine ⟨_, hD₅.comp (hD₄.comp (hD₃.comp (hD₂.comp hD₁))), ?_⟩
  simp only [image_comp]
  rw [smoothedB, joinedAround]
  simp only [image_union]
  congr 1
  -- the west band
  · simp only [← image_comp]
    refine image_band fun t ht σ hσ => ?_
    obtain ⟨hy0, hy1⟩ := abs_aroundSide_le t
    obtain ⟨hz0, hz1⟩ := aroundHeight_mem t
    have hle := aroundX_le t
    simp only [comp_apply]
    rw [hmove₁ _ !₂[aroundX t, bump (aroundX t) * (turnIn t / 128 - 1 / 8),
        (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) + σ]
      (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_,
      hmove₂ _ !₂[aroundX t, bump (aroundX t) * (t / 256),
        (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) + σ]
      (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr hrk => ?_,
      hfix₃ _ (show aroundX t ≤ -(1 / 8) by linarith),
      hfix₄ 1 _ (by simp [hleft (show aroundX t ≤ -(1 / 8) by linarith)]),
      hfix₅ 1 _ (by simp [hleft (show aroundX t ≤ -(1 / 8) by linarith)])]
    · have r0 : r 0 = aroundX t := by simpa using hr 0 (by decide)
      have r2 : r 2 = (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) + σ := by
        simpa using hr 2 (by decide)
      simp [-one_div] at hrk
      simp [-one_div, r0, r2, westPart_aroundX, plateau_of_mem_uIcc hy0 hy1 hrk,
        levelCut_of_mem (z := (hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t)) + σ)
          ⟨by linarith [hz1.1, hσ.1], by linarith [hz1.2, hσ.2]⟩]
      rw [aroundX]
      have h1 := turnOut_add_turnIn t
      have h2 := turnOut_sub_turnIn t
      linear_combination (bump (-(1 / 8) - smoothAbs t / 128) / 256) * (h1 - h2)
    · have r0 : r 0 = aroundX t := by simpa using hr 0 (by decide)
      have r1 : r 1 = bump (aroundX t) * (turnIn t / 128 - 1 / 8) := by
        simpa using hr 1 (by decide)
      simp [-one_div] at hrk
      have hz : r 2 ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := by
        rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          constructor <;> linarith [hσ.1, hσ.2, hz0.1, hz0.2, hz1.1, hz1.2]
      simp [-one_div, r0, r1, westPart_aroundX, plateau_of_mem_uIcc hy0 hy0 left_mem_uIcc,
        levelCut_of_mem hz]
      linarith [aroundRise_eq t]
  -- the band through the puncture
  · rw [show D₂ 1 '' (D₁ 1 '' band (Icc (-400) 16) middleX _ _) = band (Icc (-400) 16) middleX
        (fun t => bump (middleX t) * (turnOut t / 128 - 1 / 8))
        (fun t => hill (turnOut t) - hill (turnIn t) - 1) from ?_, hband]
    · simp only [← image_comp]
      refine image_band (x := id) (x' := id) fun x hx σ hσ => ?_
      obtain ⟨hz0, hz1⟩ := middleHeight_mem x
      have hy := abs_middleSide_le hx.1
      have hr : Real.smoothTransition (8 * x + 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [hx.1])
      simp only [comp_apply, id]
      rw [hmove₄ _ !₂[x, 0, middleHeight x + σ] (fun i hi => by fin_cases i <;> simp at hi ⊢)
        fun r hr' hrk => ?_]
      · refine hmove₅ _ _ (fun i hi => by fin_cases i <;> simp at hi ⊢) fun r hr' hrk => ?_
        have r0 : r 0 = x := by simpa using hr' 0 (by decide)
        have r1 : r 1 = 0 := by simpa using hr' 1 (by decide)
        simp [-one_div] at hrk
        have hz : r 2 ∈ Icc (-(5 / 2) : ℝ) (5 / 2) := by
          rcases mem_uIcc.1 hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            constructor <;> linarith [hσ.1, hσ.2]
        simp [-one_div, r0, r1, hr, levelCut_of_mem hz, plateau_of_mem_uIcc
          (by norm_num : |(0 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 1) left_mem_uIcc]
      · have r0 : r 0 = x := by simpa using hr' 0 (by decide)
        have r2 : r 2 = middleHeight x + σ := by simpa using hr' 2 (by decide)
        simp [-one_div] at hrk
        simp [-one_div, r0, r2, hr, plateau_of_mem_uIcc hy (by norm_num : |(0 : ℝ)| ≤ 1) hrk,
          levelCut_of_mem (z := middleHeight x + σ)
            ⟨by linarith [hσ.1], by linarith [hσ.2]⟩]
    · simp only [← image_comp]
      refine image_band fun t ht σ hσ => ?_
      simp only [comp_apply]
      rw [hfix₁ 1 _ (by simp [westPart_middleX]), hfix₂ 1 _ (by simp [westPart_middleX])]

end Skein.RogerYang.Quantum.Middle
