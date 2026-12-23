import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CircleDrawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.HandleWindow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Births and deaths in handle windows

A handle window of a minimum is a birth of a movie, one of a maximum a death.

## Main results

* `LinkCobordism.IsHandleWindow.exists_step_of_extremum`;
* `LinkCobordism.IsHandleWindow.movieBetween_of_extremum`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism.IsHandleWindow

open LinkHomology

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t ε r σ σ' a b : ℝ} {w : ℝ → ℝ}
  {h : ℝ × ℝ → ℝ}

/-- Outside the open disc all slices of the window have the points of the first. -/
theorem slice_diff_eq (hwin : T.IsHandleWindow t ε r σ σ' w h) {τ : ℝ} (hτ : |τ - t| ≤ ε) :
    T.slice τ \ cylinderOver (openRoundDisc (0, 0) r) =
      T.slice (t - ε) \ cylinderOver (openRoundDisc (0, 0) r) := by
  ext y
  refine and_congr_left fun hy => hwin.rest τ hτ y ?_
  simp [cylinderOver, openRoundDisc] at hy
  nlinarith [sq_nonneg r]

/-- The handle window of an extremum is swept out by a birth or a death. -/
theorem exists_step_of_extremum (hwin : T.IsHandleWindow t ε r σ σ w h) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (D D' : LinkDiagram) (L L' : Link) (V : D.Drawing L) (V' : D'.Drawing L')
      (step : MovieStep D D'), step.degree = 1 ∧ T.IsSliceAt (t - ε) L ∧ T.IsSliceAt (t + ε) L' ∧
        step.IsSweptOut T (t - ε) (t + ε) V V' := by
  have hε := hwin.eps_pos
  have hr₀ := hwin.radius_pos
  have hεr := hwin.eps_le
  have hlt : t - ε < t + ε := by linarith
  have habs : ∀ τ ∈ Icc (t - ε) (t + ε), |τ - t| ≤ ε := fun τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- the time without points over the disc and the time with the circle
  set c := t - σ * ε with hc
  set d := t + σ * ε with hd
  have hcI : c ∈ Icc (t - ε) (t + ε) := by
    rw [hc]; rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hdI : d ∈ Icc (t - ε) (t + ε) := by
    rw [hd]; rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hgen : ∀ τ ∈ Icc (t - ε) (t + ε), τ ≠ t → T.IsGenericOver τ univ := fun τ hτ hne =>
    hwin.generic τ hne (habs τ hτ)
  have hcne : c ≠ t := by rw [hc]; intro e; rcases hσ with rfl | rfl <;> linarith
  have hdne : d ≠ t := by rw [hd]; intro e; rcases hσ with rfl | rfl <;> linarith
  obtain ⟨D, L, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver (hwin.subset hcI) (hgen c hcI hcne)
  obtain ⟨-, K, hK, -⟩ := T.exists_drawing_of_isGenericOver (hwin.subset hdI) (hgen d hdI hdne)
  have hdisc : ∀ y : R3, y ∈ cylinderOver (roundDisc (0, 0) r) ↔ y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 :=
    fun y => by simp [cylinderOver, roundDisc]
  have hopen : ∀ y : R3, y ∈ cylinderOver (openRoundDisc (0, 0) r) ↔
      y 0 ^ 2 + y 1 ^ 2 < r ^ 2 := fun y => by simp [cylinderOver, openRoundDisc]
  have hmiss : ∀ i s, L.shadow i s ∉ roundDisc (0, 0) r := by
    intro i s hs
    set y := L.curve i s
    have hy : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 := (hdisc y).1 hs
    obtain ⟨w0, w1⟩ := hwin.weight_mem (y 0 ^ 2 + y 1 ^ 2)
    have he := ((hwin.mem_iff c (habs c hcI) y hy).1
      (hL.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩))).2
    rw [hc] at he
    rcases hσ with rfl | rfl
    · nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    · rcases le_or_gt (y 0 ^ 2 + y 1 ^ 2) (r ^ 2 / 4) with e | e
      · rw [hwin.weight_one _ (by positivity) e] at he
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · nlinarith
  have hcircle : K.image ∩ cylinderOver (roundDisc (0, 0) r) =
      {y | y 2 = h (y 0, y 1) ∧ y 0 ^ 2 + y 1 ^ 2 = ε} := by
    rw [← hK.1]
    ext y
    show (y, d) ∈ T.carrier ∧ y ∈ cylinderOver (roundDisc (0, 0) r) ↔
      y 2 = h (y 0, y 1) ∧ y 0 ^ 2 + y 1 ^ 2 = ε
    constructor
    · rintro ⟨hyT, hy⟩
      rw [hdisc] at hy
      obtain ⟨w0, w1⟩ := hwin.weight_mem (y 0 ^ 2 + y 1 ^ 2)
      obtain ⟨h2, he⟩ := (hwin.mem_iff d (habs d hdI) y hy).1 hyT
      rw [hd] at he
      refine ⟨h2, ?_⟩
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ ε := by
        rcases hσ with rfl | rfl <;> nlinarith
      rw [hwin.weight_one _ (by positivity) (by linarith)] at he
      rcases hσ with rfl | rfl <;> linarith
    · rintro ⟨h2, he⟩
      have hy : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 := by rw [he]; linarith
      refine ⟨(hwin.mem_iff d (habs d hdI) y hy).2 ⟨h2, ?_⟩, (hdisc y).2 hy⟩
      rw [hwin.weight_one _ (by positivity) (by linarith), hd]
      linear_combination (-σ) * he
  have hpre : IsPreconnected (K.image ∩ cylinderOver (roundDisc (0, 0) r)) := by
    let f : ℝ → R3 := fun φ => !₂[Real.sqrt ε * Real.cos φ, Real.sqrt ε * Real.sin φ,
      h (Real.sqrt ε * Real.cos φ, Real.sqrt ε * Real.sin φ)]
    have hcont : Continuous h := hwin.contDiff.continuous
    have hf : Continuous f := by fun_prop
    convert isPreconnected_range hf
    rw [hcircle]
    ext y
    constructor
    · rintro ⟨h2, he⟩
      set z : ℂ := ⟨y 0, y 1⟩ with hz
      have hn : ‖z‖ = Real.sqrt ε := by
        rw [Complex.norm_def, Complex.normSq_mk, ← he]; ring_nf
      refine ⟨z.arg, PiLp.ext fun i => ?_⟩
      have e0 : Real.sqrt ε * Real.cos z.arg = y 0 := by rw [← hn, Complex.norm_mul_cos_arg]
      have e1 : Real.sqrt ε * Real.sin z.arg = y 1 := by rw [← hn, Complex.norm_mul_sin_arg]
      fin_cases i <;> simp [f, e0, e1, h2]
    · rintro ⟨φ, rfl⟩
      refine ⟨by simp [f], ?_⟩
      simp [f, mul_pow, Real.sq_sqrt hε.le]
      linear_combination ε * Real.cos_sq_add_sin_sq φ
  have hne : (K.image ∩ cylinderOver (roundDisc (0, 0) r)).Nonempty := by
    rw [hcircle]
    exact ⟨!₂[Real.sqrt ε, 0, h (Real.sqrt ε, 0)], by simp, by simp [Real.sq_sqrt hε.le]⟩
  have hsame : L.image \ cylinderOver (openRoundDisc (0, 0) r) =
      K.image \ cylinderOver (openRoundDisc (0, 0) r) := by
    rw [← hL.1, ← hK.1]
    exact (hwin.slice_diff_eq (habs c hcI)).trans (hwin.slice_diff_eq (habs d hdI)).symm
  obtain ⟨L', V', hL', hagree, hin⟩ := exists_drawing_addCircle hlt hcI hdI
    (fun τ hτ y hy => hwin.rest τ (habs τ hτ) y (by
      simp [roundDisc] at hy
      nlinarith [sq_nonneg r]))
    V hL hK (hgen d hdI hdne) hmiss hsame hpre hne
    (fun y hy => by
      rw [hcircle] at hy
      rw [hopen, hy.2]
      linarith)
    (fun x hx y hy e0 e1 => by
      rw [hcircle] at hx hy
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [e0, e1, by show x 2 = y 2; rw [hx.1, hy.1, e0, e1]])
  have hhandle : T.IsHandlePiece (t - ε) (t + ε) L (0, 0) r := hwin.isHandlePiece
      (by rcases hσ with rfl | rfl <;> norm_num) (by rcases hσ with rfl | rfl <;> norm_num) L (by
    rw [← hL.1]
    exact hwin.slice_diff_eq (habs c hcI))
  rcases hσ with rfl | rfl
  · rw [one_mul] at hc hd
    rw [hc] at hL
    rw [hd] at hL'
    exact ⟨_, _, L, L', V, V', MovieStep.birth D, rfl, hL, hL',
      (show (_ ∧ _) ∧ T.IsCirclePiece _ _ V V' from
        ⟨⟨hL, hL'⟩, Or.inl ⟨hL, hL'⟩, (0, 0), r, hhandle, hmiss, hagree, hin⟩)⟩
  · rw [neg_one_mul, sub_neg_eq_add] at hc
    rw [neg_one_mul, ← sub_eq_add_neg] at hd
    rw [hc] at hL
    rw [hd] at hL'
    exact ⟨_, _, L', L, V', V, MovieStep.death D, rfl, hL', hL,
      (show (_ ∧ _) ∧ T.IsCirclePiece _ _ V V' from
        ⟨⟨hL', hL⟩, Or.inr ⟨hL', hL⟩, (0, 0), r, hhandle, hmiss, hagree, hin⟩)⟩

/-- The handle window of an extremum joins the stretches on its two sides by a birth or a death. -/
theorem movieBetween_of_extremum (hwin : T.IsHandleWindow t ε r σ σ w h) (hσ : σ = 1 ∨ σ = -1)
    (hl : T.MovieBetween a (t - ε)) (hr : T.MovieBetween (t + ε) b) : T.MovieBetween a b :=
  let ⟨_, _, _, _, _, _, step, _, hL, hL', hstep⟩ := hwin.exists_step_of_extremum hσ
  MovieBetween.of_step hl hr (by linarith [hwin.eps_pos]) hL hL' step hstep

end Canon.LinkCobordism.IsHandleWindow
