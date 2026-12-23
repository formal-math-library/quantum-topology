/-
The winding of two blocks about each other along a path of pairs of blocks in the unit square,
and its invariance under homotopy of such paths.
-/
import Canon.Lemmas.RibbonGraph.Paths
import Canon.RibbonGraph.Stack
import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Analysis.ContinuousExpLift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The winding of a path of pairs of blocks

A pair of blocks has a gap: the vector from the image of the centre of the square under the
first block to its image under the second, read as a complex number. For a configuration the gap
is not zero. Along a path of pairs the gap is a closed-ended curve in the punctured plane, and
the integral of its logarithmic derivative, the winding of the path, measures how far the two
blocks turn about each other.

## Main definitions

* `RibbonGraphB.Block.gap`: the gap of a pair of blocks.
* `RibbonGraphB.Block.winding`: the winding of a family of pairs of blocks over the time
  interval `[0, 1]`.
* `RibbonGraphB.Block.IsLoose`: a smooth family of pairs of blocks with non-zero gaps which
  rests near the time `0` and before, and near the time `1` and after.

## Main results

* `RibbonGraphB.Block.Homotopic.winding_eq`: homotopic paths have the same winding.
* `RibbonGraphB.Block.winding_concat`: the winding of a concatenation is the sum of the windings.
* `RibbonGraphB.Block.winding_swap`: exchanging the two blocks does not change the winding.
* `RibbonGraphB.Block.winding_eq_of_exp`, `RibbonGraphB.Block.winding_eq_log_sub_log`: the
  winding of a path whose gap is given in polar form, or stays in a slit plane.
-/

open CategoryTheory MonoidalCategory MeasureTheory intervalIntegral Set

open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The image of the centre of the unit square under a block, as a continuous linear function
of the block. -/
def centreL : Block →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.fst ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)) +
    (1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)))) +
    (1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ))))

/-- The gap of a pair of blocks, as a continuous linear function of the pair. -/
def gapL : (Fin 2 → Block) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (centreL.comp (ContinuousLinearMap.proj 1) - centreL.comp (ContinuousLinearMap.proj 0))

/-- The gap of a pair of blocks: the vector from the image of the centre of the unit square
under the first block to its image under the second, as a complex number. -/
def gap (c : Fin 2 → Block) : ℂ :=
  gapL c

/-- The image of the centre of the unit square under a block. -/
theorem centreL_apply (m : Block) : centreL m = m.app (1 / 2, 1 / 2) := by
  simp [centreL, app]

/-- The gap of a pair of blocks in coordinates. -/
theorem gap_eq (c : Fin 2 → Block) :
    gap c = ⟨((c 1).app (1 / 2, 1 / 2)).1 - ((c 0).app (1 / 2, 1 / 2)).1,
      ((c 1).app (1 / 2, 1 / 2)).2 - ((c 0).app (1 / 2, 1 / 2)).2⟩ := by
  simp only [gap, gapL, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, sub_apply, ContinuousLinearMap.proj_apply,
    centreL_apply, Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp

/-- The gap of a configuration of two blocks is not zero. -/
theorem IsConfig.gap_ne_zero {c : Fin 2 → Block} (hc : IsConfig c) : gap c ≠ 0 := by
  intro h
  rw [gap_eq] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  have hm : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare := by
    simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  exact hc.2.2 0 1 (by decide) _ hm _ hm (Prod.ext (by linarith) (by linarith))

/-- Exchanging the two blocks negates the gap. -/
theorem gap_swap (a b : Block) : gap ![b, a] = -gap ![a, b] := by
  rw [gap_eq, gap_eq]
  apply Complex.ext <;> simp

/-- The winding of a family of pairs of blocks over the time interval `[0, 1]`: the integral of
the logarithmic derivative of its gap. -/
def winding (P : ℝ → Fin 2 → Block) : ℂ :=
  ∫ t in (0 : ℝ)..1, deriv (fun s => gap (P s)) t / gap (P t)

/-- The gap of a smooth family of pairs of blocks is smooth. -/
theorem contDiff_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Fin 2 → Block}
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ fun x => gap (P x) :=
  gapL.contDiff.comp hP

/-! ### Invariance under homotopy -/

/-- One step of homotopy does not change the winding: along the step the windings have the same
exponential, the quotient of the gaps at the two ends, and they depend continuously on the
parameter of the step. -/
theorem HomotopyStep.winding_eq {P P' : ℝ → Fin 2 → Block} (h : HomotopyStep P P') :
    winding P = winding P' := by
  obtain ⟨H, hH, hcfg, ⟨δ, hδ, hend⟩, h0, h1⟩ := h
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℂ, Φ = fun z => gap (H z.1 z.2) := ⟨_, rfl⟩
  have hΦs : ContDiff ℝ ∞ Φ := hΦ ▸ contDiff_gap hH
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℂ, D = fun z => fderiv ℝ Φ z (0, 1) := ⟨_, rfl⟩
  have hDc : Continuous D :=
    hD ▸ (hΦs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder : ∀ u t, HasDerivAt (fun s => Φ (u, s)) (D (u, t)) t := by
    intro u t
    have k1 : HasFDerivAt Φ (fderiv ℝ Φ (u, t)) (u, t) :=
      ((hΦs.differentiable (by simp)) (u, t)).hasFDerivAt
    have k2 : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
    rw [hD]
    exact k1.comp_hasDerivAt t k2
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Φ (u, t) ≠ 0 := fun u hu t => by
    rw [hΦ]
    exact (hcfg u hu t).gap_ne_zero
  have hΦ0 : ∀ u ∈ Icc (0 : ℝ) 1, Φ (u, 0) = gap (P 0) := fun u hu => by
    rw [hΦ]
    show gap (H u 0) = gap (P 0)
    rw [hend u hu 0 (Or.inl hδ.le)]
  have hΦ1 : ∀ u ∈ Icc (0 : ℝ) 1, Φ (u, 1) = gap (P 1) := fun u hu => by
    rw [hΦ]
    show gap (H u 1) = gap (P 1)
    rw [hend u hu 1 (Or.inr (by linarith))]
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Icc (0 : ℝ) 1 → ℂ,
      I = fun u : Icc (0 : ℝ) 1 => ∫ t in (0 : ℝ)..1, D ((u : ℝ), t) / Φ ((u : ℝ), t) :=
    ⟨_, rfl⟩
  have hIc : Continuous I := by
    have hf : Continuous (Function.uncurry fun (u : Icc (0 : ℝ) 1) (t : ℝ) =>
        D ((u : ℝ), t) / Φ ((u : ℝ), t)) := by
      have hpair : Continuous fun z : Icc (0 : ℝ) 1 × ℝ => ((z.1 : ℝ), z.2) :=
        (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      refine (hDc.comp hpair).div (hΦs.continuous.comp hpair) ?_
      rintro ⟨u, t⟩
      exact hne u u.2 t
    rw [hI]
    exact continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  have key : ∀ u : Icc (0 : ℝ) 1, Complex.exp (I u) * gap (P 0) = gap (P 1) := by
    intro u
    have k := LogIntegral.exp_integral_mul (γ := fun s => Φ ((u : ℝ), s))
      (γ' := fun s => D ((u : ℝ), s)) (fun t => hder u t)
      (hDc.comp (continuous_const.prodMk continuous_id)) (a := 0) (b := 1) (q := 0)
      (fun t _ => hne u u.2 t)
    simp only [sub_zero] at k
    rw [hΦ0 u u.2, hΦ1 u u.2] at k
    rw [hI]
    exact k
  have hP0 : gap (P 0) ≠ 0 := hΦ0 0 z0 ▸ hne 0 z0 0
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst := Complex.eq_of_forall_exp_eq_exp (f := I) (g := fun _ => I ⟨0, z0⟩) hIc
    continuous_const (fun u => mul_right_cancel₀ hP0 ((key u).trans (key _).symm))
    (x₀ := ⟨0, z0⟩) rfl
  have e : I ⟨1, z1⟩ = I ⟨0, z0⟩ := congrFun hconst _
  have w : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (Q : ℝ → Fin 2 → Block), (∀ t, H u t = Q t) →
      winding Q = I ⟨u, hu⟩ := by
    intro u hu Q hQ
    have hfun : (fun s => gap (Q s)) = fun s => Φ (u, s) := by
      funext s
      rw [hΦ, ← hQ s]
    rw [hI]
    unfold winding
    refine integral_congr fun t _ => ?_
    show deriv (fun s => gap (Q s)) t / gap (Q t) = D (u, t) / Φ (u, t)
    rw [hfun, (hder u t).deriv]
    exact congrArg (D (u, t) / ·) (congrFun hfun t)
  rw [w 0 z0 P h0, w 1 z1 P' h1, e]

/-- Homotopic paths of pairs of blocks have the same winding. -/
theorem Homotopic.winding_eq {P P' : ℝ → Fin 2 → Block} (h : Homotopic P P') :
    winding P = winding P' := by
  induction h with
  | rel _ _ h => exact h.winding_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-! ### Loose paths and concatenation -/

/-- A loose path of pairs of blocks: a family of pairs of blocks, parametrised by the real line,
whose gap is a smooth function of the time and is never zero, and which is constant near the
time `0` and before, and near the time `1` and after. Every path of configurations of two blocks
is one; the blocks of a loose path need not be disjoint. -/
structure IsLoose (P : ℝ → Fin 2 → Block) : Prop where
  contDiff : ContDiff ℝ ∞ fun t => gap (P t)
  gap_ne_zero : ∀ t, gap (P t) ≠ 0
  const_near : ∃ δ > 0, (∀ t ≤ δ, P t = P 0) ∧ ∀ t, 1 - δ ≤ t → P t = P 1

/-- A path of configurations of two blocks is a loose path. -/
theorem IsPath.isLoose {P : ℝ → Fin 2 → Block} (hP : IsPath P) : IsLoose P :=
  ⟨contDiff_gap hP.contDiff, fun t => (hP.isConfig t).gap_ne_zero, hP.const_near⟩

namespace IsLoose

variable {P Q : ℝ → Fin 2 → Block}

/-- The gap of a loose path has a derivative at every time. -/
theorem hasDerivAt (hP : IsLoose P) (t : ℝ) :
    HasDerivAt (fun s => gap (P s)) (deriv (fun s => gap (P s)) t) t :=
  ((hP.contDiff.differentiable (by simp)) t).hasDerivAt

/-- The derivative of the gap of a loose path is continuous. -/
theorem continuous_deriv (hP : IsLoose P) : Continuous (deriv fun s => gap (P s)) :=
  hP.contDiff.continuous_deriv (by simp)

/-- The logarithmic derivative of the gap of a loose path is integrable over every interval. -/
theorem intervalIntegrable (hP : IsLoose P) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv (fun s => gap (P s)) t / gap (P t)) volume a b :=
  (hP.continuous_deriv.div hP.contDiff.continuous hP.gap_ne_zero).intervalIntegrable a b

/-- Exchanging the two blocks of a loose path gives a loose path. -/
theorem swap (hP : IsLoose P) : IsLoose fun t => ![P t 1, P t 0] := by
  have e : ∀ t, gap ![P t 1, P t 0] = -gap (P t) := fun t => by
    rw [gap_eq, gap_eq]
    apply Complex.ext <;> simp
  obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
  refine ⟨?_, fun t => ?_, δ, hδ, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [e]
    exact hP.contDiff.neg
  · rw [e]
    exact neg_ne_zero.2 (hP.gap_ne_zero t)
  · simp only [h0 t ht]
  · simp only [h1 t ht]

/-- The concatenation of two loose paths, the second starting where the first ends, runs along
the first path up to a time after `1 / 2`. -/
theorem concat_eq_left (hQ : IsLoose Q) :
    ∃ ε > 0, ∀ t ≤ 1 / 2 + ε, Block.concat P Q t = P (2 * t) := by
  obtain ⟨ε, hε, h0, -⟩ := hQ.const_near
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  rw [Block.concat, h0 (2 * t - 1) (by linarith)]
  simp

/-- The concatenation of two loose paths, the second starting where the first ends, runs along
the second path from a time before `1 / 2` on. -/
theorem concat_eq_right (hP : IsLoose P) (h : P 1 = Q 0) :
    ∃ ε > 0, ∀ t, 1 / 2 - ε ≤ t → Block.concat P Q t = Q (2 * t - 1) := by
  obtain ⟨ε, hε, -, h1⟩ := hP.const_near
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  rw [Block.concat, h1 (2 * t) (by linarith), h]
  simp

/-- The concatenation of two loose paths, the second starting where the first ends, is a loose
path. -/
theorem concat (hP : IsLoose P) (hQ : IsLoose Q) (h : P 1 = Q 0) :
    IsLoose (Block.concat P Q) := by
  obtain ⟨ε, hε, hl⟩ := concat_eq_left (P := P) hQ
  obtain ⟨ε', hε', hr⟩ := concat_eq_right hP h
  obtain ⟨δ, hδ, hP0, hP1⟩ := hP.const_near
  obtain ⟨δ', hδ', hQ0, hQ1⟩ := hQ.const_near
  have m1 : min (min δ δ') 1 ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ δ') 1 ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ δ') 1 ≤ 1 := min_le_right _ _
  refine ⟨?_, fun t => ?_, min (min δ δ') 1 / 2, by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · have e : (fun t => gap (Block.concat P Q t)) =
        fun t => gap (P (2 * t)) + gap (Q (2 * t - 1)) - gap (Q 0) := by
      funext t
      simp only [gap, Block.concat, map_sub, map_add]
    rw [e]
    exact ((hP.contDiff.comp (contDiff_const.mul contDiff_id)).add
      (hQ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const
  · rcases le_total t (1 / 2) with ht | ht
    · rw [hl t (by linarith)]
      exact hP.gap_ne_zero _
    · rw [hr t (by linarith)]
      exact hQ.gap_ne_zero _
  · rw [hl t (by linarith), hl 0 (by linarith), hP0 (2 * t) (by linarith), mul_zero]
  · rw [hr t (by linarith), hr 1 (by linarith), hQ1 (2 * t - 1) (by linarith)]
    norm_num

end IsLoose

/-- The winding of a concatenation of two loose paths, the second starting where the first
ends, is the sum of their windings. -/
theorem winding_concat {P Q : ℝ → Fin 2 → Block} (hP : IsLoose P) (hQ : IsLoose Q)
    (h : P 1 = Q 0) : winding (concat P Q) = winding P + winding Q := by
  obtain ⟨ε, hε, hl⟩ := IsLoose.concat_eq_left (P := P) hQ
  obtain ⟨ε', hε', hr⟩ := IsLoose.concat_eq_right hP h
  have hR := hP.concat hQ h
  unfold winding
  rw [← integral_add_adjacent_intervals (hR.intervalIntegrable 0 (1 / 2))
    (hR.intervalIntegrable (1 / 2) 1)]
  congr 1
  · have hg : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        deriv (fun s => gap (concat P Q s)) t / gap (concat P Q t) =
          2 * (deriv (fun s => gap (P s)) (2 * t) / gap (P (2 * t))) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have e1 : (fun s => gap (concat P Q s)) =ᶠ[𝓝 t] fun s => gap (P (2 * s)) := by
        filter_upwards [Iio_mem_nhds (show t < 1 / 2 + ε by linarith [ht.2])] with s hs
        rw [hl s (le_of_lt hs)]
      have e2 : HasDerivAt (fun s => gap (P (2 * s)))
          ((2 : ℝ) • deriv (fun s => gap (P s)) (2 * t)) t :=
        HasDerivAt.scomp (g₁ := fun s => gap (P s)) (h := fun s => 2 * s) t
          (hP.hasDerivAt (2 * t)) (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
      rw [e1.deriv_eq, e2.deriv, hl t (by linarith [ht.2]), Complex.real_smul]
      push_cast
      ring
    have hsub := integral_comp_mul_left (a := 0) (b := 1 / 2)
      (fun t => deriv (fun s => gap (P s)) t / gap (P t)) (two_ne_zero (α := ℝ))
    rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hsub
    rw [integral_congr hg, intervalIntegral.integral_const_mul, hsub, Complex.real_smul]
    push_cast
    ring
  · have hg : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        deriv (fun s => gap (concat P Q s)) t / gap (concat P Q t) =
          2 * (deriv (fun s => gap (Q s)) (2 * t - 1) / gap (Q (2 * t - 1))) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have e1 : (fun s => gap (concat P Q s)) =ᶠ[𝓝 t] fun s => gap (Q (2 * s - 1)) := by
        filter_upwards [Ioi_mem_nhds (show 1 / 2 - ε' < t by linarith [ht.1])] with s hs
        rw [hr s (le_of_lt hs)]
      have e2 : HasDerivAt (fun s => gap (Q (2 * s - 1)))
          ((2 : ℝ) • deriv (fun s => gap (Q s)) (2 * t - 1)) t :=
        HasDerivAt.scomp (g₁ := fun s => gap (Q s)) (h := fun s => 2 * s - 1) t
          (hQ.hasDerivAt (2 * t - 1))
          (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1)
      rw [e1.deriv_eq, e2.deriv, hr t (by linarith [ht.1]), Complex.real_smul]
      push_cast
      ring
    have hsub := integral_comp_mul_sub (a := 1 / 2) (b := 1)
      (fun t => deriv (fun s => gap (Q s)) t / gap (Q t)) (two_ne_zero (α := ℝ)) 1
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hsub
    rw [integral_congr hg, intervalIntegral.integral_const_mul, hsub, Complex.real_smul]
    push_cast
    ring

/-- Exchanging the two blocks of a family of pairs does not change its winding. -/
theorem winding_swap (P : ℝ → Fin 2 → Block) :
    winding (fun t => ![P t 1, P t 0]) = winding P := by
  have e : (fun t => gap ![P t 1, P t 0]) = fun t => -gap (P t) := by
    funext t
    rw [gap_eq, gap_eq]
    apply Complex.ext <;> simp
  unfold winding
  refine integral_congr fun t _ => ?_
  show deriv (fun s => gap ![P s 1, P s 0]) t / gap ![P t 1, P t 0] = _
  rw [e, deriv.fun_neg, congrFun e t, neg_div_neg_eq]

/-! ### Values -/

/-- A family of pairs of blocks with a constant gap has winding zero. -/
theorem winding_eq_zero_of_gap_eq {P : ℝ → Fin 2 → Block} {z : ℂ} (h : ∀ t, gap (P t) = z) :
    winding P = 0 := by
  have e : (fun t => gap (P t)) = fun _ => z := funext h
  unfold winding
  rw [e]
  simp

/-- The winding of a family of pairs of blocks whose gap is a constant multiple of the
exponential of a smooth function `g` is the change of `g`. -/
theorem winding_eq_of_exp {P : ℝ → Fin 2 → Block} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {z : ℂ}
    (hz : z ≠ 0) (h : ∀ t, gap (P t) = z * Complex.exp (g t)) : winding P = g 1 - g 0 := by
  have e : (fun t => gap (P t)) = fun t => z * Complex.exp (g t) := funext h
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    ((hg.differentiable (by simp)) t).hasDerivAt
  have hI : ∀ t, deriv (fun s => gap (P s)) t / gap (P t) = deriv g t := by
    intro t
    rw [e, ((hd t).cexp.const_mul z).deriv, h t]
    have h1 := Complex.exp_ne_zero (g t)
    field_simp
  unfold winding
  rw [integral_congr fun t _ => hI t]
  exact integral_deriv_eq_sub (fun t _ => (hg.differentiable (by simp)) t)
    ((hg.continuous_deriv (by simp)).intervalIntegrable 0 1)

/-- The winding of a family of pairs of blocks whose gap is `(-(r sin θ), r cos θ)`, for smooth
functions `r > 0` and `θ` of the time: the change of the logarithm of `r`, plus `i` times the
change of the angle `θ`. -/
theorem winding_eq_of_polar {P : ℝ → Fin 2 → Block} {r θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ t, 0 < r t)
    (h : ∀ t, gap (P t) = ⟨-(r t * Real.sin (θ t)), r t * Real.cos (θ t)⟩) :
    winding P = ((Real.log (r 1) - Real.log (r 0) : ℝ) : ℂ) + ((θ 1 - θ 0 : ℝ) : ℂ) * Complex.I := by
  have hg : ContDiff ℝ ∞ fun t => ((Real.log (r t) : ℝ) : ℂ) + ((θ t : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (hr.log fun t => (hpos t).ne')).add
      ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)
  rw [winding_eq_of_exp hg Complex.I_ne_zero fun t => ?_]
  · push_cast
    ring
  · rw [h t, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t), Complex.exp_mul_I]
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im]

/-- The winding of a loose path whose gap, multiplied by a constant `c`, stays in the slit plane
during the time interval `[0, 1]` is the difference of the principal logarithms of `c` times the
gaps at the two ends. -/
theorem winding_eq_log_sub_log {P : ℝ → Fin 2 → Block} (hP : IsLoose P) (c : ℂ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c * gap (P t) ∈ Complex.slitPlane) :
    winding P = Complex.log (c * gap (P 1)) - Complex.log (c * gap (P 0)) := by
  have k := LogIntegral.integral_eq_log_sub_log (γ := fun s => gap (P s))
    (γ' := deriv fun s => gap (P s)) hP.hasDerivAt hP.continuous_deriv (a := 0) (b := 1) (q := 0)
    (c := c) (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simpa using h t ht)
  simpa [winding] using k

/-- The principal logarithms of `i / 2` and of `-i / 2` differ by `π i`. -/
theorem log_half_I_sub_log_neg_half_I :
    Complex.log ⟨0, 1 / 2⟩ - Complex.log ⟨0, -(1 / 2)⟩ = Real.pi * Complex.I := by
  have e1 : (⟨0, 1 / 2⟩ : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have e2 : (⟨0, -(1 / 2)⟩ : ℂ) = ((1 / 2 : ℝ) : ℂ) * -Complex.I := by
    apply Complex.ext <;> simp
  rw [e1, e2, Complex.log_ofReal_mul (by norm_num) Complex.I_ne_zero,
    Complex.log_ofReal_mul (by norm_num) (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_I,
    Complex.log_neg_I]
  ring

/-- A loose path along which the second block passes from above the first to below it, in the
second coordinate, on the side of smaller first coordinate, has winding `π i`: the gap goes
from `i / 2` to `-i / 2` and is never on the closed positive real half-line. -/
theorem winding_eq_pi_mul_I {P : ℝ → Fin 2 → Block} (hP : IsLoose P)
    (h0 : gap (P 0) = ⟨0, 1 / 2⟩) (h1 : gap (P 1) = ⟨0, -(1 / 2)⟩)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (gap (P t)).re < 0 ∨ (gap (P t)).im ≠ 0) :
    winding P = Real.pi * Complex.I := by
  rw [winding_eq_log_sub_log hP (-1) fun t ht => ?_, h0, h1, ← log_half_I_sub_log_neg_half_I]
  · congr 2 <;> apply Complex.ext <;> simp
  · rw [Complex.mem_slitPlane_iff]
    rcases h t ht with k | k
    · exact Or.inl (by simpa using k)
    · exact Or.inr (by simpa using k)

/-- A loose path along which the second block passes from above the first to below it, in the
second coordinate, on the side of larger first coordinate, has winding `-π i`: the gap goes
from `i / 2` to `-i / 2` and is never on the closed negative real half-line. -/
theorem winding_eq_neg_pi_mul_I {P : ℝ → Fin 2 → Block} (hP : IsLoose P)
    (h0 : gap (P 0) = ⟨0, 1 / 2⟩) (h1 : gap (P 1) = ⟨0, -(1 / 2)⟩)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (gap (P t)).re ∨ (gap (P t)).im ≠ 0) :
    winding P = -(Real.pi * Complex.I) := by
  rw [winding_eq_log_sub_log hP 1 fun t ht => ?_, h0, h1, ← log_half_I_sub_log_neg_half_I]
  · simp
  · rw [Complex.mem_slitPlane_iff]
    simpa using h t ht

/-- The gap of the two halves `y < 1 / 2` and `y > 1 / 2` of the square, carried by a block
`m`, is half the image under `m` of the second coordinate direction. -/
theorem gap_comp_halves (m : Block) :
    gap ![m.comp (rect 0 1 0 (1 / 2)), m.comp (rect 0 1 (1 / 2) (1 / 2))] =
      ⟨m.2.2.1 / 2, m.2.2.2 / 2⟩ := by
  rw [gap_eq]
  apply Complex.ext <;> simp [comp, app, lin, rect] <;> ring

/-- The gap of a block placed into the half `y < 1 / 2` and into the half `y > 1 / 2` of the
square is half the second coordinate direction. -/
theorem gap_halves_comp (m : Block) :
    gap ![(rect 0 1 0 (1 / 2)).comp m, (rect 0 1 (1 / 2) (1 / 2)).comp m] = ⟨0, 1 / 2⟩ := by
  rw [gap_eq]
  apply Complex.ext <;> simp [comp, app, lin, rect]

/-! ### Reading a path of blocks off its tube -/

/-- Two blocks that agree on the open unit square are equal. -/
theorem eq_of_app_eq {m m' : Block} (h : ∀ p ∈ openSquare, m.app p = m'.app p) : m = m' := by
  have hm : ∀ x y : ℝ, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → ((x, y) : ℝ × ℝ) ∈ openSquare :=
    fun x y hx hy => by
      simp only [openSquare, mem_prod]
      exact ⟨hx, hy⟩
  have h1 := h (1 / 4, 1 / 4) (hm _ _ (by norm_num) (by norm_num))
  have h2 := h (1 / 2, 1 / 4) (hm _ _ (by norm_num) (by norm_num))
  have h3 := h (1 / 4, 1 / 2) (hm _ _ (by norm_num) (by norm_num))
  obtain ⟨⟨o1, o2⟩, ⟨u1, u2⟩, ⟨v1, v2⟩⟩ := m
  obtain ⟨⟨o1', o2'⟩, ⟨u1', u2'⟩, ⟨v1', v2'⟩⟩ := m'
  simp only [app, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at h1 h2 h3
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  obtain ⟨c1, c2⟩ := h3
  have e1 : u1 = u1' := by linarith
  have e2 : u2 = u2' := by linarith
  have e3 : v1 = v1' := by linarith
  have e4 : v2 = v2' := by linarith
  have e5 : o1 = o1' := by subst e1 e3; linarith
  have e6 : o2 = o2' := by subst e2 e4; linarith
  subst e1 e2 e3 e4 e5 e6
  rfl

variable {C : Type u} [Category.{v} C]

/-- The points of the figure of vertical ribbons over a boundary carried along a path of blocks:
the points of the boundary, moved at each height by the block of that height. -/
theorem image_fst_cylinder_map_tube (A : Boundary C) (P : ℝ → Block) :
    (fun z => z.1) '' (A.cylinder.map (tube P)).1 =
      {q | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1,
        q = (((P t).app a.1).1, ((P t).app a.1).2, t)} := by
  ext q
  simp only [Figure.map, Boundary.cylinder, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩

/-- The tube over a boundary with one point determines the path of blocks at that point, at
every height of the cube. -/
theorem app_eq_of_cylinder_map_tube_eq {p : ℝ × ℝ} (hp : p ∈ openSquare) (X : C) (d : Bool)
    {P Q : ℝ → Block}
    (h : ((Boundary.point p hp X d).cylinder.map (tube Q)).1 =
      ((Boundary.point p hp X d).cylinder.map (tube P)).1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P t).app p = (Q t).app p := by
  have h1 := congrArg (fun s => (fun z => z.1) '' s) h
  simp only [image_fst_cylinder_map_tube] at h1
  have h2 : ((((Q t).app p).1, ((Q t).app p).2, t) : ℝ × ℝ × ℝ) ∈
      {q : ℝ × ℝ × ℝ | ∃ a ∈ (Boundary.point p hp X d).pts, ∃ t ∈ Icc (0 : ℝ) 1,
        q = (((Q t).app a.1).1, ((Q t).app a.1).2, t)} :=
    ⟨(p, (1, 0), X, d), rfl, t, ht, rfl⟩
  rw [h1] at h2
  obtain ⟨a, ha, t', -, e⟩ := h2
  have ea : a = (p, (1, 0), X, d) := ha
  subst ea
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst e3
  exact (Prod.ext e1 e2).symm

/-- If, for all boundaries `A` and `B`, the tubes over `A` along `Q₀` and over `B` along `Q₁`
make up the same figure as the tubes over `A` along `P₀` and over `B` along `P₁`, then the paths
agree at every height of the cube. -/
theorem eq_of_cylinder_map_tube_sup_eq (X : C) {P₀ P₁ Q₀ Q₁ : ℝ → Block}
    (h : ∀ A B : Boundary C, A.cylinder.map (tube Q₀) ⊔ B.cylinder.map (tube Q₁) =
      A.cylinder.map (tube P₀) ⊔ B.cylinder.map (tube P₁)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P₀ t = Q₀ t ∧ P₁ t = Q₁ t := by
  obtain ⟨E, hE⟩ : ∃ E : Boundary C, E.pts = ∅ :=
    ⟨⟨∅, Set.finite_empty, by simp, by simp, by simp⟩, rfl⟩
  have hnil : ∀ R : ℝ → Block, (E.cylinder.map (tube R)).1 = ∅ := by
    intro R
    simp [Figure.map, Boundary.cylinder, hE]
  refine ⟨eq_of_app_eq fun p hp => ?_, eq_of_app_eq fun p hp => ?_⟩
  · have k := congrArg Prod.fst (h (Boundary.point p hp X true) E)
    simp only [Prod.fst_sup, sup_eq_union, hnil, union_empty] at k
    exact app_eq_of_cylinder_map_tube_eq hp X true k ht
  · have k := congrArg Prod.fst (h E (Boundary.point p hp X true))
    simp only [Prod.fst_sup, sup_eq_union, hnil, empty_union] at k
    exact app_eq_of_cylinder_map_tube_eq hp X true k ht

end Block

end RibbonGraphB

end
