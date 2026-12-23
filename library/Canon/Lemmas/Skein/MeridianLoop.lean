/-
A loop around the standard trivial arc of the thickened half-plane.
-/
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.InterleavedArcs
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A loop around the standard trivial arc

In the coordinates `(log (4 x₀), x₁, h)` of the open half-plane times the line, the circle
`log (4 x₀) = 3/4 cos θ`, `x₁ = 0`, `h = 1/2 + 3/4 sin θ` goes once around the standard trivial
arc (`Skein.returnTangle`).  A band around it is a loop which misses the arc and the boundary.

The continuous function `Skein.meridianFunction` vanishes only on the core of the loop.  Along
the middle line of the arc, closed up in the boundary plane, it winds once around `0`, so it has
no continuous logarithm there.

## Main definitions and statements

* `Skein.meridianLoop L`, `Skein.meridianArcTangle μ ν`: the loop, and the loop with the arc.
* `Skein.meridianFunction`, `Skein.meridianFunction_ne_zero`.
* `Skein.not_exists_log_meridianFunction`: no continuous logarithm along the middle line of the
  arc agrees at both ends with the one in the boundary plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open HalfPlaneBand (halfPlaneBall)

/-- The change of coordinates carrying the standard vertical cylinder around the standard trivial
arc. -/
def meridianCoord (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.log (1 / 4) + p 0 / 2, p 2 / 10, 1 / 2 + p 1 / 2]

/-- The inverse of `meridianCoord`. -/
def meridianCoordInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (q 0 - Real.log (1 / 4)), 2 * (q 2 - 1 / 2), 10 * q 1]

/-- The map `meridianCoord` is smooth. -/
theorem contDiff_meridianCoord : ContDiff ℝ ∞ meridianCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [meridianCoord] <;> first
    | exact contDiff_const.add ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).div_const 2)
    | exact (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).div_const 10
    | exact contDiff_const.add ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))).div_const 2)

/-- The map `meridianCoordInv` is a left inverse of `meridianCoord`. -/
theorem meridianCoordInv_meridianCoord (p : EuclideanSpace ℝ (Fin 3)) :
    meridianCoordInv (meridianCoord p) = p := by
  ext i
  fin_cases i <;> simp [meridianCoordInv, meridianCoord] <;> ring

/-- The differential of `meridianCoord` is injective everywhere. -/
theorem injective_fderiv_meridianCoord (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ meridianCoord p) := by
  have hd : DifferentiableAt ℝ meridianCoordInv (meridianCoord p) := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => 2 * (q 0 - Real.log (1 / 4))) (meridianCoord p)
      fun_prop
    · change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => 2 * (q 2 - 1 / 2)) (meridianCoord p)
      fun_prop
    · change DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 3) => 10 * q 1) (meridianCoord p)
      fun_prop
  have hc := fderiv_comp p hd (contDiff_meridianCoord.differentiable (by simp) p)
  rw [show meridianCoordInv ∘ meridianCoord = id from funext meridianCoordInv_meridianCoord,
    fderiv_id] at hc
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, hvw]

/-- The band around the trivial arc is an embedded annulus of the thickened half-plane. -/
theorem isBandFamily_meridianLoop :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun (_ : Fin 1) (p : ℝ × ℝ) =>
        halfPlaneBall (meridianCoord (tiltedBand (Real.pi / 2) p))) := by
  have h1 : IsBandFamily (𝓡 3)
      (fun (_ : Fin 1) (p : ℝ × ℝ) => meridianCoord (tiltedBand (Real.pi / 2) p)) :=
    (isBandFamily_tiltedBand _).comp_of_injOn (J := 𝓡 3) contDiff_meridianCoord.contMDiff
      (Function.LeftInverse.injective meridianCoordInv_meridianCoord).injOn
      (fun x _ => by
        rw [mfderiv_eq_fderiv]
        exact injective_fderiv_meridianCoord x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  exact h1.comp_of_preserves HalfPlaneBand.isOrientedBall_halfPlaneBall.1
    HalfPlaneBand.injective_halfPlaneBall HalfPlaneBand.isOrientedBall_halfPlaneBall.2.1

variable (L : Type*)

/-- The loop around the standard trivial arc, as a stated tangle without ends. -/
def meridianLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L isBandFamily_meridianLoop

/-- The loop has no ends. -/
theorem meridianLoop_ends (l : L) : (meridianLoop L).1.2 l = ∅ := rfl

variable {L}

/-- The points of the loop. -/
theorem mem_meridianLoop_bands (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ (meridianLoop L).1.1 ↔ ∃ s t : ℝ, |t| ≤ 1 ∧
      q.1.1 0 = Real.exp (3 / 4 * Real.cos (2 * Real.pi * s)) / 4 ∧ q.1.1 1 = t / 20 ∧
        q.2 = 1 / 2 + 3 / 4 * Real.sin (2 * Real.pi * s) := by
  have e : ∀ s t : ℝ,
      (halfPlaneBall (meridianCoord (tiltedBand (Real.pi / 2) (s, t)))).1.1 0 =
          Real.exp (3 / 4 * Real.cos (2 * Real.pi * s)) / 4 ∧
        (halfPlaneBall (meridianCoord (tiltedBand (Real.pi / 2) (s, t)))).1.1 1 = t / 20 ∧
        (halfPlaneBall (meridianCoord (tiltedBand (Real.pi / 2) (s, t)))).2 =
          1 / 2 + 3 / 4 * Real.sin (2 * Real.pi * s) := by
    intro s t
    simp only [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart, meridianCoord, tiltedBand,
      HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
    simp [Real.exp_add, Real.exp_neg, Real.exp_log]
    refine ⟨?_, by ring, by ring⟩
    rw [max_eq_left (by positivity)]
    ring_nf
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨s, t, ht, e s t⟩
  · rintro ⟨s, t, ht, h0, h1, h2⟩
    obtain ⟨e0, e1, e2⟩ := e s t
    exact ⟨0, s, t, ht, Prod.ext (halfPlane_ext (e0.trans h0.symm) (e1.trans h1.symm))
      (e2.trans h2.symm)⟩

/-- The loop misses the standard trivial arc. -/
theorem disjoint_meridianLoop {L' : Type*} (μ ν : L') :
    Disjoint (meridianLoop L).1.1 (returnTangle μ ν).1.1 := by
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨s, t, ht, h0, h1, h2⟩ := (mem_meridianLoop_bands q).1 hq
  rw [returnTangle_bands] at hq'
  obtain ⟨hp, hh⟩ := hq'
  rw [h0, h1] at hp
  rw [h2, h1] at hh
  rw [abs_le] at ht hh
  set c := Real.cos (2 * Real.pi * s)
  set d := Real.sin (2 * Real.pi * s)
  have hcd : d ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have he : Real.exp (3 / 4 * c) = 1 - (t / 20) ^ 2 := by linarith
  have hlo : 3 / 4 * c ≤ 0 := by
    rw [← Real.exp_le_one_iff, he]
    nlinarith
  have hhi : -(1 / 100) ≤ 3 / 4 * c := by
    have hu : 0 < 1 - (t / 20) ^ 2 := by nlinarith
    have h := Real.one_sub_inv_le_log_of_pos hu
    rw [← he, Real.log_exp] at h
    have hi : (1 - (t / 20) ^ 2)⁻¹ ≤ 1 + 1 / 100 := by
      rw [inv_le_iff_one_le_mul₀ hu]
      nlinarith
    rw [he] at h
    linarith
  nlinarith [hh.1, hh.2]

/-- The bands of the loop and of the standard trivial arc, put together, are a boundary tangle. -/
theorem isTangleParam_meridianArc :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Fin.append
        (fun (_ : Fin 1) (p : ℝ × ℝ) =>
          halfPlaneBall (meridianCoord (tiltedBand (Real.pi / 2) p)))
        (fun i : Fin 0 => i.elim0))
      (Fin.append (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 =>
          verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4))) := by
  refine TangleStack.isTangleParam_append_of_disjoint
    (isTangleParam_of_isBandFamily isBandFamily_meridianLoop _) isTangleParam_returnArc ?_ ?_
  · rw [bandSystemSet_fin_zero_right]
    exact disjoint_meridianLoop (L := Unit) () () |>.mono_right fun p hp => hp
  · intro p hp q _ hpb _
    rw [bandSystemSet_fin_zero_right] at hp
    obtain ⟨i, s, t, ht, rfl⟩ := hp
    exact absurd hpb ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isBandFamily_meridianLoop.2.2.2.2 i s t ht))

/-- The loop together with the standard trivial arc, with the label `μ` on the higher and `ν` on
the lower end of the arc, as a stated tangle. -/
def meridianArcTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨((meridianLoop L).1.1 ∪ (returnTangle μ ν).1.1, (returnTangle μ ν).1.2),
    ⟨1 + 0, 0 + 1, _, _,
      Fin.append (fun i : Fin 0 => i.elim0) (fun _ b => bif b then ν else μ),
      isTangleParam_meridianArc, by
        rw [TangleStack.bandSystemSet_append, bandSystemSet_fin_zero_right]
        rfl,
      funext fun l => by
        rw [TangleStack.bandEnds_append, bandEnds_fin_zero, empty_union]
        rfl⟩⟩

/-! ### The winding of the arc around the loop -/

/-- A continuous function of the points of the thickened half-plane vanishing only on the core of
the loop. -/
def meridianFunction (p : EuclideanHalfSpace 2 × ℝ) : ℂ :=
  ⟨Real.log (4 * max (p.1.1 0) (1 / 20)) ^ 2 + (p.2 - 1 / 2) ^ 2 - 9 / 16, p.1.1 1⟩

/-- The function `meridianFunction` is continuous. -/
theorem continuous_meridianFunction : Continuous meridianFunction := by
  have hl : Continuous fun p : EuclideanHalfSpace 2 × ℝ =>
      Real.log (4 * max (p.1.1 0) (1 / 20)) :=
    Continuous.log (by fun_prop) fun p => ne_of_gt (by
      have := le_max_right (p.1.1 0) (1 / 20 : ℝ)
      linarith)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((hl.pow 2).add ((continuous_snd.sub continuous_const).pow 2)).sub continuous_const).prodMk
      (show Continuous fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 1 by fun_prop))

/-- Near the boundary plane the function has positive real part. -/
theorem re_meridianFunction_pos {p : EuclideanHalfSpace 2 × ℝ} (hp : p.1.1 0 ≤ 1 / 20) :
    0 < (meridianFunction p).re := by
  have h1 : Real.log (4 * max (p.1.1 0) (1 / 20)) = -Real.log 5 := by
    rw [max_eq_right hp, ← Real.log_inv]
    norm_num
  have h2 : (1 : ℝ) ≤ Real.log 5 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_three]
  change 0 < Real.log (4 * max (p.1.1 0) (1 / 20)) ^ 2 + (p.2 - 1 / 2) ^ 2 - 9 / 16
  rw [h1]
  nlinarith [sq_nonneg (p.2 - 1 / 2)]

/-- The function vanishes only on the loop. -/
theorem meridianFunction_ne_zero {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∉ (meridianLoop L).1.1) :
    meridianFunction p ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  by_cases hlow : p.1.1 0 ≤ 1 / 20
  · exact (re_meridianFunction_pos hlow).ne' (by simpa using hre)
  simp only [meridianFunction, Complex.zero_re, Complex.zero_im] at hre him
  rw [max_eq_left (not_le.1 hlow).le] at hre
  set z : ℂ := ⟨Real.log (4 * p.1.1 0), p.2 - 1 / 2⟩ with hz
  have hn : ‖z‖ = 3 / 4 := by
    rw [Complex.norm_def, Complex.normSq_apply, hz]
    rw [show Real.log (4 * p.1.1 0) * Real.log (4 * p.1.1 0) + (p.2 - 1 / 2) * (p.2 - 1 / 2) =
      (3 / 4) ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
  have e0 := Complex.norm_mul_cos_arg z
  have e1 := Complex.norm_mul_sin_arg z
  rw [hn, hz] at e0 e1
  have e : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  refine hp ((mem_meridianLoop_bands p).2 ⟨Complex.arg z / (2 * Real.pi), 0, by simp, ?_, ?_, ?_⟩)
  · rw [e, e0, Real.exp_log (by linarith [not_le.1 hlow])]
    ring
  · rw [him]
    ring
  · rw [e, e1]
    ring

/-- The middle line of the standard trivial arc. -/
def returnLine (t : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (HalfPlaneBand.pt (t * (1 - t)) (2 * t - 1), 1 - t)

/-- The middle line is continuous. -/
theorem continuous_returnLine : Continuous returnLine :=
  ((𝓡∂ 2).continuous_symm.comp (by fun_prop)).prodMk (by fun_prop)

/-- The middle line lies on the standard trivial arc. -/
theorem returnLine_mem {L' : Type*} (μ ν : L') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    returnLine t ∈ (returnTangle μ ν).1.1 := by
  rw [returnTangle_bands]
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  constructor
  · simp only [returnLine, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one, max_eq_left h0]
    ring
  · simp only [returnLine, HalfPlaneBand.pt_val_one]
    rw [show 1 - t - (1 - (2 * t - 1)) / 2 = 0 by ring, abs_zero]
    norm_num

/-- **The arc winds around the loop.**  No continuous logarithm of `meridianFunction` along the
middle line of the arc takes at both ends the values of the principal logarithm, which is the
continuous logarithm of the boundary plane. -/
theorem not_exists_log_meridianFunction :
    ¬∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (l t) = meridianFunction (returnLine t)) ∧
      l 0 = Complex.log (meridianFunction (returnLine 0)) ∧
      l 1 = Complex.log (meridianFunction (returnLine 1)) := by
  rintro ⟨l, hl, hexp, h0, h1⟩
  have hy : ∀ t, (meridianFunction (returnLine t)).im = 2 * t - 1 := fun t => by
    simp [meridianFunction, returnLine, HalfPlaneBand.pt_val_one]
  have hi : ContinuousOn (fun t => (l t).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hl
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp (l t).re * Real.sin (l t).im = 2 * t - 1 := fun t ht => by
    rw [← hy t, ← hexp t ht, Complex.exp_im]
  have hmid : (meridianFunction (returnLine (1 / 2))).re < 0 := by
    simp [meridianFunction, returnLine, HalfPlaneBand.pt_val_zero]
    norm_num
  have hpi := Real.pi_pos
  have hneg : (l 0).im < 0 := by
    rw [h0, Complex.log_im, Complex.arg_neg_iff, hy]
    norm_num
  have hpos : 0 < (l 1).im := by
    rw [h1, Complex.log_im]
    rcases (Complex.arg_nonneg_iff.2 (show 0 ≤ (meridianFunction (returnLine 1)).im by
      rw [hy]; norm_num)).lt_or_eq with h | h
    · exact h
    · have := (Complex.arg_eq_zero_iff.1 h.symm).2
      rw [hy] at this
      norm_num at this
  have hle : (l (1 / 2)).im ≤ 0 := by
    by_contra hc
    obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hi.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨hneg, not_le.1 hc⟩
    have h := hsin t ⟨ht.1.le, by linarith [ht.2]⟩
    rw [show (l t).im = 0 from hz, Real.sin_zero, mul_zero] at h
    linarith [ht.2]
  have hge : 0 ≤ (l (1 / 2)).im := by
    by_contra hc
    obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (hi.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨not_le.1 hc, hpos⟩
    have h := hsin t ⟨by linarith [ht.1], ht.2.le⟩
    rw [show (l t).im = 0 from hz, Real.sin_zero, mul_zero] at h
    linarith [ht.1]
  have h := congrArg Complex.re (hexp (1 / 2) ⟨by norm_num, by norm_num⟩)
  rw [Complex.exp_re, le_antisymm hle hge, Real.cos_zero, mul_one] at h
  linarith [Real.exp_pos (l (1 / 2)).re]

end Skein
