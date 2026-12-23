/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FrameSign.Chart
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold

/-!
# The frames along a strand of a crossing in a chart

A strand of the standard crossing (`Skein.KauffmanSphere.boxStrand`) crosses the box of the
crossing from a face to the opposite one, over or under the other strand: it is the flat strip
along an axis, lifted or lowered by the hill of the crossing.  Seen through a chart `φ` of a
parallelized manifold, the frames of the strand along its core have the same sign as the frames
of the flat strip: scaling the hill down to `0` deforms the first to the second, and fixes the
frames at the two ends, where the hill and its slope vanish.  So the sign of the frames along a
strand does not see whether the strand passes over or under.

## Main results

* `Skein.FrameSign.IsParallelization.bandFrame_boxStrand`: the frame of a strand in a chart, in
  terms of the lengthwise and transverse directions of the strand.
* `Skein.FrameSign.IsParallelization.seg_bandFrame_boxStrand`: the sign of the frames along a
  strand in a chart is the sign of the frames of the pair of horizontal directions of its axis
  along the straight segment through the box.
* `Skein.FrameSign.IsParallelization.seg_bandFrame_chartStripM_boxStrand`: the same for the
  piece of a closed cut which is a strand run through with its change of parameter and with a
  change of speed.
-/

open scoped Manifold ContDiff
open Matrix Set Real Function

noncomputable section

namespace Skein.FrameSign

open KauffmanSphere

/-- The horizontal unit vector at the angle `(d + 2) π / 2` is the opposite of the `d`-th
axis: the direction in which the strand through the face `d` runs. -/
theorem planeDir_axis (d : Fin 4) :
    planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2)) = !₂[-(axis d).1, -(axis d).2, 0] := by
  have h0 : (2 : ℝ) * (π / 2) = π := by ring
  have h1 : ((1 : ℝ) + 2) * (π / 2) = π / 2 + π := by ring
  have h2 : ((2 : ℝ) + 2) * (π / 2) = 0 + 2 * π := by ring
  have h3 : ((3 : ℝ) + 2) * (π / 2) = π / 2 + 2 * π := by ring
  fin_cases d
  · simp [planeDir, axis, h0]
  · simp [planeDir, axis, h1, cos_add, sin_add]
  · simp [planeDir, axis, h2]
  · simp [planeDir, axis, h3]

/-- The horizontal unit vector at the angle `(d + 2) π / 2 + π / 2` is the direction across the
strand through the face `d`. -/
theorem planeDir_axis_add (d : Fin 4) :
    planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2) + π / 2) = !₂[(axis d).2, -(axis d).1, 0] := by
  have h := planeDir_axis d
  have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hs := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simp only [planeDir] at hc hs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc hs
  rw [planeDir, cos_add_pi_div_two, sin_add_pi_div_two, hc, hs, neg_neg]

/-- The direction along a strand and the direction across it are independent, whatever the slope
of the strand. -/
theorem linearIndependent_strandDir (d : Fin 4) (h : ℝ) :
    LinearIndependent ℝ ![(!₂[-(axis d).1, -(axis d).2, h] : EuclideanSpace ℝ (Fin 3)),
      !₂[(axis d).2, -(axis d).1, 0]] := by
  have hn : (axis d).1 * (axis d).1 + (axis d).2 * (axis d).2 = 1 := by
    fin_cases d <;> simp [axis]
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h0 : α * -(axis d).1 + β * (axis d).2 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hαβ
  have h1 : α * -(axis d).2 + β * -(axis d).1 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hαβ
  have hα : α = 0 := by linear_combination (-α) * hn - (axis d).1 * h0 - (axis d).2 * h1
  have hβ : β = 0 := by linear_combination (-β) * hn + (axis d).2 * h0 - (axis d).1 * h1
  exact ⟨hα, hβ⟩

/-- The derivative of a strand of the crossing along its length, for a change `u` of the
lengthwise parameter: the opposite of the axis of the strand, lifted by the slope of the hill,
times the speed of `u`. -/
theorem hasDerivAt_boxStrand_fst (d : Fin 4) {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => boxStrand d (u s, t))
      (u' • (!₂[-(axis d).1, -(axis d).2, (-1) ^ (d : ℕ) * deriv hill (u x)] : E3)) x := by
  have hh : HasDerivAt (fun s => hill (u s)) (deriv hill (u x) * u') x :=
    ((contDiff_hill.differentiable (by simp)).differentiableAt.hasDerivAt).comp x hu
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact ((hu.neg.mul_const (axis d).1).add_const (t / 4 * (axis d).2)).congr_deriv (by simp)
  · exact ((hu.neg.mul_const (axis d).2).sub_const (t / 4 * (axis d).1)).congr_deriv (by simp)
  · exact (hh.const_mul ((-1) ^ (d : ℕ))).congr_deriv (by simp; ring)

/-- The derivative of a strand of the crossing across its width: a quarter of the axis of the
strand turned by a quarter turn. -/
theorem hasDerivAt_boxStrand_snd (d : Fin 4) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => boxStrand d (r, s))
      ((1 / 4 : ℝ) • (!₂[(axis d).2, -(axis d).1, 0] : E3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact ((((hasDerivAt_id t).div_const 4).mul_const (axis d).2).const_add
      (-r * (axis d).1)).congr_deriv (by simp)
  · exact ((((hasDerivAt_id t).div_const 4).mul_const (axis d).1).const_sub
      (-r * (axis d).2)).congr_deriv (by simp)
  · exact (hasDerivAt_const t ((-1) ^ (d : ℕ) * hill r)).congr_deriv (by simp)

/-- The two partial derivatives of a strand of the crossing run through with a change `u` of
its lengthwise parameter. -/
theorem fderiv_boxStrand_comp (d : Fin 4) {u : ℝ → ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x)
    (t : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2)) (x, t) (1, 0) =
        deriv u x • (!₂[-(axis d).1, -(axis d).2, (-1) ^ (d : ℕ) * deriv hill (u x)] : E3) ∧
      fderiv ℝ (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2)) (x, t) (0, 1) =
        (1 / 4 : ℝ) • (!₂[(axis d).2, -(axis d).1, 0] : E3) := by
  have hS : DifferentiableAt ℝ (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2)) (x, t) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := boxStrand d) (f := fun q : ℝ × ℝ => (u q.1, q.2)) (x, t)
      ((contDiff_boxStrand d).differentiable (by simp)).differentiableAt
      ((hu.comp (x, t) differentiableAt_fst).prodMk differentiableAt_snd)
  constructor
  · refine HasDerivAt.unique (hS.hasFDerivAt.hasLineDerivAt (1, 0)) ?_
    have hu0 : HasDerivAt u (deriv u x) (x + 0) := by
      rw [add_zero]
      exact hu.hasDerivAt
    have h := (hasDerivAt_boxStrand_fst d hu0 t).comp_const_add x 0
    rw [add_zero] at h
    have hfun : (fun s : ℝ => (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2))
        ((x, t) + s • ((1 : ℝ), (0 : ℝ)))) = fun s => boxStrand d (u (x + s), t) := by
      funext s
      simp
    rw [hfun]
    exact h
  · refine HasDerivAt.unique (hS.hasFDerivAt.hasLineDerivAt (0, 1)) ?_
    have h := (hasDerivAt_boxStrand_snd d (u x) (t + 0)).comp_const_add t 0
    have hfun : (fun s : ℝ => (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2))
        ((x, t) + s • ((0 : ℝ), (1 : ℝ)))) = fun s => boxStrand d (u x, t + s) := by
      funext s
      simp
    rw [hfun]
    exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}

/-- **The frame of a strand in a chart.**  The frame at a point of the strand of the crossing
through the face `d`, run through with a change `u` of positive speed of its lengthwise
parameter and seen through a differentiable map `φ`, is the frame that the parallelization gives
to the direction of the strand, the opposite of its axis lifted by the slope of the hill, and to
the direction across it. -/
theorem IsParallelization.bandFrame_boxStrand (hτ : IsParallelization J τ)
    (hφ : MDifferentiable 𝓘(ℝ, E3) J φ) (d : Fin 4) {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hu' : 0 < deriv u x) (t : ℝ) :
    bandFrame J τ (fun q : ℝ × ℝ => φ (boxStrand d (u q.1, q.2))) (x, t) =
      chartFrame J τ φ (boxStrand d (u x, t))
        !₂[-(axis d).1, -(axis d).2, (-1) ^ (d : ℕ) * deriv hill (u x)]
        !₂[(axis d).2, -(axis d).1, 0] := by
  have hS : DifferentiableAt ℝ (fun q : ℝ × ℝ => boxStrand d (u q.1, q.2)) (x, t) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := boxStrand d) (f := fun q : ℝ × ℝ => (u q.1, q.2)) (x, t)
      ((contDiff_boxStrand d).differentiable (by simp)).differentiableAt
      ((hu.comp (x, t) differentiableAt_fst).prodMk differentiableAt_snd)
  rw [bandFrame_chart_comp (S := fun q : ℝ × ℝ => boxStrand d (u q.1, q.2)) (hφ _) hS,
    (fderiv_boxStrand_comp d hu t).1, (fderiv_boxStrand_comp d hu t).2, chartFrame, chartFrame,
    hτ.chartVec_smul, hτ.chartVec_smul]
  have h := flagFrame_smul_add
    (chartVec J τ φ (boxStrand d (u x, t))
      !₂[-(axis d).1, -(axis d).2, (-1) ^ (d : ℕ) * deriv hill (u x)])
    (chartVec J τ φ (boxStrand d (u x, t)) !₂[(axis d).2, -(axis d).1, 0]) hu' 0
    (by norm_num : (0 : ℝ) < 1 / 4)
  rwa [zero_smul, zero_add] at h

/-- **The sign of the frames along a strand of a crossing.**  Let `φ` be a smooth map of `ℝ³`
into a parallelized manifold whose differential is injective on the standard ball, and let the
strand of the standard crossing through the face `d` be run through with a change `u` of
positive speed of its lengthwise parameter, from `u a = -5/2` to `u b = 5/2`: from the face `d`
of the box of the crossing to the opposite face.  The frames of the strand along its core have
the sign of the frames that the parallelization gives, along the straight segment through the
box, to the pair of horizontal directions at the angles `(d + 2) π / 2` and `(d + 3) π / 2`: the
direction of the strand and the direction across it.  Scaling the hill of the strand down to `0`
deforms the first curve of frames to the second; the frames at the two ends do not move, since
the hill and its slope vanish there. -/
theorem IsParallelization.seg_bandFrame_boxStrand (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) J φ p)) (d : Fin 4) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : ∀ x, 0 < deriv u x) {a b : ℝ} (hab : a ≤ b)
    (hua : u a = -(5 / 2)) (hub : u b = 5 / 2) :
    seg (fun x => bandFrame J τ (fun q : ℝ × ℝ => φ (boxStrand d (u q.1, q.2))) (x, 0)) a b =
      seg (fun x => chartFrame J τ φ (flatEnd (axis d) (-u x) 0)
        (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2)))
        (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2) + π / 2))) a b := by
  set G : ℝ × ℝ → Frame := fun q => chartFrame J τ φ
    !₂[-u q.1 * (axis d).1, -u q.1 * (axis d).2, (1 - q.2) * ((-1) ^ (d : ℕ) * hill (u q.1))]
    !₂[-(axis d).1, -(axis d).2, (1 - q.2) * ((-1) ^ (d : ℕ) * deriv hill (u q.1))]
    !₂[(axis d).2, -(axis d).1, 0] with hGdef
  have hmono : StrictMono u := strictMono_of_deriv_pos hu'
  have hucont : Continuous u := hu.continuous
  have hhill : Continuous (deriv hill) := contDiff_hill.continuous_deriv (by simp)
  have hvec : ∀ {f g h : ℝ × ℝ → ℝ}, Continuous f → Continuous g → Continuous h →
      Continuous fun q => (!₂[f q, g q, h q] : E3) := by
    intro f g h hf hg hh
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  have hu1 : Continuous fun q : ℝ × ℝ => u q.1 := hucont.comp continuous_fst
  have hG : ContinuousOn G (uIcc a b ×ˢ uIcc (0 : ℝ) 1) := by
    refine hτ.continuousOn_chartFrame hφ ?_ ?_ continuousOn_const ?_ ?_
    · exact (hvec (hu1.neg.mul continuous_const) (hu1.neg.mul continuous_const)
        ((continuous_const.sub continuous_snd).mul
          (continuous_const.mul (contDiff_hill.continuous.comp hu1)))).continuousOn
    · exact (hvec continuous_const continuous_const
        ((continuous_const.sub continuous_snd).mul
          (continuous_const.mul (hhill.comp hu1)))).continuousOn
    · rintro ⟨x, c⟩ ⟨hx, hc⟩
      rw [uIcc_of_le hab] at hx
      rw [uIcc_of_le zero_le_one] at hc
      have h1 : -(5 / 2) ≤ u x := hua ▸ hmono.monotone hx.1
      have h2 : u x ≤ 5 / 2 := hub ▸ hmono.monotone hx.2
      have h3 : |(1 - c) * ((-1) ^ (d : ℕ) * hill (u x))| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (hill_nonneg _)]
        have h4 : |1 - c| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hc.1, hc.2]
        calc |1 - c| * hill (u x) ≤ 1 * 1 :=
              mul_le_mul h4 (hill_le_one _) (hill_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      refine hder _ ((mem_standardBall_iff _).2 ⟨?_, ?_, ?_⟩)
      · rw [abs_le]
        fin_cases d <;> simp [axis] <;> constructor <;> linarith
      · rw [abs_le]
        fin_cases d <;> simp [axis] <;> constructor <;> linarith
      · exact h3.trans (by norm_num)
    · intro q _
      exact linearIndependent_strandDir d _
  have hends : ∀ x, 1 ≤ |u x| → ∀ c : ℝ, G (x, c) = G (x, 0) := by
    intro x hx c
    have h0 : hill (u x) = 0 := hill_of_one_le hx
    have h1 : deriv hill (u x) = 0 :=
      IsLocalMin.deriv_eq_zero
        (Filter.Eventually.of_forall fun y => by rw [h0]; exact hill_nonneg y)
    simp only [hGdef, h0, h1, mul_zero]
  have h := FundamentalGroup.segValue_eq_of_homotopy (φ := spin) (η := spider) hG
    (fun c _ => hends a (by rw [hua]; norm_num) c) (fun c _ => hends b (by rw [hub]; norm_num) c)
  have hleft : (fun x => bandFrame J τ (fun q : ℝ × ℝ => φ (boxStrand d (u q.1, q.2))) (x, 0)) =
      fun x => G (x, 0) := by
    funext x
    rw [hτ.bandFrame_boxStrand (hφ.mdifferentiable (by simp)) d
      (hu.differentiable (by simp)).differentiableAt (hu' x) 0]
    simp only [hGdef, sub_zero, one_mul]
    congr 1
    exact ext3 (by simp) (by simp) (by simp)
  have hright : (fun x => chartFrame J τ φ (flatEnd (axis d) (-u x) 0)
      (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2)))
      (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2) + π / 2))) = fun x => G (x, 1) := by
    funext x
    rw [planeDir_axis, planeDir_axis_add]
    simp only [hGdef, sub_self, zero_mul]
    congr 1
    exact ext3 (by simp [flatEnd]) (by simp [flatEnd]) (by simp [flatEnd])
  rw [hleft, hright]
  exact h

/-- **The sign of the frames along a strand closing a cut.**  The piece of a closed cut of a
crossing which is the strand through the face `d`, seen through the chart `φ` and run through
with its change of parameter and a change of speed `θ`, has along its core the sign of the
frames that the parallelization gives to the direction of the strand and the direction across
it along the straight segment from the face `d` of the box to the opposite face. -/
theorem IsParallelization.seg_bandFrame_chartStripM_boxStrand (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) J φ p)) (d : Fin 4) {θ : ℝ → ℝ}
    {l l' : ℝ} (hθ : IsSpeedChange θ l l') (hl : 0 < l) (hl' : 0 < l') :
    seg (fun x => bandFrame J τ
        (chartStripM φ (fun q : ℝ × ℝ => boxStrand d (strandShift q.1, q.2)) θ) (x, 0))
        0 (9 * (l + l') / 4) =
      seg (fun x => chartFrame J τ φ (flatEnd (axis d) (-strandShift (θ x)) 0)
        (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2)))
        (planeDir ((((d : ℕ) : ℝ) + 2) * (π / 2) + π / 2))) 0 (9 * (l + l') / 4) := by
  have hu : ContDiff ℝ ∞ fun x => strandShift (θ x) := contDiff_strandShift.comp hθ.contDiff
  have hu' : ∀ x, 0 < deriv (fun x => strandShift (θ x)) x := by
    intro x
    have h1 : HasDerivAt strandShift (deriv strandShift (θ x)) (θ x) :=
      (contDiff_strandShift.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt θ (deriv θ x) x :=
      (hθ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun x => strandShift (θ x)) (deriv strandShift (θ x) * deriv θ x) x :=
      h1.comp x h2
    rw [h3.deriv]
    exact mul_pos (deriv_strandShift_pos _) (hθ.deriv_pos x)
  have hua : strandShift (θ 0) = -(5 / 2) := by
    rw [hθ.apply_zero hl, strandShift_of_le (by norm_num)]
    norm_num
  have hub : strandShift (θ (9 * (l + l') / 4)) = 5 / 2 := by
    rw [hθ.apply_length hl', strandShift_of_ge (by norm_num)]
    norm_num
  exact hτ.seg_bandFrame_boxStrand hφ hder d hu hu' (by positivity) hua hub

end Skein.FrameSign
