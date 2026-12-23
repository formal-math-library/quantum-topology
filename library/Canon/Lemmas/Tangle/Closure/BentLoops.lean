/-
A Hopf link made of two bent strands in the unit box and of returning arcs in the plane `y = 0`.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Tangle.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Linked loops with returning arcs in the plane of projection

The strand over `2 / 3` is bent by a fixed-end isotopy to either side of the plane `y = 0`,
crossing it in the middle.  The loop of the other strand is a small round curve in this plane
around the crossing, which enters the box and passes inside the two end points of the bent
strand.  So the two loops form a Hopf link although all returning arcs lie in the plane.

## Main results

* `TangleB.exists_hopfLink_through_bentStrands`: a Hopf link through strands fixed-end isotopic
  to two vertical ones, with returning arcs in the plane `y = 0`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace TangleB

namespace BentLoops

open Real (smoothTransition)

/-- A cosine that becomes `1` at `1 / 2` as the weight becomes one. -/
def stopCos (s c : ℝ) : ℝ := c + s * smoothTransition ((c - 1 / 4) / (1 / 4)) * (1 - c)

/-- The depth of the second loop per unit of sine, at the cosine `c` and the sine `v`. -/
def depth (s c v : ℝ) : ℝ :=
  1 - s + s * (smoothTransition (1 / 16 - v ^ 2) * smoothTransition (2 * c))

/-- The pairs of loops, from a Hopf link at the weight zero. -/
def loop (s : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then
    !₂[8 / 15 * s - (1 - 4 / 5 * s) * stopCos s (Real.cos t), 0,
      s / 2 - (1 - 2 / 5 * s) * Real.sin t]
  else
    !₂[1 + 5 / 3 * s - (1 + s) * stopCos s (Real.cos t),
      depth s (Real.cos t) (Real.sin t) * Real.sin t, s / 2 - s * (1 + s) * Real.sin t]

/-- The first loop has these coordinates at time `s` and angle `t`. -/
theorem loop_zero (s t : ℝ) : loop s 0 t =
    !₂[8 / 15 * s - (1 - 4 / 5 * s) * stopCos s (Real.cos t), 0,
      s / 2 - (1 - 2 / 5 * s) * Real.sin t] :=
  rfl

/-- The second loop has these coordinates at time `s` and angle `t`. -/
theorem loop_one (s t : ℝ) : loop s 1 t =
    !₂[1 + 5 / 3 * s - (1 + s) * stopCos s (Real.cos t),
      depth s (Real.cos t) (Real.sin t) * Real.sin t, s / 2 - s * (1 + s) * Real.sin t] :=
  rfl

/-- The stopped cosine is at most one. -/
theorem stopCos_le_one {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1) : stopCos s c ≤ 1 := by
  have h : s * smoothTransition ((c - 1 / 4) / (1 / 4)) ≤ 1 :=
    mul_le_one₀ hs.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)
  simp only [stopCos]
  nlinarith

/-- The stopped cosine is at least the cosine. -/
theorem le_stopCos {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1) : c ≤ stopCos s c := by
  have h : 0 ≤ s * smoothTransition ((c - 1 / 4) / (1 / 4)) :=
    mul_nonneg hs.1 (smoothTransition.nonneg _)
  simp only [stopCos]
  nlinarith

/-- Cosines up to `1 / 4` are not changed. -/
theorem stopCos_of_le {s c : ℝ} (hc : c ≤ 1 / 4) : stopCos s c = c := by
  rw [stopCos, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))]
  ring

/-- With weight one the cosines from `1 / 2` on are stopped. -/
theorem stopCos_one_of_le {c : ℝ} (hc : 1 / 2 ≤ c) : stopCos 1 c = 1 := by
  rw [stopCos, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The loops are smooth in the weight and the parameter. -/
theorem contDiff_loop (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => loop p.1 i p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => stopCos p.1 (Real.cos p.2) :=
    hc.add ((hs.mul (smoothTransition.contDiff.comp ((hc.sub contDiff_const).div_const _))).mul
      (contDiff_const.sub hc))
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => depth p.1 (Real.cos p.2) (Real.sin p.2) :=
    (contDiff_const.sub hs).add (hs.mul
      ((smoothTransition.contDiff.comp (contDiff_const.sub (hn.pow 2))).mul
        (smoothTransition.contDiff.comp (contDiff_const.mul hc))))
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j
  · exact (contDiff_const.mul hs).sub ((contDiff_const.sub (contDiff_const.mul hs)).mul hst)
  · exact contDiff_const
  · exact (hs.div_const _).sub ((contDiff_const.sub (contDiff_const.mul hs)).mul hn)
  · exact (contDiff_const.add (contDiff_const.mul hs)).sub ((contDiff_const.add hs).mul hst)
  · exact hd.mul hn
  · exact (hs.div_const _).sub ((hs.mul (contDiff_const.add hs)).mul hn)

/-- The loops have period `2 π`. -/
theorem periodic_loop (s : ℝ) (i : Fin 2) : Function.Periodic (loop s i) (2 * π) := fun t => by
  simp [loop]

/-- The velocities of the loops vanish nowhere. -/
theorem deriv_loop_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    deriv (loop s i) t ≠ 0 := by
  intro h0
  have hl : HasDerivAt (loop s i) (deriv (loop s i) t) t :=
    (((contDiff_loop i).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  rw [h0, Knot.hasDerivAt_euclidean_iff] at hl
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  have hs2 : 1 - 4 / 5 * s ≠ 0 := by linarith [hs.2]
  have hs3 : 1 - 2 / 5 * s ≠ 0 := by linarith [hs.2]
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  -- near a zero of the cosine the first coordinate is affine in the cosine
  have hx : ∀ a b : ℝ, Real.cos t = 0 →
      HasDerivAt (fun t => a - b * stopCos s (Real.cos t)) (-(b * -Real.sin t)) t := by
    intro a b hc
    refine ((hcos.const_mul b).const_sub a).congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const
      (show Real.cos t < 1 / 4 by rw [hc]; norm_num)] with r hr
    rw [stopCos_of_le hr.le]
  have hsin0 : Real.cos t = 0 → Real.sin t ≠ 0 := fun hc hn => by
    simpa [hc, hn] using Real.sin_sq_add_cos_sq t
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hz := (hl 2).unique ((hsin.const_mul (1 - 2 / 5 * s)).const_sub (s / 2))
    have hc : Real.cos t = 0 := by simpa [hs3] using hz.symm
    have h := (hl 0).unique (hx (8 / 15 * s) (1 - 4 / 5 * s) hc)
    exact hsin0 hc (by simpa [hs2] using h.symm)
  · rcases eq_or_ne s 0 with rfl | hs0
    · have hy := (hl 1).unique (hsin.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [loop, depth]))
      have hc : Real.cos t = 0 := by simpa using hy.symm
      have h := (hl 0).unique (hx (1 + 5 / 3 * 0) (1 + 0) hc)
      exact hsin0 hc (by simpa using h.symm)
    · have hz := (hl 2).unique ((hsin.const_mul (s * (1 + s))).const_sub (s / 2))
      have hc : Real.cos t = 0 := by simpa [hs1, hs0] using hz.symm
      have h := (hl 0).unique (hx (1 + 5 / 3 * s) (1 + s) hc)
      exact hsin0 hc (by simpa [hs1] using h.symm)

/-- The sine and the stopped cosine determine the parameter. -/
theorem exists_int_of_eq {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hn : Real.sin a = Real.sin b)
    (hc : stopCos s (Real.cos a) = stopCos s (Real.cos b)) :
    ∃ k : ℤ, a - b = k * (2 * π) := by
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hn
  have h2 : Real.cos a ^ 2 = Real.cos b ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq a - Real.sin_sq_add_cos_sq b -
      (Real.sin a + Real.sin b) * hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · -- cosines of opposite signs would give stopped cosines of opposite signs
    rw [h] at hc ⊢
    rcases le_total (Real.cos b) 0 with hb | hb
    · rw [stopCos_of_le (show Real.cos b ≤ 1 / 4 by linarith)] at hc
      linarith [le_stopCos hs (show -Real.cos b ≤ 1 by linarith [Real.neg_one_le_cos b])]
    · rw [stopCos_of_le (show -Real.cos b ≤ 1 / 4 by linarith)] at hc
      linarith [le_stopCos hs (Real.cos_le_one b)]

/-- The two loops do not meet. -/
theorem loop_zero_ne_loop_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    loop s 0 a ≠ loop s 1 b := by
  intro h
  rw [loop_zero, loop_one] at h
  have hx : 8 / 15 * s - (1 - 4 / 5 * s) * stopCos s (Real.cos a) =
      1 + 5 / 3 * s - (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
  have hy : 0 = depth s (Real.cos b) (Real.sin b) * Real.sin b :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hz : s / 2 - (1 - 2 / 5 * s) * Real.sin a = s / 2 - s * (1 + s) * Real.sin b :=
    congrFun (congrArg WithLp.ofLp h) 2
  rcases mul_eq_zero.1 hy.symm with hd | hb
  · -- the bent loop returns to the plane only outside the middle of its strand
    have h1 : 0 ≤ s * (smoothTransition (1 / 16 - Real.sin b ^ 2) *
        smoothTransition (2 * Real.cos b)) :=
      mul_nonneg hs.1 (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    obtain rfl : s = 1 := by
      simp only [depth] at hd
      linarith [hs.2]
    have hA := stopCos_le_one hs (Real.cos_le_one a)
    have hB := stopCos_le_one hs (Real.cos_le_one b)
    have hA' := le_stopCos hs (Real.cos_le_one a)
    have hcb : 1 / 4 < Real.cos b := by
      by_contra hcb
      rw [stopCos_of_le (not_lt.1 hcb)] at hx
      linarith [Real.neg_one_le_cos a]
    have hsb : 1 / 16 ≤ Real.sin b ^ 2 := by
      by_contra hsb
      have := mul_pos (smoothTransition.pos_of_pos
          (show 0 < 1 / 16 - Real.sin b ^ 2 by linarith))
        (smoothTransition.pos_of_pos (show 0 < 2 * Real.cos b by linarith))
      simp only [depth] at hd
      linarith
    have hsa : Real.sin a = 10 / 3 * Real.sin b := by linarith
    have hca : -(3 / 5) ≤ Real.cos a := by
      by_contra hca
      have hsq := Real.sin_sq_add_cos_sq a
      rw [hsa] at hsq
      nlinarith [mul_lt_mul'' (neg_lt_neg (not_le.1 hca)) (neg_lt_neg (not_le.1 hca))
        (by norm_num) (by norm_num)]
    linarith
  · have ha : Real.sin a = 0 := by
      rw [hb] at hz
      have : (1 - 2 / 5 * s) * Real.sin a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith [hs.2])
    have hone : stopCos s 1 = 1 := by simp [stopCos]
    have hneg : stopCos s (-1) = -1 := stopCos_of_le (by norm_num)
    rcases Real.sin_eq_zero_iff_cos_eq.1 ha with e | e <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 hb with e' | e' <;>
      rw [e, e'] at hx <;> simp only [hone, hneg] at hx <;> linarith [hs.1, hs.2]

/-- The loops are embedded. -/
theorem loop_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin 2) (a b : ℝ)
    (h : loop s i a = loop s j b) : i = j ∧ ∃ k : ℤ, a - b = k * (2 * π) := by
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  have hs2 : 1 - 4 / 5 * s ≠ 0 := by linarith [hs.2]
  have hs3 : 1 - 2 / 5 * s ≠ 0 := by linarith [hs.2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by omega) <;>
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega)
  · rw [loop_zero, loop_zero] at h
    have hx : 8 / 15 * s - (1 - 4 / 5 * s) * stopCos s (Real.cos a) =
        8 / 15 * s - (1 - 4 / 5 * s) * stopCos s (Real.cos b) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have hz : s / 2 - (1 - 2 / 5 * s) * Real.sin a = s / 2 - (1 - 2 / 5 * s) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    exact ⟨rfl, exists_int_of_eq hs (mul_left_cancel₀ hs3 (by linarith))
      (mul_left_cancel₀ hs2 (by linarith))⟩
  · exact absurd h (loop_zero_ne_loop_one hs a b)
  · exact absurd h.symm (loop_zero_ne_loop_one hs b a)
  · rw [loop_one, loop_one] at h
    have hx : 1 + 5 / 3 * s - (1 + s) * stopCos s (Real.cos a) =
        1 + 5 / 3 * s - (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
    have hy : depth s (Real.cos a) (Real.sin a) * Real.sin a =
        depth s (Real.cos b) (Real.sin b) * Real.sin b := congrFun (congrArg WithLp.ofLp h) 1
    have hz : s / 2 - s * (1 + s) * Real.sin a = s / 2 - s * (1 + s) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    refine ⟨rfl, exists_int_of_eq hs ?_ (mul_left_cancel₀ hs1 (by linarith))⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa [depth] using hy
    · exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) (by linarith)

/-- The weight at a time. -/
theorem weight_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

/-- The family of links. -/
def link (u : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff (loop (smoothTransition u))
    (fun i => (contDiff_loop i).comp (contDiff_const.prodMk contDiff_id))
    (periodic_loop _) (deriv_loop_ne_zero (weight_mem u))
    fun i j a b h => loop_injective (weight_mem u) i j a b h

/-- The Hopf link is isotopic to the last pair of loops. -/
theorem hopfLink_isotopicB_link : Knot.hopfLink.IsotopicB (link 1) := by
  -- the first pair is the Hopf link turned upright, with the parameters half a period later
  have hrot : (Knot.hopfLink.reparam (fun _ t => t + π) (fun _ => contDiff_id.add contDiff_const)
      (fun _ t => by
        rw [HasDerivAt.deriv (f := fun t : ℝ => t + π) ((hasDerivAt_id t).add_const π)]
        exact one_pos)
      (fun _ t => by ring)).mapEquiv (Knot.rotX (π / 2)) = link 0 := by
    refine Knot.Link.ext fun i t => ?_
    change Knot.rotX (π / 2) (Knot.hopfCurve i (t + π)) = loop (smoothTransition 0) i t
    rw [smoothTransition.zero]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Knot.hopfCurve, loop, depth, stopCos, sub_eq_add_neg]
  have hfam : (link 0).IsotopicB (link 1) := by
    refine ⟨link, fun i => ?_, rfl, rfl⟩
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => loop (smoothTransition p.1) i p.2 :=
      ((contDiff_loop i).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have h := (Knot.Link.isotopic_reparam Knot.hopfLink (fun _ t => t + π)
    (fun _ => contDiff_id.add contDiff_const)
    (fun _ t => by
      rw [HasDerivAt.deriv (f := fun t : ℝ => t + π) ((hasDerivAt_id t).add_const π)]
      exact one_pos)
    (fun _ t => by ring)).trans (Knot.Link.isotopic_mapEquiv_rotX _ (π / 2))
  rw [hrot] at h
  exact h.trans hfam

/-- The bend of the second strand at the parameter `s`. -/
def bend (s : ℝ) : ℝ :=
  smoothTransition (1 / 16 - ((2 * s - 1) / 4) ^ 2) * ((2 * s - 1) / 4)

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (smoothTransition.contDiff.comp (contDiff_const.sub
    ((((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _).pow 2))).mul
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

/-- The strands during the bending. -/
def strand (u : ℝ) (i : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  (![(1 : ℝ) / 3, 2 / 3] i, ![0, smoothTransition u] i * bend s, 1 - s)

/-- The strands are smooth in the time and the parameter. -/
theorem contDiff_strand (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => strand p.1 i p.2 := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![0, smoothTransition p.1] i := by
    fin_cases i
    · exact contDiff_const
    · exact smoothTransition.contDiff.comp contDiff_fst
  exact contDiff_const.prodMk
    ((hw.mul (contDiff_bend.comp contDiff_snd)).prodMk (contDiff_const.sub contDiff_snd))

/-- The bend stays small. -/
theorem abs_bend_lt {u s : ℝ} (i : Fin 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    |![0, smoothTransition u] i * bend s| < 1 := by
  have h1 : |![0, smoothTransition u] i| ≤ 1 := by
    fin_cases i <;> simp [abs_of_nonneg (smoothTransition.nonneg u), smoothTransition.le_one u]
  have h2 : |bend s| ≤ 1 / 4 := by
    rw [bend, abs_mul, abs_of_nonneg (smoothTransition.nonneg _), ← one_mul (1 / 4 : ℝ)]
    exact mul_le_mul (smoothTransition.le_one _)
      (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (abs_nonneg _) zero_le_one
  rw [abs_mul]
  nlinarith [abs_nonneg (bend s), mul_le_mul h1 h2 (abs_nonneg _) zero_le_one]

/-- The tangles during the bending. -/
def tangle (u : ℝ) : TangleB 2 0 :=
  ofStrands 1 1 one_pos one_pos (strand u)
    (fun i => (contDiff_strand i).comp (contDiff_const.prodMk contDiff_id))
    (fun i s _ h => by
      have hd : HasDerivAt (fun s => (strand u i s).2.2) (-1) s :=
        (hasDerivAt_id s).const_sub 1
      have h' := (((contDiff_strand i).comp (contDiff_const (c := u).prodMk contDiff_id)
        ).differentiable (by simp) s).hasDerivAt
      have h3 : HasDerivAt (fun s => (strand u i s).2.2) (deriv (strand u i) s).2.2 s :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).comp_hasDerivAt s h')
      rw [h] at h3
      exact absurd (hd.unique h3) (by norm_num))
    (fun i i' s _ s' _ h => by
      obtain ⟨hx, -, hz⟩ := Prod.mk.inj h |>.imp id Prod.mk.inj
      refine ⟨?_, by linarith⟩
      fin_cases i <;> fin_cases i' <;> first | rfl | norm_num at hx)
    (fun i s hs => by
      obtain ⟨hl, hr⟩ := abs_lt.1 (abs_bend_lt (u := u) i (Ioo_subset_Icc_self hs))
      refine ⟨?_, ?_, hl, hr, by simp [strand, hs.2], by simp [strand, hs.1]⟩ <;>
        fin_cases i <;> norm_num [strand])
    (fun i => by
      refine ⟨?_, ?_, ?_, Or.inr (by simp [strand])⟩ <;> fin_cases i <;>
        norm_num [strand, bend, smoothTransition.zero_of_nonpos])
    (fun i => by
      refine ⟨?_, ?_, ?_, Or.inl (by simp [strand])⟩ <;> fin_cases i <;>
        norm_num [strand, bend, smoothTransition.zero_of_nonpos])

end BentLoops

open BentLoops

/-- **Linked closures with arcs in the plane.**  Two vertical strands are fixed-end isotopic to
bent strands, keeping their numbering, through which a link isotopic to the Hopf link runs and
returns in the plane `y = 0`. -/
theorem exists_hopfLink_through_bentStrands (hp : Function.Injective ![(1 : ℝ) / 3, 2 / 3])
    (hpw : ∀ i, ![(1 : ℝ) / 3, 2 / 3] i ∈ Ioo (0 : ℝ) 1) :
    ∃ (T' : TangleB 2 0) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2),
      (verticalStrands 1 1 one_pos one_pos _ hp hpw).FixedEndIsotopic T' ∧
        (∀ i, T'.arc i 0 = (![(1 : ℝ) / 3, 2 / 3] i, 0, 1)) ∧ Knot.hopfLink.IsotopicB K ∧
        ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
          f 1 < f 0 + 2 * π ∧
          (∀ s ∈ Icc (0 : ℝ) 1,
            K i (f s) = !₂[(T'.arc i s).1, (T'.arc i s).2.1, (T'.arc i s).2.2]) ∧
          ∀ t ∈ Ioo (f 1) (f 0 + 2 * π), K i t 1 = 0 := by
  have hbend : bend 0 = 0 ∧ bend 1 = 0 := by
    constructor <;> norm_num [bend, Real.smoothTransition.zero_of_nonpos]
  refine ⟨tangle 1, link 1, ⟨tangle, ⟨fun _ => rfl, fun _ => rfl, contDiff_strand,
    fun j => j.elim0⟩, fun u i => ?_, ?_, IsReparam.refl _⟩, fun i => ?_,
    hopfLink_isotopicB_link, fun i => ?_⟩
  · constructor <;> simp [tangle, ofStrands, strand, hbend.1, hbend.2]
  · refine isReparam_of_eqOn rfl rfl (fun i s _ => ?_) fun j => j.elim0
    rw [verticalStrands_arc]
    fin_cases i <;> simp [tangle, ofStrands, strand]
  · simp [tangle, ofStrands, strand, hbend.1]
  obtain ⟨A, hA0, hA1, hAi⟩ : ∃ A : ℝ, 0 < A ∧ A < 1 ∧ A = ![(5 : ℝ) / 6, 1 / 4] i := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> fin_cases i <;> norm_num
  refine ⟨fun s => Real.arcsin ((2 * s - 1) * A),
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn, fun a ha b hb hab => ?_, ?_,
    fun s hs => ?_, fun t ht => ?_⟩
  · exact Real.strictMonoOn_arcsin ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
      ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩ (by nlinarith)
  · dsimp only
    have h1 := Real.arcsin_le_pi_div_two ((2 * (1 : ℝ) - 1) * A)
    have h0 := Real.neg_pi_div_two_le_arcsin ((2 * (0 : ℝ) - 1) * A)
    have hπ := Real.pi_pos
    norm_num at h0 h1 ⊢
    linarith
  · change loop (Real.smoothTransition 1) i _ = _
    rw [Real.smoothTransition.one]
    dsimp only
    have hn : Real.sin (Real.arcsin ((2 * s - 1) * A)) = (2 * s - 1) * A :=
      Real.sin_arcsin (by nlinarith [hs.1]) (by nlinarith [hs.2])
    have hc : Real.sqrt (1 - A ^ 2) ≤ Real.cos (Real.arcsin ((2 * s - 1) * A)) := by
      rw [Real.cos_arcsin]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs.2), sq_nonneg A])
    have hhalf : 1 / 2 ≤ Real.cos (Real.arcsin ((2 * s - 1) * A)) := by
      refine le_trans (Real.le_sqrt_of_sq_le ?_) hc
      fin_cases i <;> norm_num [hAi]
    generalize Real.arcsin ((2 * s - 1) * A) = θ at hn hhalf ⊢
    have hstop := stopCos_one_of_le hhalf
    have hst : Real.smoothTransition (2 * Real.cos θ) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [loop, depth, hstop, hst, hn, hAi, tangle, ofStrands, strand, bend,
        Real.smoothTransition.one] <;> ring_nf
  · change loop (Real.smoothTransition 1) i t 1 = 0
    rw [Real.smoothTransition.one]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    have hA : A = 1 / 4 := by simpa using hAi
    obtain ⟨hl, hr⟩ := ht
    have h1 : (2 * (1 : ℝ) - 1) * A = 1 / 4 := by linarith
    have h0 : (2 * (0 : ℝ) - 1) * A = -(1 / 4) := by linarith
    simp only [h1] at hl
    simp only [h0, Real.arcsin_neg] at hr
    have ha : 0 ≤ Real.arcsin (1 / 4) := Real.arcsin_nonneg.2 (by norm_num)
    have hv : Real.sin (Real.arcsin (1 / 4)) = 1 / 4 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    suffices hkey : Real.cos t ≤ 0 ∨ 1 / 16 ≤ Real.sin t ^ 2 by
      change depth 1 (Real.cos t) (Real.sin t) * Real.sin t = 0
      rcases hkey with hk | hk
      · rw [depth, Real.smoothTransition.zero_of_nonpos (show 2 * Real.cos t ≤ 0 by linarith)]
        ring
      · rw [depth,
          Real.smoothTransition.zero_of_nonpos (show 1 / 16 - Real.sin t ^ 2 ≤ 0 by linarith)]
        ring
    rcases le_or_gt t (π / 2) with h | h
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (show -(π / 2) ≤ Real.arcsin (1 / 4) by linarith [Real.pi_pos]) h hl
      right
      nlinarith
    · rcases le_or_gt t (3 * π / 2) with h' | h'
      · exact Or.inl (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith))
      · have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t - 2 * π)
          (y := -Real.arcsin (1 / 4)) (by linarith) (by linarith [Real.pi_pos]) (by linarith)
        rw [Real.sin_sub_two_pi, Real.sin_neg, hv] at h3
        right
        nlinarith

end TangleB

end
