/-
A Hopf link that runs through two vertical strands of the unit box and otherwise stays out of it.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two linked loops through vertical strands

Two loops are drawn in the plane of projection `y = 0`, each containing one of the vertical
segments over `1 / 3` and `2 / 3` and passing to the left of the box.  The second loop is lifted
out of the plane away from its segment, to one side on its upper half and to the other on its
lower half, so the two are linked.  They are joined to the Hopf link by a family of such pairs.

## Main results

* `Knot.exists_hopfLink_through_verticalSegments`: a link isotopic to the Hopf link with two
  segments in the box and returning arcs whose projections avoid it, outside the plane `y = 0`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Knot

namespace LinkedLoops

open Real (smoothTransition)

/-- A cosine that becomes `1` at `4 / 5` as the weight becomes one. -/
def stopCos (s c : ℝ) : ℝ := c + s * smoothTransition ((c - 1 / 2) / (3 / 10)) * (1 - c)

/-- The height out of the plane of the second loop, per unit of sine. -/
def lift (s c : ℝ) : ℝ := 1 - s + s * smoothTransition (19 / 20 - c)

/-- The pairs of loops, from a Hopf link at the weight zero. -/
def loop (s : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then
    !₂[-(5 / 3) * s + (1 + s) * stopCos s (Real.cos t), 0, s / 2 - (1 + s) * Real.sin t]
  else
    !₂[1 - 7 / 3 * s + (1 + s) * stopCos s (Real.cos t), lift s (Real.cos t) * Real.sin t,
      s / 2 - s * (1 + s) * Real.sin t]

/-- The first loop has these coordinates at time `s` and angle `t`. -/
theorem loop_zero (s t : ℝ) : loop s 0 t =
    !₂[-(5 / 3) * s + (1 + s) * stopCos s (Real.cos t), 0, s / 2 - (1 + s) * Real.sin t] :=
  rfl

/-- The second loop has these coordinates at time `s` and angle `t`. -/
theorem loop_one (s t : ℝ) : loop s 1 t =
    !₂[1 - 7 / 3 * s + (1 + s) * stopCos s (Real.cos t), lift s (Real.cos t) * Real.sin t,
      s / 2 - s * (1 + s) * Real.sin t] :=
  rfl

/-- The stopped cosine is at most one. -/
theorem stopCos_le_one {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1) : stopCos s c ≤ 1 := by
  have h : s * smoothTransition ((c - 1 / 2) / (3 / 10)) ≤ 1 :=
    mul_le_one₀ hs.2 (smoothTransition.nonneg _) (smoothTransition.le_one _)
  simp only [stopCos]
  nlinarith

/-- The stopped cosine is at least the cosine. -/
theorem le_stopCos {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : c ≤ 1) : c ≤ stopCos s c := by
  have h : 0 ≤ s * smoothTransition ((c - 1 / 2) / (3 / 10)) :=
    mul_nonneg hs.1 (smoothTransition.nonneg _)
  simp only [stopCos]
  nlinarith

/-- Cosines up to `1 / 2` are not changed. -/
theorem stopCos_of_le {s c : ℝ} (hc : c ≤ 1 / 2) : stopCos s c = c := by
  rw [stopCos, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))]
  ring

/-- The loops are smooth in the weight and the parameter. -/
theorem contDiff_loop (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => loop p.1 i p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => stopCos p.1 (Real.cos p.2) :=
    hc.add ((hs.mul (smoothTransition.contDiff.comp ((hc.sub contDiff_const).div_const _))).mul
      (contDiff_const.sub hc))
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => lift p.1 (Real.cos p.2) :=
    (contDiff_const.sub hs).add (hs.mul (smoothTransition.contDiff.comp (contDiff_const.sub hc)))
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j
  · exact (contDiff_const.mul hs).add ((contDiff_const.add hs).mul hst)
  · exact contDiff_const
  · exact (hs.div_const _).sub ((contDiff_const.add hs).mul hn)
  · exact (contDiff_const.sub (contDiff_const.mul hs)).add ((contDiff_const.add hs).mul hst)
  · exact hl.mul hn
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
  rw [h0, hasDerivAt_euclidean_iff] at hl
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  -- near a zero of the cosine the first coordinate is affine in the cosine
  have hx : ∀ a : ℝ, Real.cos t = 0 →
      HasDerivAt (fun t => a + (1 + s) * stopCos s (Real.cos t)) ((1 + s) * -Real.sin t) t := by
    intro a hc
    refine ((hcos.const_mul _).const_add a).congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const
      (show Real.cos t < 1 / 2 by rw [hc]; norm_num)] with r hr
    rw [stopCos_of_le hr.le]
  have hsin0 : Real.cos t = 0 → Real.sin t ≠ 0 := fun hc hn => by
    simpa [hc, hn] using Real.sin_sq_add_cos_sq t
  fin_cases i
  · have hz := (hl 2).unique ((hsin.const_mul (1 + s)).const_sub (s / 2))
    simp only [PiLp.zero_apply] at hz
    have hc : Real.cos t = 0 := by simpa [hs1] using hz.symm
    have h := (hl 0).unique (hx (-(5 / 3) * s) hc)
    exact hsin0 hc (by simpa [hs1] using h.symm)
  · rcases eq_or_ne s 0 with rfl | hs0
    · have hy := (hl 1).unique ((hsin.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [loop, lift])))
      have hc : Real.cos t = 0 := by simpa using hy.symm
      have h := (hl 0).unique ((hx (1 - 7 / 3 * 0) hc))
      exact hsin0 hc (by simpa using h.symm)
    · have hz := (hl 2).unique ((hsin.const_mul (s * (1 + s))).const_sub (s / 2))
      have hc : Real.cos t = 0 := by simpa [hs1, hs0] using hz.symm
      have h := (hl 0).unique (hx (1 - 7 / 3 * s) hc)
      exact hsin0 hc (by simpa [hs1] using h.symm)

/-- The sine and the stopped cosine determine the parameter. -/
theorem exists_int_of_eq {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hn : Real.sin a = Real.sin b)
    (hc : stopCos s (Real.cos a) = stopCos s (Real.cos b)) :
    ∃ k : ℤ, a - b = k * (2 * π) := by
  refine exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hn
  have h2 : Real.cos a ^ 2 = Real.cos b ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq a - Real.sin_sq_add_cos_sq b -
      (Real.sin a + Real.sin b) * hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · -- cosines of opposite signs would give stopped cosines of opposite signs
    rw [h] at hc ⊢
    rcases le_total (Real.cos b) 0 with hb | hb
    · rw [stopCos_of_le (show Real.cos b ≤ 1 / 2 by linarith)] at hc
      linarith [le_stopCos hs (show -Real.cos b ≤ 1 by linarith [Real.neg_one_le_cos b])]
    · rw [stopCos_of_le (show -Real.cos b ≤ 1 / 2 by linarith)] at hc
      linarith [le_stopCos hs (Real.cos_le_one b)]

/-- The two loops do not meet. -/
theorem loop_zero_ne_loop_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    loop s 0 a ≠ loop s 1 b := by
  intro h
  rw [loop_zero, loop_one] at h
  have hx : -(5 / 3) * s + (1 + s) * stopCos s (Real.cos a) =
      1 - 7 / 3 * s + (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
  have hy : 0 = lift s (Real.cos b) * Real.sin b := congrFun (congrArg WithLp.ofLp h) 1
  have hz : s / 2 - (1 + s) * Real.sin a = s / 2 - s * (1 + s) * Real.sin b :=
    congrFun (congrArg WithLp.ofLp h) 2
  rcases mul_eq_zero.1 hy.symm with hl | hb
  · -- the lifted loop is in the plane only on its segment
    have h1 : 0 ≤ s * smoothTransition (19 / 20 - Real.cos b) :=
      mul_nonneg hs.1 (smoothTransition.nonneg _)
    obtain rfl : s = 1 := by
      simp only [lift] at hl
      linarith [hs.2]
    have hb : 19 / 20 ≤ Real.cos b := by
      by_contra hb
      simp [lift] at hl
      linarith [smoothTransition.pos_of_pos (show 0 < 19 / 20 - Real.cos b by linarith)]
    have hstop : stopCos 1 (Real.cos b) = 1 := by
      rw [stopCos, smoothTransition.one_of_one_le (by linarith)]
      ring
    linarith [stopCos_le_one hs (Real.cos_le_one a)]
  · have ha : Real.sin a = 0 := by
      rw [hb] at hz
      have : (1 + s) * Real.sin a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith [hs.1])
    have hone : stopCos s 1 = 1 := by simp [stopCos]
    have hneg : stopCos s (-1) = -1 := stopCos_of_le (by norm_num)
    rcases Real.sin_eq_zero_iff_cos_eq.1 ha with e | e <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 hb with e' | e' <;>
      rw [e, e'] at hx <;> simp only [hone, hneg] at hx <;> nlinarith [hs.1, hs.2]

/-- The loops are embedded. -/
theorem loop_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin 2) (a b : ℝ)
    (h : loop s i a = loop s j b) : i = j ∧ ∃ k : ℤ, a - b = k * (2 * π) := by
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by omega) <;>
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega)
  · rw [loop_zero, loop_zero] at h
    have hx : -(5 / 3) * s + (1 + s) * stopCos s (Real.cos a) =
        -(5 / 3) * s + (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
    have hz : s / 2 - (1 + s) * Real.sin a = s / 2 - (1 + s) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    exact ⟨rfl, exists_int_of_eq hs (mul_left_cancel₀ hs1 (by linarith))
      (mul_left_cancel₀ hs1 (by linarith))⟩
  · exact absurd h (loop_zero_ne_loop_one hs a b)
  · exact absurd h.symm (loop_zero_ne_loop_one hs b a)
  · rw [loop_one, loop_one] at h
    have hx : 1 - 7 / 3 * s + (1 + s) * stopCos s (Real.cos a) =
        1 - 7 / 3 * s + (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
    have hy : lift s (Real.cos a) * Real.sin a = lift s (Real.cos b) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 1
    have hz : s / 2 - s * (1 + s) * Real.sin a = s / 2 - s * (1 + s) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    refine ⟨rfl, exists_int_of_eq hs ?_ (mul_left_cancel₀ hs1 (by linarith))⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa [lift] using hy
    · exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) (by linarith)

/-- The weight at a time. -/
theorem weight_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

/-- The family of links. -/
def link (u : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff (loop (smoothTransition u))
    (fun i => (contDiff_loop i).comp (contDiff_const.prodMk contDiff_id))
    (periodic_loop _) (deriv_loop_ne_zero (weight_mem u))
    fun i j a b h => loop_injective (weight_mem u) i j a b h

/-- The Hopf link is isotopic to the last pair of loops. -/
theorem hopfLink_isotopicB_link : hopfLink.IsotopicB (link 1) := by
  have hrot : hopfLink.mapEquiv (rotX (-(π / 2))) = link 0 := by
    refine Link.ext fun i t => ?_
    change rotX (-(π / 2)) (hopfCurve i t) = loop (smoothTransition 0) i t
    rw [smoothTransition.zero]
    ext j
    fin_cases i <;> fin_cases j <;> simp [hopfCurve, loop, lift, stopCos]
  have hfam : (link 0).IsotopicB (link 1) := by
    refine ⟨link, fun i => ?_, rfl, rfl⟩
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => loop (smoothTransition p.1) i p.2 :=
      ((contDiff_loop i).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have h := hopfLink.isotopic_mapEquiv_rotX (-(π / 2))
  rw [hrot] at h
  exact h.trans hfam

/-- Away from its segment a final loop projects outside the box. -/
theorem loop_final_notMem_box (i : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo (Real.arcsin (1 / 4)) (2 * π - Real.arcsin (1 / 4))) :
    ¬(loop 1 i t 0 ∈ Icc (0 : ℝ) 1 ∧ loop 1 i t 2 ∈ Icc (0 : ℝ) 1) := by
  rintro ⟨⟨hx, -⟩, hz⟩
  have h1 : 0 ≤ Real.arcsin (1 / 4) := Real.arcsin_nonneg.2 (by norm_num)
  have h2 : Real.arcsin (1 / 4) ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hv : Real.sin (Real.arcsin (1 / 4)) = 1 / 4 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hn : -(1 / 4) ≤ Real.sin t ∧ Real.sin t ≤ 1 / 4 := by
    fin_cases i <;> simp [loop] at hz <;> constructor <;> linarith [hz.1, hz.2]
  have hc : 0 < Real.cos t := by
    by_contra hc
    have hc' : stopCos 1 (Real.cos t) = Real.cos t := stopCos_of_le (by linarith)
    fin_cases i <;> simp [loop, hc'] at hx <;> linarith
  obtain ⟨hl, hr⟩ := ht
  rcases le_or_gt t (π / 2) with h | h
  · linarith [hn.2, hv, Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(π / 2) ≤ Real.arcsin (1 / 4) by linarith [Real.pi_pos]) h hl]
  · rcases le_or_gt t (3 * π / 2) with h' | h'
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith)]
    · have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t - 2 * π)
        (y := -Real.arcsin (1 / 4)) (by linarith) (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi, Real.sin_neg, hv] at h3
      linarith [hn.1]

end LinkedLoops

open LinkedLoops

/-- **Linked returning arcs.**  A link isotopic to the Hopf link runs down the vertical segments
over `1 / 3` and `2 / 3` and returns through points whose projections avoid the box; its
returning arcs leave the plane `y = 0`. -/
theorem exists_hopfLink_through_verticalSegments :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, hopfLink.IsotopicB K ∧
      ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
        f 1 < f 0 + 2 * π ∧
        (∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = !₂[![(1 : ℝ) / 3, 2 / 3] i, 0, 1 - s]) ∧
        ∀ t ∈ Ioo (f 1) (f 0 + 2 * π),
          ¬(K i t 0 ∈ Icc (0 : ℝ) 1 ∧ K i t 2 ∈ Icc (0 : ℝ) 1) := by
  refine ⟨link 1, hopfLink_isotopicB_link, fun i => ⟨fun s => Real.arcsin ((2 * s - 1) / 4),
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn, fun a ha b hb hab => ?_, ?_,
    fun s hs => ?_, fun t ht => ?_⟩⟩
  · exact Real.strictMonoOn_arcsin ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
  · linarith [Real.arcsin_le_pi_div_two ((2 * (1 : ℝ) - 1) / 4),
      Real.neg_pi_div_two_le_arcsin ((2 * (0 : ℝ) - 1) / 4), Real.pi_pos]
  · change loop (Real.smoothTransition 1) i _ = _
    rw [Real.smoothTransition.one]
    have hv : -(1 / 4) ≤ (2 * s - 1) / 4 ∧ (2 * s - 1) / 4 ≤ 1 / 4 :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hn := Real.sin_arcsin (show -1 ≤ (2 * s - 1) / 4 by linarith [hv.1]) (by linarith [hv.2])
    have hc : 19 / 20 ≤ Real.cos (Real.arcsin ((2 * s - 1) / 4)) := by
      rw [Real.cos_arcsin]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hv.1, hv.2]
    dsimp only
    generalize Real.arcsin ((2 * s - 1) / 4) = θ at hn hc ⊢
    have hstop : stopCos 1 (Real.cos θ) = 1 := by
      rw [stopCos, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    have hlift : lift 1 (Real.cos θ) = 0 := by
      rw [lift, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    ext j
    fin_cases i <;> fin_cases j <;> simp [loop, hstop, hlift, hn] <;> ring
  · change ¬(loop (Real.smoothTransition 1) i t 0 ∈ _ ∧ loop (Real.smoothTransition 1) i t 2 ∈ _)
    rw [Real.smoothTransition.one]
    refine loop_final_notMem_box i ⟨?_, ?_⟩
    · convert ht.1 using 2
      norm_num
    · convert ht.2 using 1
      dsimp only
      rw [show (2 * (0 : ℝ) - 1) / 4 = -(1 / 4) by norm_num, Real.arcsin_neg]
      ring

end Knot

end
