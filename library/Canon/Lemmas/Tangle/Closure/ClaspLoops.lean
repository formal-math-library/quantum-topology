/-
A clasp of two strands beside a straight third one, and three loops that run through them.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Tangle.Closure.BentLoops
import Canon.Lemmas.Tangle.OfStrands
import Canon.Tangle.StringLink

/-!
# A clasp and its closed loops

Three strands run down through the unit box over `1 / 4`, `3 / 4` and `19 / 20`.  The second and
the third are straight; the first makes a hook around the second, leaving the plane `y = 0` to
one side on the way out and to the other on the way back, and turning in front of the third.
Each strand is completed to a loop by an arc in the plane `y = 0` outside the box: to the left for
the first strand, to the right, nested, for the other two.  The first two loops form a Hopf link.

Any selection of the strands, in any numbering, is a string link with the corresponding loops.

## Main definitions

* `TangleB.ClaspLoops.clasp f`: the strands selected by `f`, as a tangle.
* `TangleB.ClaspLoops.loops`: the link of the three loops.

## Main results

* `TangleB.ClaspLoops.clasp_isStringLink`: the selected strands form a string link.
* `TangleB.ClaspLoops.clasp_fixedEndIsotopic`: renumbering the strands keeps the tangle up to
  fixed-end isotopy.
* `TangleB.ClaspLoops.hopfLink_isotopicB_loops`: the first two loops form a Hopf link.
* `TangleB.ClaspLoops.loops_through_strand`: each loop runs down its strand and returns in the
  plane `y = 0` outside the box.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace TangleB

namespace ClaspLoops

open Real (smoothTransition)
open BentLoops (stopCos depth bend)

/-- The profile of the hook: `1` up to `1 / 8` from the middle and `0` from `1 / √32` on. -/
def hook (v : ℝ) : ℝ := smoothTransition (2 - 64 * v ^ 2)

/-- The profile of the hook is smooth. -/
theorem contDiff_hook : ContDiff ℝ ∞ hook :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The profile of the hook takes its values in `[0, 1]`. -/
theorem hook_mem (v : ℝ) : hook v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The hook is absent from `1 / √32` on. -/
theorem hook_of_le {v : ℝ} (h : 1 / 32 ≤ v ^ 2) : hook v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The hook is at full length in the middle. -/
theorem hook_zero : hook 0 = 1 :=
  smoothTransition.one_of_one_le (by norm_num)

/-- The first two loops, from a Hopf link at the weight zero. -/
def loop (s : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then
    !₂[-(3 / 4) * s + stopCos s (Real.cos t) + 13 / 20 * s * hook (Real.sin t),
      depth s (Real.cos t) (Real.sin t) * Real.sin t, s / 2 - 2 * s * Real.sin t]
  else
    !₂[1 + 7 / 4 * s - (1 + s) * stopCos s (Real.cos t), 0, s / 2 - (1 + s) * Real.sin t]

theorem loop_zero (s t : ℝ) : loop s 0 t =
    !₂[-(3 / 4) * s + stopCos s (Real.cos t) + 13 / 20 * s * hook (Real.sin t),
      depth s (Real.cos t) (Real.sin t) * Real.sin t, s / 2 - 2 * s * Real.sin t] :=
  rfl

theorem loop_one (s t : ℝ) : loop s 1 t =
    !₂[1 + 7 / 4 * s - (1 + s) * stopCos s (Real.cos t), 0, s / 2 - (1 + s) * Real.sin t] :=
  rfl

/-- The third loop, nested in the second one. -/
def outerLoop (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[39 / 20 - stopCos 1 (Real.cos t), 0, 1 / 2 - Real.sin t]

/-- The first two loops are smooth in the weight and the parameter. -/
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
  · exact ((contDiff_const.mul hs).add hst).add
      ((contDiff_const.mul hs).mul (contDiff_hook.comp hn))
  · exact hd.mul hn
  · exact (hs.div_const _).sub ((contDiff_const.mul hs).mul hn)
  · exact (contDiff_const.add (contDiff_const.mul hs)).sub ((contDiff_const.add hs).mul hst)
  · exact contDiff_const
  · exact (hs.div_const _).sub ((contDiff_const.add hs).mul hn)

/-- The third loop is smooth. -/
theorem contDiff_outerLoop : ContDiff ℝ ∞ outerLoop := by
  have hst : ContDiff ℝ ∞ fun t : ℝ => stopCos 1 (Real.cos t) :=
    Real.contDiff_cos.add ((contDiff_const.mul (smoothTransition.contDiff.comp
      ((Real.contDiff_cos.sub contDiff_const).div_const _))).mul
        (contDiff_const.sub Real.contDiff_cos))
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.sub hst
  · exact contDiff_const
  · exact contDiff_const.sub Real.contDiff_sin

/-- The first two loops have period `2 π`. -/
theorem periodic_loop (s : ℝ) (i : Fin 2) : Function.Periodic (loop s i) (2 * π) := fun t => by
  simp [loop]

/-- The velocities of the first two loops vanish nowhere. -/
theorem deriv_loop_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    deriv (loop s i) t ≠ 0 := by
  intro h0
  have hl : HasDerivAt (loop s i) (deriv (loop s i) t) t :=
    (((contDiff_loop i).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  rw [h0, Knot.hasDerivAt_euclidean_iff] at hl
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  have hcos := Real.hasDerivAt_cos t
  have hsin := Real.hasDerivAt_sin t
  -- near a zero of the cosine the first coordinates are affine in the cosine
  have hst : Real.cos t = 0 → ∀ᶠ r in nhds t, stopCos s (Real.cos r) = Real.cos r := by
    intro hc
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const
      (show Real.cos t < 1 / 4 by rw [hc]; norm_num)] with r hr
    exact BentLoops.stopCos_of_le hr.le
  have hsin0 : Real.cos t = 0 → Real.sin t ≠ 0 := fun hc hn => by
    simpa [hc, hn] using Real.sin_sq_add_cos_sq t
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hx : Real.cos t = 0 → Real.sin t = 0 := by
      intro hc
      have h1 : HasDerivAt (fun r => loop s 0 r 0) (-Real.sin t) t := by
        refine (hcos.const_add (-(3 / 4) * s)).congr_of_eventuallyEq ?_
        have hsq : (1 : ℝ) / 32 < Real.sin t ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq t]
        filter_upwards [hst hc, (Real.continuous_sin.pow 2).continuousAt.eventually_const_lt hsq]
          with r hr hv
        simp [loop, hr, hook_of_le hv.le]
      simpa using ((hl 0).unique h1).symm
    rcases eq_or_ne s 0 with rfl | hs0
    · have hy := (hl 1).unique (hsin.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [loop, depth]))
      have hc : Real.cos t = 0 := by simpa using hy.symm
      exact hsin0 hc (hx hc)
    · have hz := (hl 2).unique ((hsin.const_mul (2 * s)).const_sub (s / 2))
      have hc : Real.cos t = 0 := by simpa [hs0] using hz.symm
      exact hsin0 hc (hx hc)
  · have hz := (hl 2).unique ((hsin.const_mul (1 + s)).const_sub (s / 2))
    have hc : Real.cos t = 0 := by simpa [hs1] using hz.symm
    have h1 : HasDerivAt (fun r => loop s 1 r 0) (-((1 + s) * -Real.sin t)) t := by
      refine ((hcos.const_mul (1 + s)).const_sub (1 + 7 / 4 * s)).congr_of_eventuallyEq ?_
      filter_upwards [hst hc] with r hr
      simp [loop, hr]
    exact hsin0 hc (by simpa [hs1] using ((hl 0).unique h1).symm)

/-- The velocity of the third loop vanishes nowhere. -/
theorem deriv_outerLoop_ne_zero (t : ℝ) : deriv outerLoop t ≠ 0 := by
  intro h0
  have hl : HasDerivAt outerLoop (deriv outerLoop t) t :=
    (contDiff_outerLoop.differentiable (by simp) t).hasDerivAt
  rw [h0, Knot.hasDerivAt_euclidean_iff] at hl
  have hz := (hl 2).unique ((Real.hasDerivAt_sin t).const_sub (1 / 2))
  have hc : Real.cos t = 0 := by simpa using hz.symm
  have h1 : HasDerivAt (fun r => outerLoop r 0) (-(-Real.sin t)) t := by
    refine ((Real.hasDerivAt_cos t).const_sub (39 / 20)).congr_of_eventuallyEq ?_
    filter_upwards [Real.continuous_cos.continuousAt.eventually_lt_const
      (show Real.cos t < 1 / 4 by rw [hc]; norm_num)] with r hr
    simp [outerLoop, BentLoops.stopCos_of_le hr.le]
  have hn : Real.sin t = 0 := by simpa using ((hl 0).unique h1).symm
  simpa [hc, hn] using Real.sin_sq_add_cos_sq t

/-- The first two loops do not meet. -/
theorem loop_zero_ne_loop_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    loop s 0 a ≠ loop s 1 b := by
  intro h
  rw [loop_zero, loop_one] at h
  have hx : -(3 / 4) * s + stopCos s (Real.cos a) + 13 / 20 * s * hook (Real.sin a) =
      1 + 7 / 4 * s - (1 + s) * stopCos s (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
  have hy : depth s (Real.cos a) (Real.sin a) * Real.sin a = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hz : s / 2 - 2 * s * Real.sin a = s / 2 - (1 + s) * Real.sin b :=
    congrFun (congrArg WithLp.ofLp h) 2
  have hA := BentLoops.stopCos_le_one hs (Real.cos_le_one a)
  have hB := BentLoops.stopCos_le_one hs (Real.cos_le_one b)
  rcases mul_eq_zero.1 hy with hd | ha
  · -- the hooked loop returns to the plane only away from its hook
    have h1 : 0 ≤ s * (smoothTransition (1 / 16 - Real.sin a ^ 2) *
        smoothTransition (2 * Real.cos a)) :=
      mul_nonneg hs.1 (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    obtain rfl : s = 1 := by
      simp only [depth] at hd
      linarith [hs.2]
    by_cases hv : (1 : ℝ) / 16 ≤ Real.sin a ^ 2
    · rw [hook_of_le (by linarith)] at hx
      linarith
    · have hc : Real.cos a ≤ 0 := by
        by_contra hc
        have := mul_pos (smoothTransition.pos_of_pos
            (show 0 < 1 / 16 - Real.sin a ^ 2 by linarith))
          (smoothTransition.pos_of_pos (show 0 < 2 * Real.cos a by linarith))
        simp only [depth] at hd
        linarith
      rw [BentLoops.stopCos_of_le (show Real.cos a ≤ 1 / 4 by linarith)] at hx
      linarith [(hook_mem (Real.sin a)).2]
  · have hb : Real.sin b = 0 := by
      rw [ha] at hz
      have : (1 + s) * Real.sin b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith [hs.1])
    have hone : stopCos s 1 = 1 := by simp [stopCos]
    have hneg : stopCos s (-1) = -1 := BentLoops.stopCos_of_le (by norm_num)
    rw [ha, hook_zero] at hx
    rcases Real.sin_eq_zero_iff_cos_eq.1 ha with e | e <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 hb with e' | e' <;>
      rw [e, e'] at hx <;> simp only [hone, hneg] at hx <;> linarith [hs.1, hs.2]

/-- The first two loops are embedded. -/
theorem loop_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin 2) (a b : ℝ)
    (h : loop s i a = loop s j b) : i = j ∧ ∃ k : ℤ, a - b = k * (2 * π) := by
  have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by omega) <;>
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega)
  · rw [loop_zero, loop_zero] at h
    have hx : -(3 / 4) * s + stopCos s (Real.cos a) + 13 / 20 * s * hook (Real.sin a) =
        -(3 / 4) * s + stopCos s (Real.cos b) + 13 / 20 * s * hook (Real.sin b) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have hy : depth s (Real.cos a) (Real.sin a) * Real.sin a =
        depth s (Real.cos b) (Real.sin b) * Real.sin b := congrFun (congrArg WithLp.ofLp h) 1
    have hz : s / 2 - 2 * s * Real.sin a = s / 2 - 2 * s * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    have hn : Real.sin a = Real.sin b := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simpa [depth] using hy
      · exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) (by linarith)
    rw [hn] at hx
    exact ⟨rfl, BentLoops.exists_int_of_eq hs hn (by linarith)⟩
  · exact absurd h (loop_zero_ne_loop_one hs a b)
  · exact absurd h.symm (loop_zero_ne_loop_one hs b a)
  · rw [loop_one, loop_one] at h
    have hx : 1 + 7 / 4 * s - (1 + s) * stopCos s (Real.cos a) =
        1 + 7 / 4 * s - (1 + s) * stopCos s (Real.cos b) :=
      congrFun (congrArg WithLp.ofLp h) 0
    have hz : s / 2 - (1 + s) * Real.sin a = s / 2 - (1 + s) * Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    exact ⟨rfl, BentLoops.exists_int_of_eq hs (mul_left_cancel₀ hs1 (by linarith))
      (mul_left_cancel₀ hs1 (by linarith))⟩

/-- The third loop meets neither of the first two at the weight one. -/
theorem loop_ne_outerLoop (i : Fin 2) (a b : ℝ) : loop 1 i a ≠ outerLoop b := by
  intro h
  have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hB := BentLoops.stopCos_le_one hs (Real.cos_le_one b)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hx : -(3 / 4) * (1 : ℝ) + stopCos 1 (Real.cos a) + 13 / 20 * 1 * hook (Real.sin a) =
        39 / 20 - stopCos 1 (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
    linarith [BentLoops.stopCos_le_one hs (Real.cos_le_one a), (hook_mem (Real.sin a)).2]
  · have hx : 1 + 7 / 4 * (1 : ℝ) - (1 + 1) * stopCos 1 (Real.cos a) =
        39 / 20 - stopCos 1 (Real.cos b) := congrFun (congrArg WithLp.ofLp h) 0
    have hz : (1 : ℝ) / 2 - (1 + 1) * Real.sin a = 1 / 2 - Real.sin b :=
      congrFun (congrArg WithLp.ofLp h) 2
    have hB' := BentLoops.le_stopCos hs (Real.cos_le_one b)
    by_cases hc : 1 / 2 ≤ Real.cos a
    · rw [BentLoops.stopCos_one_of_le hc] at hx
      linarith
    · -- the sine of the second loop is small there, so the cosine is negative
      have hn : Real.sin a ^ 2 ≤ 1 / 4 := by
        rw [show Real.sin a = Real.sin b / 2 by linarith]
        nlinarith [Real.sin_sq_le_one b]
      have hc' : Real.cos a ≤ -(1 / 2) := by
        by_contra hc'
        nlinarith [Real.sin_sq_add_cos_sq a, mul_pos (show 0 < 1 / 2 - Real.cos a by linarith)
          (show 0 < Real.cos a + 1 / 2 by linarith)]
      rw [BentLoops.stopCos_of_le (show Real.cos a ≤ 1 / 4 by linarith)] at hx
      linarith [Real.neg_one_le_cos b]

/-- The pairs of loops as links. -/
def pair (u : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff (loop (smoothTransition u))
    (fun i => (contDiff_loop i).comp (contDiff_const.prodMk contDiff_id))
    (periodic_loop _) (deriv_loop_ne_zero (BentLoops.weight_mem u))
    fun i j a b h => loop_injective (BentLoops.weight_mem u) i j a b h

/-- The three loops. -/
def loops : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff ![loop 1 0, loop 1 1, outerLoop]
    (fun i => by
      fin_cases i
      exacts [(contDiff_loop 0).comp (contDiff_const.prodMk contDiff_id),
        (contDiff_loop 1).comp (contDiff_const.prodMk contDiff_id), contDiff_outerLoop])
    (fun i => by
      fin_cases i
      exacts [periodic_loop 1 0, periodic_loop 1 1, fun t => by simp [outerLoop]])
    (fun i t => by
      have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      fin_cases i
      exacts [deriv_loop_ne_zero hs 0 t, deriv_loop_ne_zero hs 1 t, deriv_outerLoop_ne_zero t])
    fun i j a b h => by
      have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      have h2 : outerLoop a = outerLoop b → ∃ k : ℤ, a - b = k * (2 * π) := fun h => by
        have hx : 39 / 20 - stopCos 1 (Real.cos a) = 39 / 20 - stopCos 1 (Real.cos b) :=
          congrFun (congrArg WithLp.ofLp h) 0
        have hz : 1 / 2 - Real.sin a = 1 / 2 - Real.sin b := congrFun (congrArg WithLp.ofLp h) 2
        exact BentLoops.exists_int_of_eq hs (by linarith) (by linarith)
      fin_cases i <;> fin_cases j
      exacts [⟨rfl, (loop_injective hs 0 0 a b h).2⟩,
        absurd (loop_injective hs 0 1 a b h).1 (by decide), absurd h (loop_ne_outerLoop 0 a b),
        absurd (loop_injective hs 1 0 a b h).1 (by decide),
        ⟨rfl, (loop_injective hs 1 1 a b h).2⟩, absurd h (loop_ne_outerLoop 1 a b),
        absurd h.symm (loop_ne_outerLoop 0 b a), absurd h.symm (loop_ne_outerLoop 1 b a),
        ⟨rfl, h2 h⟩]

/-- The first two loops form a Hopf link. -/
theorem hopfLink_isotopicB_loops :
    Knot.hopfLink.IsotopicB (loops.sublink Fin.castSuccEmb) := by
  have hsub : loops.sublink Fin.castSuccEmb = pair 1 := by
    refine Knot.Link.ext fun i t => ?_
    change ![loop 1 0, loop 1 1, outerLoop] i.castSucc t = loop (smoothTransition 1) i t
    rw [smoothTransition.one]
    fin_cases i <;> rfl
  -- the first pair is the Hopf link with the second parameter half a period later
  have hrot : Knot.hopfLink.reparam (fun i t => t + ![0, π] i)
      (fun _ => contDiff_id.add contDiff_const)
      (fun i t => by
        rw [HasDerivAt.deriv (f := fun t : ℝ => t + ![0, π] i) ((hasDerivAt_id t).add_const _)]
        exact one_pos)
      (fun _ t => by ring) = pair 0 := by
    refine Knot.Link.ext fun i t => ?_
    change Knot.hopfCurve i (t + ![0, π] i) = loop (smoothTransition 0) i t
    rw [smoothTransition.zero]
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Knot.hopfCurve, loop, depth, stopCos, sub_eq_add_neg]
  have hfam : (pair 0).IsotopicB (pair 1) := by
    refine ⟨pair, fun i => ?_, rfl, rfl⟩
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => loop (smoothTransition p.1) i p.2 :=
      ((contDiff_loop i).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have h := Knot.Link.isotopic_reparam Knot.hopfLink (fun i t => t + ![0, π] i)
    (fun _ => contDiff_id.add contDiff_const)
    (fun i t => by
      rw [HasDerivAt.deriv (f := fun t : ℝ => t + ![0, π] i) ((hasDerivAt_id t).add_const _)]
      exact one_pos)
    (fun _ t => by ring)
  rw [hrot] at h
  rw [hsub]
  exact h.trans hfam

/-- The first two loops have linking number `-1`. -/
theorem linkingNumber_loops : loops.linkingNumber 0 1 = -1 := by
  have h := (hopfLink_isotopicB_loops.linkingNumber_eq 0 1).symm
  rw [Knot.Link.linkingNumber_sublink, Knot.Link.linkingNumber_hopfLink (by decide)] at h
  exact h

/-- The places of the strands. -/
def place : Fin 3 → ℝ := ![1 / 4, 3 / 4, 19 / 20]

/-- The places are different. -/
theorem place_injective : Function.Injective place := fun i j h => by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [place] at h

/-- The strands: a hook and two straight ones. -/
def strand (i : Fin 3) (s : ℝ) : ℝ × ℝ × ℝ :=
  (place i + ![13 / 20, 0, 0] i * hook ((2 * s - 1) / 4), ![1, 0, 0] i * bend s, 1 - s)

/-- The strands are smooth. -/
theorem contDiff_strand (i : Fin 3) : ContDiff ℝ ∞ (strand i) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_hook.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)))).prodMk
    ((contDiff_const.mul BentLoops.contDiff_bend).prodMk (contDiff_const.sub contDiff_id))

/-- The ends of the strands lie over their places. -/
theorem strand_ends (i : Fin 3) :
    strand i 0 = (place i, 0, 1) ∧ strand i 1 = (place i, 0, 0) := by
  constructor <;> fin_cases i <;>
    norm_num [strand, hook, bend, smoothTransition.zero_of_nonpos]

/-- The strands do not meet at the same height. -/
theorem strand_injective (i i' : Fin 3) (s : ℝ) (h : strand i s = strand i' s) : i = i' := by
  have h0 : ∀ k : Fin 3, k ≠ 0 → strand 0 s ≠ strand k s := by
    intro k hk he
    obtain ⟨hx, hy, -⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    have hh := hook_mem ((2 * s - 1) / 4)
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · simp [place] at hx hy
      rw [bend, mul_eq_zero] at hy
      rcases hy with hb | hb
      · have hv : 1 / 16 ≤ ((2 * s - 1) / 4) ^ 2 := by
          by_contra hv
          exact (smoothTransition.pos_of_pos (x := 1 / 16 - ((2 * s - 1) / 4) ^ 2)
            (by linarith)).ne' hb
        rw [hook_of_le (by linarith)] at hx
        norm_num at hx
      · rw [hb, hook_zero] at hx
        norm_num at hx
    · simp [place] at hx
      linarith [hh.2]
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne i' 0 with rfl | hi'
  · rfl
  · exact absurd h (h0 i' hi')
  · exact absurd h.symm (h0 i hi)
  · have hx : (strand i s).1 = (strand i' s).1 := by rw [h]
    obtain rfl | rfl : i = 1 ∨ i = 2 := (by omega) <;>
      obtain rfl | rfl : i' = 1 ∨ i' = 2 := (by omega) <;>
      first | rfl | (simp [strand, place] at hx; norm_num at hx)

/-- Between their ends the strands are inside the box. -/
theorem strand_mem_openBox (i : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    strand i s ∈ openBox 1 1 := by
  have hh := hook_mem ((2 * s - 1) / 4)
  obtain ⟨hl, hr⟩ := abs_lt.1 (BentLoops.abs_bend_lt (u := 1) 1 (Ioo_subset_Icc_self hs))
  simp [smoothTransition.one] at hl hr
  refine ⟨?_, ?_, ?_, ?_, by simp [strand, hs.2], by simp [strand, hs.1]⟩ <;>
    fin_cases i <;> simp [strand, place] <;> linarith [hh.1, hh.2]

/-- The strands selected by `f`, numbered as `f` says, in the unit box. -/
def clasp {n : ℕ} (f : Fin n ↪ Fin 3) : TangleB n 0 :=
  ofStrands 1 1 one_pos one_pos (fun i => strand (f i)) (fun i => contDiff_strand (f i))
    (fun i s _ h => by
      have hd : HasDerivAt (fun s => (strand (f i) s).2.2) (-1) s :=
        (hasDerivAt_id s).const_sub 1
      have h' := ((contDiff_strand (f i)).differentiable (by simp) s).hasDerivAt
      have h3 : HasDerivAt (fun s => (strand (f i) s).2.2) (deriv (strand (f i)) s).2.2 s :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).comp_hasDerivAt s h')
      rw [h] at h3
      exact absurd (hd.unique h3) (by norm_num))
    (fun i i' s _ s' _ h => by
      obtain rfl : s = s' := by
        have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
        simpa [strand] using this
      exact ⟨f.injective (strand_injective _ _ s h), rfl⟩)
    (fun i _ hs => strand_mem_openBox (f i) hs)
    (fun i => by
      rw [(strand_ends (f i)).1]
      refine ⟨?_, ?_, rfl, Or.inr rfl⟩ <;> generalize f i = k <;> fin_cases k <;>
        norm_num [place])
    (fun i => by
      rw [(strand_ends (f i)).2]
      refine ⟨?_, ?_, rfl, Or.inl rfl⟩ <;> generalize f i = k <;> fin_cases k <;>
        norm_num [place])

/-- The arcs of the clasp are the selected strands. -/
theorem clasp_arc {n : ℕ} (f : Fin n ↪ Fin 3) (i : Fin n) : (clasp f).arc i = strand (f i) :=
  rfl

/-- The selected strands form a string link. -/
theorem clasp_isStringLink {n : ℕ} (f : Fin n ↪ Fin 3) :
    (clasp f).IsStringLink (fun i => place (f i)) :=
  ⟨rfl, fun i => strand_ends (f i)⟩

/-- The straight strands stay in the plane `y = 0`. -/
theorem strand_snd_fst {i : Fin 3} (hi : i ≠ 0) (s : ℝ) : (strand i s).2.1 = 0 := by
  fin_cases i <;> simp_all [strand]

/-- Renumbering the strands keeps the tangle up to fixed-end isotopy. -/
theorem clasp_fixedEndIsotopic {n : ℕ} (f : Fin n ↪ Fin 3) (σ : Equiv.Perm (Fin n)) :
    (clasp f).FixedEndIsotopic (clasp (σ.toEmbedding.trans f)) :=
  IsReparam.fixedEndIsotopic ⟨σ.symm, 1, fun _ t => t, fun _ t => t, rfl, rfl,
    fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => by
      simp [clasp_arc]⟩, fun j => j.elim0⟩

/-- On the returning arcs the sine is large or the cosine is negative. -/
theorem cos_nonpos_or_lt_abs_sin {A t : ℝ} (hA : A ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ioo (Real.arcsin A) (2 * π - Real.arcsin A)) :
    Real.cos t ≤ 0 ∨ A < |Real.sin t| := by
  have h0 : 0 ≤ Real.arcsin A := Real.arcsin_nonneg.2 hA.1
  have h2 : Real.arcsin A ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hv : Real.sin (Real.arcsin A) = A := Real.sin_arcsin (by linarith [hA.1]) hA.2
  obtain ⟨hl, hr⟩ := ht
  rcases le_or_gt t (π / 2) with h | h
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(π / 2) ≤ Real.arcsin A by linarith [Real.pi_pos]) h hl
    exact Or.inr (lt_of_lt_of_le (hv ▸ this) (le_abs_self _))
  · rcases le_or_gt t (3 * π / 2) with h' | h'
    · exact Or.inl (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith))
    · have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t - 2 * π)
        (y := -Real.arcsin A) (by linarith) (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi, Real.sin_neg, hv] at h3
      exact Or.inr (lt_of_lt_of_le (by linarith) (neg_le_abs _))

/-- **The loops close the strands.**  Each loop runs down its strand and returns through points
of the plane `y = 0` whose projections avoid the box. -/
theorem loops_through_strand (i : Fin 3) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧ g 1 < g 0 + 2 * π ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        loops i (g s) = !₂[(strand i s).1, (strand i s).2.1, (strand i s).2.2]) ∧
      ∀ t ∈ Ioo (g 1) (g 0 + 2 * π),
        loops i t 1 = 0 ∧ ¬(loops i t 0 ∈ Icc (0 : ℝ) 1 ∧ loops i t 2 ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨A, hA0, hA1, hAi⟩ : ∃ A : ℝ, 0 < A ∧ A ≤ 1 / 2 ∧ A = ![(1 : ℝ) / 4, 1 / 4, 1 / 2] i := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> fin_cases i <;> norm_num
  refine ⟨fun s => Real.arcsin ((2 * s - 1) * A),
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn, fun a ha b hb hab => ?_, ?_,
    fun s hs => ?_, fun t ht => ?_⟩
  · exact Real.strictMonoOn_arcsin ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
      ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩ (by nlinarith)
  · dsimp only
    have h1 := Real.arcsin_le_pi_div_two ((2 * (1 : ℝ) - 1) * A)
    have h0 := Real.neg_pi_div_two_le_arcsin ((2 * (0 : ℝ) - 1) * A)
    norm_num at h0 h1 ⊢
    linarith [Real.pi_pos]
  · have hv : -(1 / 2) ≤ (2 * s - 1) * A ∧ (2 * s - 1) * A ≤ 1 / 2 :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hn := Real.sin_arcsin (show -1 ≤ (2 * s - 1) * A by linarith [hv.1]) (by linarith [hv.2])
    have hc : 1 / 2 ≤ Real.cos (Real.arcsin ((2 * s - 1) * A)) := by
      rw [Real.cos_arcsin]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hv.1, hv.2]
    dsimp only
    generalize Real.arcsin ((2 * s - 1) * A) = θ at hn hc ⊢
    have hstop := BentLoops.stopCos_one_of_le hc
    subst hAi
    change ![loop 1 0, loop 1 1, outerLoop] i θ = _
    ext j
    fin_cases i <;> fin_cases j <;> simp at hn ⊢ <;>
      simp [loop, outerLoop, strand, place, bend, depth, hstop, hn,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * Real.cos θ by linarith),
        div_eq_mul_inv] <;> ring
  · have ht' : t ∈ Ioo (Real.arcsin A) (2 * π - Real.arcsin A) := by
      have h1 : Real.arcsin ((2 * (0 : ℝ) - 1) * A) = -Real.arcsin A := by
        rw [show (2 * (0 : ℝ) - 1) * A = -A by ring, Real.arcsin_neg]
      have h2 : (2 * (1 : ℝ) - 1) * A = A := by ring
      simp only [h1, h2] at ht
      exact ⟨ht.1, by linarith [ht.2]⟩
    have hsc := cos_nonpos_or_lt_abs_sin ⟨hA0.le, by linarith⟩ ht'
    subst hAi
    change ![loop 1 0, loop 1 1, outerLoop] i t 1 = 0 ∧ _
    refine ⟨?_, ?_⟩
    · fin_cases i
      · change depth 1 (Real.cos t) (Real.sin t) * Real.sin t = 0
        rcases hsc with hc | hc
        · simp [depth, smoothTransition.zero_of_nonpos (show 2 * Real.cos t ≤ 0 by linarith)]
        · simp at hc
          have : (1 : ℝ) / 16 ≤ Real.sin t ^ 2 := by nlinarith [sq_abs (Real.sin t)]
          rw [depth, smoothTransition.zero_of_nonpos
            (show 1 / 16 - Real.sin t ^ 2 ≤ 0 by linarith)]
          ring
      · rfl
      · rfl
    · change ¬(![loop 1 0, loop 1 1, outerLoop] i t 0 ∈ _ ∧
        ![loop 1 0, loop 1 1, outerLoop] i t 2 ∈ _)
      rintro ⟨hx, hz⟩
      have hc : Real.cos t ≤ 0 := by
        refine hsc.resolve_right (not_lt.2 (abs_le.2 ?_))
        fin_cases i <;> simp [loop, outerLoop] at hz ⊢ <;> constructor <;> linarith [hz.1, hz.2]
      have hstop := BentLoops.stopCos_of_le (s := 1) (show Real.cos t ≤ 1 / 4 by linarith)
      fin_cases i <;> simp [loop, outerLoop, hstop] at hx <;>
        linarith [hx.1, hx.2, (hook_mem (Real.sin t)).2]

end ClaspLoops

end TangleB

end
