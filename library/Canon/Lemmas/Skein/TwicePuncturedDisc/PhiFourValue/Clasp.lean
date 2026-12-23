/-
The link of the two loops of the plumbing is moved to two circles.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Circles
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Link

/-!
# The link of the two loops of the plumbing over two circles

The plumbing carries two curves of the once-punctured torus which cross once to two loops in the
thickened twice-punctured disc, around its two holes.  The two loops are moved to the circle of
radius `7 / 4` about the centre of the right hole and to a tilted circle which goes around the left
hole, without changing the order of the two loops over their common points.

## Main definitions and results

* `Skein.TwicePuncturedDisc.Plumbing.IsLoopPolar.circlePair`: the vertical bands over the two
  circles.
* `Skein.TwicePuncturedDisc.Plumbing.IsLoopPolar.thread_loopPair_eq`: threading along the two
  loops is threading along the two circles.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing.IsLoopPolar

variable {R : Type*} [CommRing R] (A : Rˣ) {ρ φ φ' : Fin 2 → ℝ → ℝ}

/-- **The heights of the two loops are replaced** by `0` for the first loop and by `4 / 5 - y` for
the second one, `y` the second coordinate in the plane. -/
theorem exists_thread_heights (h : IsLoopPolar ρ φ φ') {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k)
    (hm : m 1 + r 1 < m 0 - r 0) (P : Fin 2 → R[X]) :
    ∃ s : ℝ, 0 < s ∧ (∀ t t', 2 + ρ 0 t * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') →
        ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
        s + s < |0 - (4 / 5 - ρ 1 t' * sin (φ 1 t'))|) ∧
      threadFamily (thickenedOrientation orientation) A P (fun k =>
          verticalBand (fun t => toDisc (planeMap (![loopY, loopX] k t)))
            (fun t => planeHeight (![loopY, loopX] k t) +
              (level (m k + r k) + level (m k - r k)) / 2)
            ((level (m k + r k) - level (m k - r k)) / 2)) =
        threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
          (fun t => toDisc !₂[![2, -2] i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)])
          (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i) s := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ℝ, b = fun k => (level (m k + r k) + level (m k - r k)) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℝ, w = fun k => (level (m k + r k) - level (m k - r k)) / 2 :=
    ⟨_, rfl⟩
  have hlt : b 1 + w 1 < b 0 - w 0 := by
    have := strictMono_level hm
    rw [hb, hw]
    simp only
    linarith
  -- the heights of the second loop over the common points
  have hcommon : ∀ t t', 2 + ρ 0 t * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') →
      ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
      4 / 5 < ρ 1 t' * sin (φ 1 t') ∧ planeHeight (loopX t') + b 1 + w 1 < b 0 - w 0 ∨
        ρ 1 t' * sin (φ 1 t') < 4 / 5 ∧ b 0 + w 0 < planeHeight (loopX t') + b 1 - w 1 := by
    intro t t' hx hy
    have he : planeMap (loopX t') = planeMap (loopY t) := by
      rw [planeMap_eq_mk, planeMap_eq_mk (loopY t), (h.left t').1, (h.left t').2, (h.right t).1,
        (h.right t).2, hx, hy]
    rcases common_loopX_loopY he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [(h.right t).2, hy] at h1
      exact ⟨h1, by linarith⟩
    · right
      rw [(h.right t).2, hy] at h1
      refine ⟨h1, ?_⟩
      have := h2 (m 1 - r 1) (m 0 + r 0)
      rw [hb, hw]
      simp only
      linarith
  have hh : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - q.1) * (planeHeight (![loopY, loopX] i q.2) + b i) +
        q.1 * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i q.2) := by
    intro i
    refine ((contDiff_const.sub contDiff_fst).mul (ContDiff.add ?_ contDiff_const)).add
      (contDiff_fst.mul ?_)
    · refine ContDiff.comp (g := fun t => planeHeight (![loopY, loopX] i t)) ?_ contDiff_snd
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, planeHeight_loopY]
        exact contDiff_const
      · exact contDiff_planeHeight_loopX
    · refine ContDiff.comp
        (g := ![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i) ?_ contDiff_snd
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.sub
          ((h.contDiff_radius 1).mul (contDiff_sin.comp (h.contDiff_angle 1)))
  have hhp : ∀ i u t, (1 - u) * (planeHeight (![loopY, loopX] i (t + 1)) + b i) +
        u * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i (t + 1)) =
      (1 - u) * (planeHeight (![loopY, loopX] i t) + b i) +
        u * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i t) := by
    intro i u t
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, planeHeight_loopY]
    · change (1 - u) * (planeHeight (loopX (t + 1)) + b 1) +
          u * (4 / 5 - ρ 1 (t + 1) * sin (φ 1 (t + 1))) =
        (1 - u) * (planeHeight (loopX t) + b 1) + u * (4 / 5 - ρ 1 t * sin (φ 1 t))
      rw [planeHeight_loopX_add_one, h.radius_add_one, h.angle_add_one, sin_add_two_pi]
  have hw0 : ∀ i, 0 < w i := fun i => by
    have := strictMono_level (by linarith [hr i] : m i - r i < m i + r i)
    rw [hw]
    simp only
    linarith
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t',
      ![2, -2] 0 + ρ 0 t * cos (φ 0 t) = ![2, -2] 1 + ρ 1 t' * cos (φ 1 t') →
      ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
      (1 - u) * (planeHeight (![loopY, loopX] 0 t) + b 0) +
        u * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] 0 t) ≠
      (1 - u) * (planeHeight (![loopY, loopX] 1 t') + b 1) +
        u * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] 1 t') := by
    intro u hu t t' hx hy heq
    change (1 - u) * (planeHeight (loopY t) + b 0) + u * 0 =
      (1 - u) * (planeHeight (loopX t') + b 1) + u * (4 / 5 - ρ 1 t' * sin (φ 1 t')) at heq
    rw [planeHeight_loopY, zero_add, mul_zero, add_zero] at heq
    have h0 := hw0 0
    have h1 := hw0 1
    rcases hcommon t t' hx hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := convex_Ioi (0 : ℝ) (by linarith : 0 < b 0 - (planeHeight (loopX t') + b 1))
        (sub_pos.2 e1) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
      linarith
    · have := convex_Ioi (0 : ℝ) (by linarith : 0 < planeHeight (loopX t') + b 1 - b 0)
        (sub_pos.2 e1) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
      linarith
  have hs₀ : ∀ t t', ![2, -2] 0 + ρ 0 t * cos (φ 0 t) = ![2, -2] 1 + ρ 1 t' * cos (φ 1 t') →
      ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
      w 0 + w 1 < |(1 - 0) * (planeHeight (![loopY, loopX] 0 t) + b 0) +
        0 * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] 0 t) -
      ((1 - 0) * (planeHeight (![loopY, loopX] 1 t') + b 1) +
        0 * (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] 1 t'))| := by
    intro t t' hx hy
    change w 0 + w 1 < |(1 - 0) * (planeHeight (loopY t) + b 0) + 0 * 0 -
      ((1 - 0) * (planeHeight (loopX t') + b 1) + 0 * (4 / 5 - ρ 1 t' * sin (φ 1 t')))|
    rw [planeHeight_loopY]
    rcases hcommon t t' hx hy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact lt_abs.2 (Or.inl (by linarith))
    · exact lt_abs.2 (Or.inr (by linarith))
  obtain ⟨s, hs, hs1, key⟩ := exists_thread_polarPair_eq A (a := ![2, -2])
    (σ := fun i q => ρ i q.2) (φ := φ) (φ' := φ') (r₀ := w)
    (fun i => (h.contDiff_radius i).comp contDiff_snd) h.contDiff_angle hh
    (fun i _ t => h.radius_add_one i t) h.angle_add_one hhp h.hasDerivAt_angle h.deriv_angle_pos
    (fun _ _ i t => h.radius_pos i t) (fun _ _ i t => h.mem_interior i t) hne hw0 hs₀ P
  refine ⟨s, hs, fun t t' hx hy => ?_, ?_⟩
  · have := hs1 t t' hx hy
    simp only [sub_self, zero_mul, zero_add, one_mul] at this
    exact this
  · simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at key
    refine Eq.trans (congrArg _ (funext fun k => ?_)) key
    rw [hb, hw]
    simp only [h.planeMap_eq]

/-- **The first loop is moved to the circle** of radius `7 / 4` about `(2, 0)`, along the rays from
the centre of the right hole. -/
theorem exists_thread_right (h : IsLoopPolar ρ φ φ') {s : ℝ} (hs : 0 < s)
    (hs' : ∀ t t', 2 + ρ 0 t * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') →
      ρ 0 t * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
      s + s < |0 - (4 / 5 - ρ 1 t' * sin (φ 1 t'))|) (P : Fin 2 → R[X]) :
    ∃ s' : ℝ, 0 < s' ∧ (∀ t t', 2 + 7 / 4 * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') →
        7 / 4 * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
        s' + s' < |0 - (4 / 5 - ρ 1 t' * sin (φ 1 t'))|) ∧
      threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
          (fun t => toDisc !₂[![2, -2] i + ρ i t * cos (φ i t), ρ i t * sin (φ i t)])
          (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i) s) =
        threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
          (fun t => toDisc !₂[![2, -2] i + ![fun _ => 7 / 4, ρ 1] i t * cos (φ i t),
            ![fun _ => 7 / 4, ρ 1] i t * sin (φ i t)])
          (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i) s' := by
  obtain ⟨s', hs1, hs2, key⟩ := exists_thread_polarPair_eq A (a := ![2, -2])
    (σ := ![fun q => (1 - q.1) * ρ 0 q.2 + q.1 * (7 / 4), fun q => ρ 1 q.2]) (φ := φ) (φ' := φ')
    (h := ![fun _ => 0, fun q => 4 / 5 - ρ 1 q.2 * sin (φ 1 q.2)]) (r₀ := fun _ => s)
    (fun i => by
      fin_cases i
      · exact ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_radius 0).comp contDiff_snd)).add
          (contDiff_fst.mul contDiff_const)
      · exact (h.contDiff_radius 1).comp contDiff_snd) h.contDiff_angle
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.sub (((h.contDiff_radius 1).comp contDiff_snd).mul
          (contDiff_sin.comp ((h.contDiff_angle 1).comp contDiff_snd))))
    (fun i u t => by
      fin_cases i
      · change (1 - u) * ρ 0 (t + 1) + u * (7 / 4) = (1 - u) * ρ 0 t + u * (7 / 4)
        rw [h.radius_add_one]
      · exact h.radius_add_one 1 t) h.angle_add_one
    (fun i u t => by
      fin_cases i
      · rfl
      · change 4 / 5 - ρ 1 (t + 1) * sin (φ 1 (t + 1)) = 4 / 5 - ρ 1 t * sin (φ 1 t)
        rw [h.radius_add_one, h.angle_add_one, sin_add_two_pi]) h.hasDerivAt_angle
    h.deriv_angle_pos
    (fun u hu i t => by
      fin_cases i
      · exact convex_Ioi (0 : ℝ) (h.radius_pos 0 t) (by norm_num : (0 : ℝ) < 7 / 4)
          (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
      · exact h.radius_pos 1 t)
    (fun u hu i t => by
      fin_cases i
      · exact segment_mem_interior_twicePuncturedDisc (Or.inl rfl) (cos_sq_add_sin_sq _)
          (h.radius_pos 0 t) (by norm_num) hu (h.mem_interior 0 t) (sideCircle_mem _) (by norm_num)
          (h.far 0 t)
      · exact h.mem_interior 1 t)
    (fun u hu t t' hx hy heq => by
      change 2 + ((1 - u) * ρ 0 t + u * (7 / 4)) * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') at hx
      change ((1 - u) * ρ 0 t + u * (7 / 4)) * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') at hy
      change 0 = 4 / 5 - ρ 1 t' * sin (φ 1 t') at heq
      have hs : ρ 1 t' * sin (φ 1 t') = 4 / 5 := by linarith
      refine ne_of_right_segment (sin_sq_add_cos_sq (φ 0 t)) (h.radius_pos 0 t) hu rfl
        (h.right_gt t) (h.right_low t) ?_ (fun h2 => ?_) (hy.trans hs)
      · rw [hx]
        exact h.left_lt t'
      · rw [hx] at h2 ⊢
        rw [← hs]
        exact h.left_low t' h2 (by linarith) hs.le)
    (fun _ => hs) (fun t t' hx hy => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, zero_mul,
        add_zero] at hx hy ⊢
      exact hs' t t' hx hy) P
  refine ⟨s', hs1, fun t t' hx hy => ?_, ?_⟩
  · have := hs2 t t'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, one_mul, zero_mul,
      zero_add] at this
    exact this hx hy
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (key.trans (congrArg _ (funext fun i => ?_)))
    · fin_cases i
      · simp
      · rfl
    · fin_cases i
      · simp
      · rfl

/-- **The second loop is moved to the circle** of the curve `Φ₄`, along the rays from the centre of
the left hole. -/
theorem exists_thread_left (h : IsLoopPolar ρ φ φ') {s : ℝ} (hs : 0 < s)
    (hs' : ∀ t t', 2 + 7 / 4 * cos (φ 0 t) = -2 + ρ 1 t' * cos (φ 1 t') →
      7 / 4 * sin (φ 0 t) = ρ 1 t' * sin (φ 1 t') →
      s + s < |0 - (4 / 5 - ρ 1 t' * sin (φ 1 t'))|) (P : Fin 2 → R[X]) :
    ∃ s' : ℝ, 0 < s' ∧
      (∀ t t', 2 + 7 / 4 * cos (φ 0 t) = -2 + leftRadius (φ 1 t') * cos (φ 1 t') →
        7 / 4 * sin (φ 0 t) = leftRadius (φ 1 t') * sin (φ 1 t') →
        s' + s' < |0 - (4 / 5 - leftRadius (φ 1 t') * sin (φ 1 t'))|) ∧
      threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
          (fun t => toDisc !₂[![2, -2] i + ![fun _ => 7 / 4, ρ 1] i t * cos (φ i t),
            ![fun _ => 7 / 4, ρ 1] i t * sin (φ i t)])
          (![fun _ => 0, fun t => 4 / 5 - ρ 1 t * sin (φ 1 t)] i) s) =
        threadFamily (thickenedOrientation orientation) A P fun i => verticalBand
          (fun t => toDisc !₂[![2, -2] i + ![fun _ => 7 / 4, leftRadius] i (φ i t) * cos (φ i t),
            ![fun _ => 7 / 4, leftRadius] i (φ i t) * sin (φ i t)])
          (![fun _ => 0, fun t => 4 / 5 - leftRadius (φ 1 t) * sin (φ 1 t)] i) s' := by
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * ρ 1 q.2 + q.1 * leftRadius (φ 1 q.2) :=
    ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_radius 1).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_leftRadius.comp ((h.contDiff_angle 1).comp contDiff_snd)))
  have hτp : ∀ u t, (1 - u) * ρ 1 (t + 1) + u * leftRadius (φ 1 (t + 1)) =
      (1 - u) * ρ 1 t + u * leftRadius (φ 1 t) := fun u t => by
    rw [h.radius_add_one, h.angle_add_one, leftRadius, leftRadius, cos_add_two_pi]
  obtain ⟨s', hs1, hs2, key⟩ := exists_thread_polarPair_eq A (a := ![2, -2])
    (σ := ![fun _ => 7 / 4, fun q => (1 - q.1) * ρ 1 q.2 + q.1 * leftRadius (φ 1 q.2)]) (φ := φ)
    (φ' := φ') (h := ![fun _ => 0, fun q => 4 / 5 -
      ((1 - q.1) * ρ 1 q.2 + q.1 * leftRadius (φ 1 q.2)) * sin (φ 1 q.2)]) (r₀ := fun _ => s)
    (fun i => by
      fin_cases i
      exacts [contDiff_const, hτ]) h.contDiff_angle
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const.sub (hτ.mul
          (contDiff_sin.comp ((h.contDiff_angle 1).comp contDiff_snd))))
    (fun i u t => by
      fin_cases i
      exacts [rfl, hτp u t]) h.angle_add_one
    (fun i u t => by
      fin_cases i
      · rfl
      · change 4 / 5 - ((1 - u) * ρ 1 (t + 1) + u * leftRadius (φ 1 (t + 1))) * sin (φ 1 (t + 1)) =
          4 / 5 - ((1 - u) * ρ 1 t + u * leftRadius (φ 1 t)) * sin (φ 1 t)
        rw [hτp, h.angle_add_one, sin_add_two_pi]) h.hasDerivAt_angle
    h.deriv_angle_pos
    (fun u hu i t => by
      fin_cases i
      · exact (by norm_num : (0 : ℝ) < 7 / 4)
      · exact convex_Ioi (0 : ℝ) (h.radius_pos 1 t)
          (zero_lt_one.trans (leftRadius_mem (φ 1 t)).1) (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel 1 u))
    (fun u hu i t => by
      fin_cases i
      · exact sideCircle_mem _
      · exact segment_mem_interior_twicePuncturedDisc (Or.inr rfl) (cos_sq_add_sin_sq _)
          (h.radius_pos 1 t) (zero_lt_one.trans (leftRadius_mem (φ 1 t)).1) hu (h.mem_interior 1 t)
          (leftRadius_mem_interior _) (leftRadius_mem _).2 (h.far 1 t))
    (fun u hu t t' hx hy heq => by
      change 2 + 7 / 4 * cos (φ 0 t) =
        -2 + ((1 - u) * ρ 1 t' + u * leftRadius (φ 1 t')) * cos (φ 1 t') at hx
      change 7 / 4 * sin (φ 0 t) =
        ((1 - u) * ρ 1 t' + u * leftRadius (φ 1 t')) * sin (φ 1 t') at hy
      change 0 = 4 / 5 - ((1 - u) * ρ 1 t' + u * leftRadius (φ 1 t')) * sin (φ 1 t') at heq
      refine ne_of_left_segment (sin_sq_add_cos_sq (φ 1 t')) (h.radius_pos 1 t') hu rfl
        (leftRadius_mem _).1 (leftRadius_mem _).2 (leftRadius_sq _) (h.left_lt t') (h.left_low t')
        ?_ (by linarith)
      rw [← hx, ← hy]
      linear_combination (7 / 4) ^ 2 * sin_sq_add_cos_sq (φ 0 t))
    (fun _ => hs) (fun t t' hx hy => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, zero_mul,
        add_zero] at hx hy ⊢
      exact hs' t t' hx hy) P
  refine ⟨s', hs1, fun t t' hx hy => ?_, ?_⟩
  · have := hs2 t t'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, one_mul, zero_mul,
      zero_add] at this
    exact this hx hy
  · refine Eq.trans (congrArg _ (funext fun i => ?_)) (key.trans (congrArg _ (funext fun i => ?_)))
    · fin_cases i
      · rfl
      · simp
    · fin_cases i
      · rfl
      · simp

/-- The vertical bands over the circle of radius `7 / 4` about `(2, 0)`, at the height `0`, and over
the circle of the curve `Φ₄`, at the heights `16 d y / 39` for `y` the second coordinate in the
plane, which are `d sin θ` for `θ` the angle about the centre `(-3 / 2, 0)` of the circle.  The
circles are run through with the angles `φ` about the centres of the two holes. -/
def circlePair (φ : Fin 2 → ℝ → ℝ) (d : ℝ) (i : Fin 2) :
    ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ :=
  verticalBand
    (fun t => toDisc !₂[![2, -2] i + ![fun _ => 7 / 4, leftRadius] i (φ i t) * cos (φ i t),
      ![fun _ => 7 / 4, leftRadius] i (φ i t) * sin (φ i t)])
    (![fun _ => 0, fun t => 16 / 39 * d * (leftRadius (φ 1 t) * sin (φ 1 t))] i)
    (![heightSquash (1, 1 / 4 * 1), 1 / 4] i)

/-- **The heights of the circle of the curve `Φ₄` are tilted** from `4 / 5 - y` to `-32 y / 39`, for
`y` the second coordinate in the plane. -/
theorem thread_tilt (h : IsLoopPolar ρ φ φ') {s : ℝ} (hs : 0 < s)
    (hs' : ∀ t t', 2 + 7 / 4 * cos (φ 0 t) = -2 + leftRadius (φ 1 t') * cos (φ 1 t') →
      7 / 4 * sin (φ 0 t) = leftRadius (φ 1 t') * sin (φ 1 t') →
      s + s < |0 - (4 / 5 - leftRadius (φ 1 t') * sin (φ 1 t'))|) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (fun i => verticalBand
        (fun t => toDisc !₂[![2, -2] i + ![fun _ => 7 / 4, leftRadius] i (φ i t) * cos (φ i t),
          ![fun _ => 7 / 4, leftRadius] i (φ i t) * sin (φ i t)])
        (![fun _ => 0, fun t => 4 / 5 - leftRadius (φ 1 t) * sin (φ 1 t)] i) s) =
      threadFamily (thickenedOrientation orientation) A P (circlePair φ (-2)) := by
  have hy : ContDiff ℝ ∞ fun q : ℝ × ℝ => leftRadius (φ 1 q.2) * sin (φ 1 q.2) :=
    (contDiff_leftRadius.comp ((h.contDiff_angle 1).comp contDiff_snd)).mul
      (contDiff_sin.comp ((h.contDiff_angle 1).comp contDiff_snd))
  have hyp : ∀ t, leftRadius (φ 1 (t + 1)) * sin (φ 1 (t + 1)) =
      leftRadius (φ 1 t) * sin (φ 1 t) := fun t => by
    rw [h.angle_add_one, leftRadius, leftRadius, cos_add_two_pi, sin_add_two_pi]
  obtain ⟨hη, hη', -⟩ := heightSquash_one_quarter
  -- the second coordinates of the common points
  have hcross : ∀ t t', 2 + 7 / 4 * cos (φ 0 t) = -2 + leftRadius (φ 1 t') * cos (φ 1 t') →
      7 / 4 * sin (φ 0 t) = leftRadius (φ 1 t') * sin (φ 1 t') →
      1 < leftRadius (φ 1 t') * sin (φ 1 t') ∨ leftRadius (φ 1 t') * sin (φ 1 t') < -1 :=
    fun t t' e1 e2 => (lt_abs.1 (one_lt_abs_of_circles e1 e2)).imp_right fun h => by linarith
  have key := thread_polarPair_eq A (a := ![2, -2])
    (σ := fun i q => ![fun _ => 7 / 4, leftRadius] i (φ i q.2)) (φ := φ) (φ' := φ')
    (h := ![fun _ => 0, fun q => (1 - q.1) * (4 / 5 - leftRadius (φ 1 q.2) * sin (φ 1 q.2)) +
      q.1 * (16 / 39 * -2 * (leftRadius (φ 1 q.2) * sin (φ 1 q.2)))]) (r₀ := fun _ => s)
    (r₁ := ![heightSquash (1, 1 / 4 * 1), 1 / 4])
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_leftRadius.comp ((h.contDiff_angle 1).comp contDiff_snd)) h.contDiff_angle
    (fun i => by
      fin_cases i
      · exact contDiff_const
      · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub hy)).add
          (contDiff_fst.mul (contDiff_const.mul hy)))
    (fun i u t => by
      fin_cases i
      · rfl
      · change leftRadius (φ 1 (t + 1)) = leftRadius (φ 1 t)
        rw [h.angle_add_one, leftRadius, leftRadius, cos_add_two_pi]) h.angle_add_one
    (fun i u t => by
      fin_cases i
      · rfl
      · change (1 - u) * (4 / 5 - leftRadius (φ 1 (t + 1)) * sin (φ 1 (t + 1))) +
            u * (16 / 39 * -2 * (leftRadius (φ 1 (t + 1)) * sin (φ 1 (t + 1)))) =
          (1 - u) * (4 / 5 - leftRadius (φ 1 t) * sin (φ 1 t)) +
            u * (16 / 39 * -2 * (leftRadius (φ 1 t) * sin (φ 1 t)))
        rw [hyp]) h.hasDerivAt_angle
    h.deriv_angle_pos
    (fun u hu i t => by
      fin_cases i
      · exact (by norm_num : (0 : ℝ) < 7 / 4)
      · exact zero_lt_one.trans (leftRadius_mem (φ 1 t)).1)
    (fun u hu i t => by
      fin_cases i
      exacts [sideCircle_mem _, leftRadius_mem_interior _])
    (fun u hu t t' e1 e2 heq => by
      change 0 = (1 - u) * (4 / 5 - leftRadius (φ 1 t') * sin (φ 1 t')) +
        u * (16 / 39 * -2 * (leftRadius (φ 1 t') * sin (φ 1 t'))) at heq
      rcases hcross t t' e1 e2 with h1 | h1
      · have := convex_Ioi (0 : ℝ) (by linarith : 0 < leftRadius (φ 1 t') * sin (φ 1 t') - 4 / 5)
          (by linarith : 0 < 32 / 39 * (leftRadius (φ 1 t') * sin (φ 1 t'))) (sub_nonneg.2 hu.2)
          hu.1 (sub_add_cancel 1 u)
        rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
        linarith
      · have := convex_Ioi (0 : ℝ) (by linarith : 0 < 4 / 5 - leftRadius (φ 1 t') * sin (φ 1 t'))
          (by linarith : 0 < -(32 / 39 * (leftRadius (φ 1 t') * sin (φ 1 t')))) (sub_nonneg.2 hu.2)
          hu.1 (sub_add_cancel 1 u)
        rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
        linarith)
    (fun _ => hs) (fun i => by
      fin_cases i
      exacts [hη, by norm_num])
    (fun t t' e1 e2 => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, zero_mul,
        add_zero] at e1 e2 ⊢
      exact hs' t t' e1 e2)
    (fun t t' e1 e2 => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, one_mul, zero_mul,
        zero_add] at e1 e2 ⊢
      rcases hcross t t' e1 e2 with h1 | h1
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))) P
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (key.trans (congrArg _ (funext fun i => ?_)))
  · fin_cases i
    · rfl
    · simp
  · fin_cases i
    · rfl
    · simp [circlePair]

/-- **The link of the two loops of the plumbing over two circles.**  Threading two polynomials along
the two loops of the plumbing, with the first loop above the second over their crossing in the
torus, is threading them along the vertical bands over the two circles with `d = -2`. -/
theorem thread_loopPair_eq (h : IsLoopPolar ρ φ φ') {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k)
    (hm : m 1 + r 1 < m 0 - r 0) (P : Fin 2 → R[X]) :
    threadFamily (thickenedOrientation orientation) A P (fun k =>
        verticalBand (fun t => toDisc (planeMap (![loopY, loopX] k t)))
          (fun t => planeHeight (![loopY, loopX] k t) +
            (level (m k + r k) + level (m k - r k)) / 2)
          ((level (m k + r k) - level (m k - r k)) / 2)) =
      threadFamily (thickenedOrientation orientation) A P (circlePair φ (-2)) := by
  obtain ⟨s₀, h₀, h₀', e₀⟩ := h.exists_thread_heights A hr hm P
  obtain ⟨s₁, h₁, h₁', e₁⟩ := h.exists_thread_right A h₀ h₀' P
  obtain ⟨s₂, h₂, h₂', e₂⟩ := h.exists_thread_left A h₁ h₁' P
  exact e₀.trans (e₁.trans (e₂.trans (h.thread_tilt A h₂ h₂' P)))

end Skein.TwicePuncturedDisc.Plumbing.IsLoopPolar
