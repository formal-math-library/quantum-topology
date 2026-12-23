/-
Planar arcs in the complement of a finite set in an open convex set are equivalent.
-/
import Canon.Lemmas.Skein.Relative.Rails.SubArc

/-!
# Planar arcs in a convex region

In the complement `D \ X` of a finite set `X` in an open convex subset `D` of the plane any two
smooth embedded arcs are joined by a chain of arcs in which, of any two consecutive arcs, one is
a sub-arc of the other (`Skein.eqvGen_planeSubArcStep_of_convex`).

The proof moves an arc in three ways.  Near its midpoint an arc is a graph over its tangent
line, so that a sub-arc can be pushed onto the tangent line (`Skein.IsPlaneArc.eqvGen_line`);
a short straight segment can be turned about its midpoint
(`Skein.eqvGen_planeSubArcStep_line`); and it can be slid along a straight segment
(`Skein.eqvGen_planeSubArcStep_line_of_segment`).  Each move passes through an arc which has
sub-arcs in common with the two arcs it joins; where such an arc has to be made, it is a convex
combination of two curves with the same linear coordinate
(`Skein.eqvGen_planeSubArcStep_of_apply_eq`).  Finally two points of `D \ X` are joined by a
broken line with one corner (`Skein.exists_segment_subset_diff_finite`).
-/

open scoped ContDiff Topology
open Set

namespace Skein

variable {D : Set (ℝ × ℝ)} {c c' : ℝ → ℝ × ℝ}

/-- The derivative of a linear coordinate of a curve is the coordinate of its velocity. -/
theorem derivWithin_clm_comp (ℓ : ℝ × ℝ →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hc : DifferentiableWithinAt ℝ c (Icc (-1) 1) t) :
    derivWithin (fun s => ℓ (c s)) (Icc (-1) 1) t = ℓ (derivWithin c (Icc (-1) 1) t) :=
  (ℓ.hasFDerivAt.comp_hasDerivWithinAt t hc.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc (by norm_num) t ht)

/-- A smooth curve in `D` along which a linear coordinate has positive derivative is a smooth
embedded arc in `D`. -/
theorem isPlaneArc_of_deriv_pos (ℓ : ℝ × ℝ →L[ℝ] ℝ) (hc : ContDiffOn ℝ ∞ c (Icc (-1) 1))
    (hD : MapsTo c (Icc (-1) 1) D)
    (hℓ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < derivWithin (fun s => ℓ (c s)) (Icc (-1) 1) t) :
    IsPlaneArc D c := by
  refine ⟨hc, fun t ht h0 => ?_, fun s hs t ht hst => ?_, hD⟩
  · have := hℓ t ht
    rw [derivWithin_clm_comp ℓ ht (hc.differentiableOn (by simp) t ht), h0, map_zero] at this
    exact lt_irrefl _ this
  · have hmono : StrictMonoOn (fun s => ℓ (c s)) (Icc (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (ℓ.continuous.comp_continuousOn hc.continuousOn) fun t ht => ?_
      rw [interior_Icc] at ht
      have := hℓ t (Ioo_subset_Icc_self ht)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at this
    exact hmono.injOn hs ht (congrArg ℓ hst)

/-- A sub-arc of a planar arc is a planar arc. -/
theorem IsPlaneArc.comp {φ : ℝ → ℝ} (hc : IsPlaneArc D c) (hφ : IsSubArcParam φ) :
    IsPlaneArc D (c ∘ φ) := by
  refine ⟨hc.1.comp hφ.1 hφ.2.2, fun t ht => ?_, hc.2.2.1.comp hφ.strictMonoOn.injOn hφ.2.2,
    hc.2.2.2.comp hφ.2.2⟩
  rw [derivWithin.scomp t (hc.1.differentiableOn (by simp) _ (hφ.2.2 ht))
    (hφ.1.differentiableOn (by simp) t ht) hφ.2.2]
  exact smul_ne_zero (hφ.2.1 t ht).ne' (hc.2.1 _ (hφ.2.2 ht))

/-- Two planar arcs with a common sub-arc are equivalent. -/
theorem IsPlaneArc.eqvGen_of_eqOn_comp {φ ψ : ℝ → ℝ} (hc : IsPlaneArc D c)
    (hc' : IsPlaneArc D c') (hφ : IsSubArcParam φ) (hψ : IsSubArcParam ψ)
    (h : EqOn (c ∘ φ) (c' ∘ ψ) (Icc (-1) 1)) : Relation.EqvGen (PlaneSubArcStep D) c c' :=
  .trans _ _ _ (.symm _ _ (.rel _ _ ⟨hc.comp hφ, hc, φ, hφ, fun _ _ => rfl⟩))
    (.rel _ _ ⟨hc.comp hφ, hc', ψ, hψ, h⟩)

/-- Two smooth curves in a convex subset `B` of `D` with the same linear coordinate `ℓ`, whose
derivative is positive, are equivalent planar arcs: the curve which follows the first one on
`[-1, 0]`, the second one on `[1/2, 1]` and a convex combination of the two in between is an arc
having a sub-arc in common with either. -/
theorem eqvGen_planeSubArcStep_of_apply_eq {B : Set (ℝ × ℝ)} (hB : Convex ℝ B) (hBD : B ⊆ D)
    (ℓ : ℝ × ℝ →L[ℝ] ℝ) (hc : ContDiffOn ℝ ∞ c (Icc (-1) 1))
    (hc' : ContDiffOn ℝ ∞ c' (Icc (-1) 1)) (hcB : MapsTo c (Icc (-1) 1) B)
    (hcB' : MapsTo c' (Icc (-1) 1) B)
    (hℓ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < derivWithin (fun s => ℓ (c s)) (Icc (-1) 1) t)
    (heq : ∀ t ∈ Icc (-1 : ℝ) 1, ℓ (c' t) = ℓ (c t)) :
    IsPlaneArc D c' ∧ Relation.EqvGen (PlaneSubArcStep D) c c' := by
  have hc'arc : IsPlaneArc D c' := by
    refine isPlaneArc_of_deriv_pos ℓ hc' (hcB'.mono_right hBD) fun t ht => ?_
    rw [derivWithin_congr heq (heq t ht)]
    exact hℓ t ht
  refine ⟨hc'arc, ?_⟩
  have hcarc : IsPlaneArc D c := isPlaneArc_of_deriv_pos ℓ hc (hcB.mono_right hBD) hℓ
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set ζ : ℝ → ℝ × ℝ := fun t => c t + χ t • (c' t - c t) with hζ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hζℓ : ∀ t ∈ Icc (-1 : ℝ) 1, ℓ (ζ t) = ℓ (c t) := fun t ht => by
    simp [hζ, heq t ht]
  have hζarc : IsPlaneArc D ζ := by
    refine isPlaneArc_of_deriv_pos ℓ (hc.add (hχs.contDiffOn.smul (hc'.sub hc)))
      (fun t ht => hBD ?_) fun t ht => ?_
    · have h1 : ζ t = (1 - χ t) • c t + χ t • c' t := by
        simp only [hζ]
        module
      rw [h1]
      exact hB (hcB ht) (hcB' ht) (sub_nonneg.2 (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (by ring)
    · rw [derivWithin_congr hζℓ (hζℓ t ht)]
      exact hℓ t ht
  have h₁ : IsSubArcParam fun x : ℝ => -1 / 2 + 1 / 2 * x :=
    IsSubArcParam.affine (by norm_num) (by norm_num) (by norm_num)
  have h₂ : IsSubArcParam fun x : ℝ => 3 / 4 + 1 / 4 * x :=
    IsSubArcParam.affine (by norm_num) (by norm_num) (by norm_num)
  refine .trans _ ζ _ (hcarc.eqvGen_of_eqOn_comp hζarc h₁ h₁ fun x hx => ?_)
    (hζarc.eqvGen_of_eqOn_comp hc'arc h₂ h₂ fun x hx => ?_)
  · have : χ (-1 / 2 + 1 / 2 * x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
    simp only [Function.comp_apply, hζ, this, zero_smul, add_zero]
  · have : χ (3 / 4 + 1 / 4 * x) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    simp only [Function.comp_apply, hζ, this, one_smul, add_sub_cancel]

/-- The points `a + x • w` with `|x| ≤ 1` lie in the open ball about `a` of any radius greater
than `‖w‖`. -/
theorem add_smul_mem_ball {a w : ℝ × ℝ} {r : ℝ} (hw : ‖w‖ < r) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : a + x • w ∈ Metric.ball a r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  calc |x| * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact abs_le.2 hx
    _ < r := by simpa using hw

/-- A nonzero vector of the plane has positive squared Euclidean length. -/
theorem sq_add_sq_pos_of_ne_zero {w : ℝ × ℝ} (hw : w ≠ 0) : 0 < w.1 ^ 2 + w.2 ^ 2 := by
  by_contra h
  have h0 : w.1 ^ 2 + w.2 ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
  exact hw (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- The derivative of a linear coordinate along the line `x ↦ a + x • w`. -/
theorem derivWithin_clm_line (ℓ : ℝ × ℝ →L[ℝ] ℝ) (a w : ℝ × ℝ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    derivWithin (fun s : ℝ => ℓ (a + s • w)) (Icc (-1) 1) t = ℓ w := by
  have h : HasDerivAt (fun s : ℝ => a + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add a
  exact (ℓ.hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num) t ht)

/-- A straight segment `x ↦ a + x • w`, `|x| ≤ 1`, with `w ≠ 0` is a planar arc in any set
containing it. -/
theorem isPlaneArc_line {a w : ℝ × ℝ} (hw : w ≠ 0)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, a + x • w ∈ D) : IsPlaneArc D fun x : ℝ => a + x • w := by
  refine isPlaneArc_of_deriv_pos
    (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (by fun_prop) h
    fun t ht => ?_
  rw [derivWithin_clm_line _ a w ht]
  simpa [sq] using sq_add_sq_pos_of_ne_zero hw

/-- Two short straight segments through a point `a` in linearly independent directions are
equivalent planar arcs. -/
theorem eqvGen_planeSubArcStep_line_of_det_ne_zero {a u u' : ℝ × ℝ} {r : ℝ}
    (hr : Metric.ball a r ⊆ D) (hu : ‖u‖ < r) (hu' : ‖u'‖ < r)
    (h : u.1 * u'.2 - u.2 * u'.1 ≠ 0) :
    Relation.EqvGen (PlaneSubArcStep D) (fun x : ℝ => a + x • u) fun x : ℝ => a + x • u' := by
  set ℓ : ℝ × ℝ →L[ℝ] ℝ := ((u'.2 - u.2) / (u.1 * u'.2 - u.2 * u'.1)) •
    ContinuousLinearMap.fst ℝ ℝ ℝ + ((u.1 - u'.1) / (u.1 * u'.2 - u.2 * u'.1)) •
    ContinuousLinearMap.snd ℝ ℝ ℝ with hℓ
  have h1 : ℓ u = 1 := by
    simp only [hℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq h]
    ring
  have h2 : ℓ u' = 1 := by
    simp only [hℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq h]
    ring
  refine (eqvGen_planeSubArcStep_of_apply_eq (convex_ball a r) hr ℓ (by fun_prop) (by fun_prop)
    (fun x hx => add_smul_mem_ball hu hx) (fun x hx => add_smul_mem_ball hu' hx)
    (fun t ht => ?_) fun t _ => ?_).2
  · rw [derivWithin_clm_line ℓ a u ht, h1]
    exact one_pos
  · simp only [map_add, map_smul, h1, h2]

/-- Any two short nonzero straight segments through a point are equivalent planar arcs. -/
theorem eqvGen_planeSubArcStep_line {a w w' : ℝ × ℝ} {r : ℝ} (hr : Metric.ball a r ⊆ D)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hwr : ‖w‖ < r) (hwr' : ‖w'‖ < r) :
    Relation.EqvGen (PlaneSubArcStep D) (fun x : ℝ => a + x • w) fun x : ℝ => a + x • w' := by
  by_cases h : w.1 * w'.2 - w.2 * w'.1 = 0
  · have hJ : ‖((-w.2, w.1) : ℝ × ℝ)‖ < r := by
      rwa [Prod.norm_def, norm_neg, max_comm, ← Prod.norm_def]
    have hN := sq_add_sq_pos_of_ne_zero hw
    have hN' := sq_add_sq_pos_of_ne_zero hw'
    refine .trans _ (fun x : ℝ => a + x • ((-w.2, w.1) : ℝ × ℝ)) _
      (eqvGen_planeSubArcStep_line_of_det_ne_zero hr hwr hJ ?_)
      (eqvGen_planeSubArcStep_line_of_det_ne_zero hr hJ hwr' ?_)
    · simp only
      nlinarith
    · intro h0
      simp only at h0
      have key : (w.1 ^ 2 + w.2 ^ 2) * (w'.1 ^ 2 + w'.2 ^ 2) =
          (w.1 * w'.2 - w.2 * w'.1) ^ 2 + (-w.2 * w'.2 - w.1 * w'.1) ^ 2 := by ring
      rw [h, h0] at key
      exact (mul_pos hN hN').ne' (by simpa using key)
  · exact eqvGen_planeSubArcStep_line_of_det_ne_zero hr hwr hwr' h

/-- Short straight segments in the direction `b - a` through the two ends of a straight segment
from `a` to `b` in `D` are equivalent planar arcs: both have a sub-arc in common with the segment
from `a` to `b`. -/
theorem eqvGen_planeSubArcStep_line_of_segment {a b : ℝ × ℝ} {ε : ℝ} (hab : a ≠ b)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hseg : segment ℝ a b ⊆ D)
    (ha : IsPlaneArc D fun x : ℝ => a + x • ε • (b - a))
    (hb : IsPlaneArc D fun x : ℝ => b + x • ε • (b - a)) :
    Relation.EqvGen (PlaneSubArcStep D) (fun x : ℝ => a + x • ε • (b - a))
      fun x : ℝ => b + x • ε • (b - a) := by
  have hG : IsPlaneArc D fun x : ℝ => (a + (1 / 2 : ℝ) • (b - a)) + x • (1 / 2 : ℝ) • (b - a) := by
    refine isPlaneArc_line (smul_ne_zero (by norm_num) (sub_ne_zero.2 hab.symm))
      fun x hx => hseg ?_
    rw [segment_eq_image']
    exact ⟨(1 + x) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by module⟩
  have h₁ : IsSubArcParam fun x : ℝ => 1 / 2 + 1 / 2 * x :=
    .affine (by norm_num) (by norm_num) (by norm_num)
  have h₂ : IsSubArcParam fun x : ℝ => (ε - 1) + ε * x := .affine hε (by linarith) (by linarith)
  have h₃ : IsSubArcParam fun x : ℝ => -1 / 2 + 1 / 2 * x :=
    .affine (by norm_num) (by norm_num) (by norm_num)
  have h₄ : IsSubArcParam fun x : ℝ => (1 - ε) + ε * x := .affine hε (by linarith) (by linarith)
  refine .trans _ _ _ (ha.eqvGen_of_eqOn_comp hG h₁ h₂ fun x _ => ?_)
    (hG.eqvGen_of_eqOn_comp hb h₄ h₃ fun x _ => ?_)
  · simp only [Function.comp_apply]
    module
  · simp only [Function.comp_apply]
    module

/-- Short nonzero straight segments through the two ends of a straight segment in `D` are
equivalent planar arcs. -/
theorem eqvGen_planeSubArcStep_line_line {a b w w' : ℝ × ℝ} {r r' : ℝ}
    (hseg : segment ℝ a b ⊆ D) (hr : Metric.ball a r ⊆ D) (hr' : Metric.ball b r' ⊆ D)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hwr : ‖w‖ < r) (hwr' : ‖w'‖ < r') :
    Relation.EqvGen (PlaneSubArcStep D) (fun x : ℝ => a + x • w) fun x : ℝ => b + x • w' := by
  rcases eq_or_ne a b with rfl | hab
  · rcases le_total r r' with h | h
    · exact eqvGen_planeSubArcStep_line hr' hw hw' (hwr.trans_le h) hwr'
    · exact eqvGen_planeSubArcStep_line hr hw hw' hwr (hwr'.trans_le h)
  · have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
    have hr0 : 0 < min r r' :=
      lt_min ((norm_nonneg w).trans_lt hwr) ((norm_nonneg w').trans_lt hwr')
    set ε : ℝ := min 1 (min r r' / (2 * ‖b - a‖))
    have hε0 : 0 < ε := lt_min one_pos (div_pos hr0 (by positivity))
    have hn : ‖ε • (b - a)‖ < min r r' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      calc ε * ‖b - a‖ ≤ min r r' / (2 * ‖b - a‖) * ‖b - a‖ := by
            gcongr
            exact min_le_right _ _
        _ = min r r' / 2 := by field_simp
        _ < min r r' := half_lt_self hr0
    have hne : ε • (b - a) ≠ 0 := smul_ne_zero hε0.ne' (sub_ne_zero.2 hab.symm)
    have hna := hn.trans_le (min_le_left _ _)
    have hnb := hn.trans_le (min_le_right _ _)
    exact .trans _ _ _ (eqvGen_planeSubArcStep_line hr hw hne hwr hna)
      (.trans _ _ _ (eqvGen_planeSubArcStep_line_of_segment hab hε0 (min_le_left _ _) hseg
        (isPlaneArc_line hne fun x hx => hr (add_smul_mem_ball hna hx))
        (isPlaneArc_line hne fun x hx => hr' (add_smul_mem_ball hnb hx)))
        (eqvGen_planeSubArcStep_line hr' hne hw' hnb hwr'))

/-- A planar arc is equivalent to every short nonzero straight segment through its midpoint
`c 0`: near `c 0` the arc is a graph over its tangent line, a sub-arc there is pushed onto the
tangent line, and any two short segments through `c 0` are equivalent. -/
theorem IsPlaneArc.eqvGen_line (hc : IsPlaneArc D c) {r : ℝ} (hr : Metric.ball (c 0) r ⊆ D)
    {w : ℝ × ℝ} (hw : w ≠ 0) (hwr : ‖w‖ < r) :
    Relation.EqvGen (PlaneSubArcStep D) c fun x : ℝ => c 0 + x • w := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hwr
  set v := derivWithin c (Icc (-1) 1) 0
  have hv0 : v ≠ 0 := hc.2.1 0 h0
  have hN := sq_add_sq_pos_of_ne_zero hv0
  -- a linear coordinate `ℓ` with `ℓ v = 1`, and the projection `π` along its kernel onto the
  -- tangent line of `c` at `c 0`
  set ℓ : ℝ × ℝ →L[ℝ] ℝ := (v.1 / (v.1 ^ 2 + v.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (v.2 / (v.1 ^ 2 + v.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ with hℓ
  have hℓv : ℓ v = 1 := by
    simp only [hℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hN.ne']
    ring
  have hℓc : ContDiffOn ℝ ∞ (fun s => ℓ (c s)) (Icc (-1) 1) := ℓ.contDiff.comp_contDiffOn hc.1
  have hF0 : derivWithin (fun s => ℓ (c s)) (Icc (-1) 1) 0 = 1 := by
    rw [derivWithin_clm_comp ℓ h0 (hc.1.differentiableOn (by simp) 0 h0), hℓv]
  set π : ℝ × ℝ → ℝ × ℝ := fun p => c 0 + ℓ (p - c 0) • v with hπ
  have hπc : ContinuousOn (fun t => π (c t)) (Icc (-1) 1) :=
    continuousOn_const.add ((ℓ.continuous.comp_continuousOn
      (hc.1.continuousOn.sub continuousOn_const)).smul continuousOn_const)
  have hπ0 : π (c 0) = c 0 := by simp [hπ]
  -- near `0` the arc and its projection stay close to `c 0` and `ℓ` increases along the arc
  have hev : ∀ᶠ t in 𝓝[Icc (-1) 1] (0 : ℝ), c t ∈ Metric.ball (c 0) (r / 2) ∧
      π (c t) ∈ Metric.ball (c 0) (r / 2) ∧
      0 < derivWithin (fun s => ℓ (c s)) (Icc (-1) 1) t := by
    have hB : Metric.ball (c 0) (r / 2) ∈ 𝓝 (c 0) := Metric.ball_mem_nhds _ (half_pos hr0)
    exact ((hc.1.continuousOn 0 h0).tendsto.eventually hB).and
      (((hπc 0 h0).tendsto.eventually (by rw [hπ0]; exact hB)).and
        ((hℓc.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp) 0
          h0).tendsto.eventually (lt_mem_nhds (by rw [hF0]; exact one_pos))))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set η : ℝ := min 1 (ε / 2)
  have hη0 : 0 < η := lt_min one_pos (half_pos hε)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hφ : IsSubArcParam fun x : ℝ => 0 + η * x := .affine hη0 (by linarith) (by linarith)
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, 0 + η * x ∈ Metric.ball (0 : ℝ) ε ∩ Icc (-1) 1 :=
    fun x hx => by
      refine ⟨?_, hφ.2.2 hx⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, zero_add, abs_mul, abs_of_pos hη0]
      calc η * |x| ≤ ε / 2 * 1 := by
            gcongr
            exacts [min_le_right _ _, abs_le.2 hx]
        _ < ε := by linarith
  -- the sub-arc `c₁` of `c` about `c 0`
  set c₁ : ℝ → ℝ × ℝ := c ∘ fun x : ℝ => 0 + η * x
  have hc₁arc : IsPlaneArc D c₁ := hc.comp hφ
  have hc₁ℓ : ∀ t ∈ Icc (-1 : ℝ) 1,
      0 < derivWithin (fun s => ℓ (c₁ s)) (Icc (-1) 1) t := fun t ht => by
    have : (fun s => ℓ (c₁ s)) = (fun s => ℓ (c s)) ∘ fun x : ℝ => 0 + η * x := rfl
    rw [this, derivWithin.scomp t (hℓc.differentiableOn (by simp) _ (hφ.2.2 ht))
      (hφ.1.differentiableOn (by simp) t ht) hφ.2.2]
    exact smul_pos (hφ.2.1 t ht) (hεs (hmem t ht)).2.2
  -- `c₁` is equivalent to its projection to the tangent line
  have hblend := eqvGen_planeSubArcStep_of_apply_eq (c' := fun t => π (c₁ t))
    (convex_ball (c 0) (r / 2)) ((Metric.ball_subset_ball (by linarith)).trans hr) ℓ hc₁arc.1
    (contDiffOn_const.add ((ℓ.contDiff.comp_contDiffOn
      (hc₁arc.1.sub contDiffOn_const)).smul contDiffOn_const))
    (fun t ht => (hεs (hmem t ht)).1) (fun t ht => (hεs (hmem t ht)).2.1) hc₁ℓ
    fun t _ => by
      simp only [hπ, map_add, map_smul, map_sub, hℓv, smul_eq_mul, mul_one]
      ring
  -- the projection is a sub-arc of a straight segment through `c 0`
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set R : ℝ := r / 2 / ‖v‖ with hR
  have hR0 : 0 < R := div_pos (half_pos hr0) hvn
  have hw₀ : ‖R • v‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hR, div_mul_cancel₀ _ hvn.ne']
    exact half_lt_self hr0
  have hw₀ne : R • v ≠ 0 := smul_ne_zero hR0.ne' hv0
  have hψ : IsSubArcParam fun x => ℓ (c₁ x - c 0) / R := by
    refine ⟨(ℓ.contDiff.comp_contDiffOn (hc₁arc.1.sub contDiffOn_const)).div_const _,
      fun t ht => ?_, fun t ht => ?_⟩
    · have : (fun x => ℓ (c₁ x - c 0) / R) = fun x => (ℓ (c₁ x) - ℓ (c 0)) / R := by
        funext x
        rw [map_sub]
      rw [this, derivWithin_div_const, derivWithin_sub_const]
      exact div_pos (hc₁ℓ t ht) hR0
    · have h1 : π (c₁ t) ∈ Metric.ball (c 0) (r / 2) := (hεs (hmem t ht)).2.1
      rw [mem_ball_iff_norm] at h1
      have h2 : |ℓ (c₁ t - c 0)| * ‖v‖ < r / 2 := by
        simpa [hπ, norm_smul] using h1
      have h3 : |ℓ (c₁ t - c 0)| < R := by
        rw [hR, lt_div_iff₀ hvn]
        exact h2
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hR0, div_le_one hR0]
      exact h3.le
  have hstep : PlaneSubArcStep D (fun t => π (c₁ t)) fun x : ℝ => c 0 + x • R • v :=
    ⟨hblend.1, isPlaneArc_line hw₀ne fun x hx => hr (add_smul_mem_ball hw₀ hx), _, hψ,
      fun x _ => by
        simp only [hπ, Function.comp_apply, smul_smul, div_mul_cancel₀ _ hR0.ne']⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨hc₁arc, hc, _, hφ, fun _ _ => rfl⟩))
    (.trans _ _ _ hblend.2 (.trans _ _ _ (.rel _ _ hstep)
      (eqvGen_planeSubArcStep_line hr hw₀ne hw hw₀ hwr)))

/-- Two points of the complement of a finite set `X` in an open convex subset `D` of the plane
are joined in this complement by a broken line with one corner: the corner moves on a line
across the segment between the two points, and each point of `X` excludes at most two of its
positions. -/
theorem exists_segment_subset_diff_finite {X : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hDc : Convex ℝ D) (hX : X.Finite) {a b : ℝ × ℝ} (ha : a ∈ D \ X) (hb : b ∈ D \ X) :
    ∃ m, segment ℝ a m ⊆ D \ X ∧ segment ℝ m b ⊆ D \ X := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, by simpa using ha, by simpa using ha⟩
  have hN : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    simpa using sq_add_sq_pos_of_ne_zero (sub_ne_zero.2 hab.symm)
  set m : ℝ → ℝ × ℝ := fun τ =>
    ((a.1 + b.1) / 2 - τ * (b.2 - a.2), (a.2 + b.2) / 2 + τ * (b.1 - a.1)) with hm
  have hm0 : m 0 ∈ D := by
    have := hDc ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    ext <;> simp [hm] <;> ring
  have hmc : Continuous m := by fun_prop
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ τ ∈ Ioo (-δ) δ, m τ ∈ D := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      ((hmc.continuousAt (x := 0)).eventually (hD.mem_nhds hm0))
    exact ⟨δ, hδ, fun τ hτ => h (by rwa [Real.dist_eq, sub_zero, abs_lt])⟩
  -- the position of the corner for which a point `x` lies on the first or the second segment
  set f : ℝ × ℝ → ℝ := fun x => ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) /
    (2 * ((b.1 - a.1) * (x.1 - a.1) + (b.2 - a.2) * (x.2 - a.2))) with hf
  set g : ℝ × ℝ → ℝ := fun x => ((b.1 - a.1) * (x.2 - b.2) - (b.2 - a.2) * (x.1 - b.1)) /
    (-2 * ((b.1 - a.1) * (x.1 - b.1) + (b.2 - a.2) * (x.2 - b.2))) with hg
  obtain ⟨τ, hτ, hτF⟩ :=
    ((Ioo_infinite (neg_lt_self hδ)).sdiff ((hX.image f).union (hX.image g))).nonempty
  refine ⟨m τ, fun x hx => ⟨hDc.segment_subset ha.1 (hδD τ hτ) hx,
    fun hxX => hτF (Or.inl ⟨x, hxX, ?_⟩)⟩, fun x hx => ⟨hDc.segment_subset (hδD τ hτ) hb.1 hx,
    fun hxX => hτF (Or.inr ⟨x, hxX, ?_⟩)⟩⟩
  · rw [segment_eq_image'] at hx
    obtain ⟨s, -, rfl⟩ := hx
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact ha.2 (by simpa using hxX)
    simp only [hf, hm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    rw [div_eq_iff]
    · ring
    · intro h0
      exact mul_ne_zero hs0 hN.ne' (by linear_combination h0)
  · rw [segment_symm, segment_eq_image'] at hx
    obtain ⟨s, -, rfl⟩ := hx
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hb.2 (by simpa using hxX)
    simp only [hg, hm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    rw [div_eq_iff]
    · ring
    · intro h0
      exact mul_ne_zero hs0 hN.ne' (by linear_combination h0)

/-- In the complement of a finite set in an open convex subset of the plane any two planar arcs
are equivalent: each is equivalent to a short straight segment through its midpoint, and short
straight segments through two points are equivalent since the points are joined by a broken
line. -/
theorem eqvGen_planeSubArcStep_of_convex {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDc : Convex ℝ D)
    {X : Set (ℝ × ℝ)} (hX : X.Finite) {c c' : ℝ → ℝ × ℝ} (hc : IsPlaneArc (D \ X) c)
    (hc' : IsPlaneArc (D \ X) c') : Relation.EqvGen (PlaneSubArcStep (D \ X)) c c' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha := hc.2.2.2 h0
  have hb := hc'.2.2.2 h0
  obtain ⟨m, ham, hmb⟩ := exists_segment_subset_diff_finite hD hDc hX ha hb
  have key : ∀ p ∈ D \ X, ∃ r, Metric.ball p r ⊆ D \ X ∧ ∃ w : ℝ × ℝ, w ≠ 0 ∧ ‖w‖ < r :=
    fun p hp => by
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hD.sdiff hX.isClosed) p hp
      obtain ⟨w, hw⟩ := exists_norm_eq (ℝ × ℝ) (half_pos hr).le
      exact ⟨r, h, w, norm_pos_iff.1 (hw ▸ half_pos hr), hw ▸ half_lt_self hr⟩
  obtain ⟨ra, hra, wa, hwa, hwra⟩ := key _ ha
  obtain ⟨rb, hrb, wb, hwb, hwrb⟩ := key _ hb
  obtain ⟨rm, hrm, wm, hwm, hwrm⟩ := key _ (ham (right_mem_segment ℝ _ _))
  exact .trans _ _ _ (hc.eqvGen_line hra hwa hwra)
    (.trans _ _ _ (eqvGen_planeSubArcStep_line_line ham hra hrm hwa hwm hwra hwrm)
      (.trans _ _ _ (eqvGen_planeSubArcStep_line_line hmb hrm hrb hwm hwb hwrm hwrb)
        (.symm _ _ (hc'.eqvGen_line hrb hwb hwrb))))

end Skein
