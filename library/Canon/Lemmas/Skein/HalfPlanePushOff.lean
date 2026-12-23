/-
Pushing the boundary segment of the closed half-plane off the boundary line: all the pushed arcs
have one class in the skein module.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.MarkedSurface.HalfPlaneArcFamily
import Canon.Lemmas.Skein.IntervalArcLift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Push-offs of the boundary segment of the closed half-plane

Let `h` be a smooth family of arcs of the closed half-plane, from `south` to `north`, that
starts at the segment of the boundary line and whose later arcs are embedded and meet the
boundary line at their two ends only.  Then the vertical bands over the last arc of the family
have the class of the vertical bands over the half circle, in the skein module of the half-plane
with a finite set of marked points that contains `south` and `north`.

The arcs of the family near the boundary segment climb: their second coordinate has a positive
derivative.  Such an arc is joined to the half circle by the straight-line family, all of whose
arcs climb, and so are embedded.

## Main statements

* `Skein.HalfPlanePushOff.pushOff`: the family of arcs that starts at the boundary segment and
  ends at the half circle.
* `Skein.HalfPlanePushOff.exists_slope_gt`: the arcs of the family near the boundary segment
  climb with a slope greater than `1`.
* `Skein.HalfPlanePushOff.line`: the straight-line family from an arc to the half circle.
* `Skein.HalfPlanePushOff.eq_of_mem_pair`: a continuous map of the interval into a set of two
  points is constant.
* `Skein.HalfPlanePushOff.mk_eq_of_pushOff`: the bands over the last arc of a family that pushes
  the boundary segment off the boundary line have the class of the bands over the half circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Skein MullerSkein Manifold Manifold.HalfPlane

namespace Skein.HalfPlanePushOff

attribute [local instance] Manifold.HalfPlane.t2Space

/-! ### The family that pushes the boundary segment onto the half circle -/

/-- The paths from the boundary line to the half circle stay in the closed half-plane. -/
theorem pushOffPath_nonneg :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ pushPath (1 - s) t 0 := fun s hs t ht =>
  pushPath_apply_zero_nonneg (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ t ht

/-- The family of arcs of the closed half-plane, from `south` to `north`, that starts at the
segment of the boundary line and ends at the half circle: the arc number `s` is
`c ↦ s (sin (π c), -cos (π c)) + (1 - s) (0, 2 c - 1)`. -/
noncomputable def pushOff (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  arc (pushPath (1 - (p.1 : ℝ))) (pushOffPath_nonneg p.1 p.1.2) p.2

/-- The family from the boundary segment to the half circle is a smooth map of the square. -/
theorem contMDiff_pushOff : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ pushOff :=
  contMDiff_arcFamily (Γ := fun s t => pushPath (1 - s) t) pushOffPath_nonneg
    (contDiff_pushPath.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))

/-- The family starts at the segment of the boundary line. -/
theorem pushOff_zero (c : Icc (0 : ℝ) 1) : pushOff (0, c) = boundarySegment c := by
  refine Subtype.ext ?_
  change pushPath (1 - (0 : ℝ)) c = boundaryPath c
  simp [pushPath]

/-- The family ends at the half circle. -/
theorem pushOff_one (c : Icc (0 : ℝ) 1) : pushOff (1, c) = semicircle c := by
  refine Subtype.ext ?_
  change pushPath (1 - (1 : ℝ)) c = semicirclePath c
  simp [pushPath]

/-- At a positive parameter, the arc of the family meets the boundary line at its two ends
only. -/
theorem pushOff_notMem_boundary {s : Icc (0 : ℝ) 1} (hs : 0 < s) {c : Icc (0 : ℝ) 1}
    (h0 : (0 : ℝ) < c) (h1 : (c : ℝ) < 1) :
    pushOff (s, c) ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change pushPath (1 - (s : ℝ)) c 0 ≠ 0
  rw [pushPath_apply_zero, sub_sub_cancel]
  have hs' : (0 : ℝ) < s := hs
  exact (mul_pos hs' (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos]))).ne'

/-! ### A smooth family of arcs, read on the plane -/

section Coord

variable (h : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → EuclideanHalfSpace 2)

/-- The coordinate number `i` of the family of arcs `h` of the half-plane, read on the plane
through the projection of each of the two variables onto the interval `[0, 1]`. -/
noncomputable def coord (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  (h (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)).val i

variable {h}

/-- The coordinates of a smooth family of arcs are smooth on the square. -/
theorem contDiffOn_coord (hsm : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h) (i : Fin 2) :
    ContDiffOn ℝ ∞ (coord h i) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1, projIcc (0 : ℝ) 1 zero_le_one p.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1).prodMk
      (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y : EuclideanHalfSpace 2 => y.val i) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff).comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  exact contMDiffOn_iff_contDiffOn.1 (hc.comp_contMDiffOn (hsm.comp_contMDiffOn hP))

/-- The derivative of a coordinate of a smooth family of arcs along an arc of the family, within
the interval: the derivative within the square, in the direction of the arcs. -/
theorem hasDerivWithinAt_coord (hsm : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t' => coord h i (s, t'))
      (fderivWithin ℝ (coord h i) (Icc 0 1 ×ˢ Icc 0 1) (s, t) ((0 : ℝ), (1 : ℝ))) (Icc 0 1) t := by
  have hd : DifferentiableWithinAt ℝ (coord h i) (Icc 0 1 ×ˢ Icc 0 1) (s, t) :=
    (contDiffOn_coord hsm i).differentiableOn (by simp) (s, t) ⟨hs, ht⟩
  have hcurve : HasDerivWithinAt (fun t' : ℝ => ((s, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
      (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ s).prodMk (hasDerivWithinAt_id t _)
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve fun t' ht' => ⟨hs, ht'⟩

/-- **Near the boundary segment the arcs climb.**  Let `h` be a smooth family of arcs of the
half-plane that starts at the segment of the boundary line, along which the second coordinate
has the derivative `2`.  Then for all parameters `s` in some interval `[0, ε]`, `ε > 0`, the
second coordinate of the arc number `s` has a derivative greater than `1` at every point. -/
theorem exists_slope_gt (hsm : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h)
    (h0 : ∀ c, h (0, c) = boundarySegment c) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) 1,
      1 < fderivWithin ℝ (coord h 1) (Icc 0 1 ×ˢ Icc 0 1) (s, t) ((0 : ℝ), (1 : ℝ)) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  have hcont : ContinuousOn
      (fun p => fderivWithin ℝ (coord h 1) (Icc 0 1 ×ˢ Icc 0 1) p ((0 : ℝ), (1 : ℝ)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    ((contDiffOn_coord hsm 1).continuousOn_fderivWithin huniq (by simp)).clm_apply
      continuousOn_const
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hcont) 1 one_pos
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (coord h 1) (Icc 0 1 ×ˢ Icc 0 1) (0, t) ((0 : ℝ), (1 : ℝ)) = 2 := by
    intro t ht
    have h1 := hasDerivWithinAt_coord hsm 1 h00 ht
    have h2 : HasDerivWithinAt (fun t' : ℝ => 2 * t' - 1) 2 (Icc 0 1) t := by
      simpa using ((hasDerivWithinAt_id t (Icc 0 1)).const_mul (2 : ℝ)).sub_const 1
    have hval : ∀ t' ∈ Icc (0 : ℝ) 1, coord h 1 (0, t') = 2 * t' - 1 := by
      intro t' ht'
      have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
      change (h (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one t')).val 1 = _
      rw [e0, h0, projIcc_of_mem _ ht']
      change boundaryPath t' 1 = _
      simp [boundaryPath]
    have h3 : HasDerivWithinAt (fun t' => coord h 1 (0, t')) 2 (Icc 0 1) t :=
      h2.congr hval (hval t ht)
    exact ((uniqueDiffOn_Icc zero_lt_one) t ht).eq_deriv _ h1 h3
  refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun s hs t ht => ?_⟩
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have hdist : dist ((s, t) : ℝ × ℝ) (0, t) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1,
      max_eq_left hs.1]
    linarith [hs.2, min_le_left (δ / 2) 1]
  have hd := hδ' (s, t) ⟨hs1, ht⟩ (0, t) ⟨h00, ht⟩ hdist
  rw [hzero t ht, Real.dist_eq] at hd
  linarith [(abs_lt.1 hd).1]

end Coord

/-! ### The straight-line family from a climbing arc to the half circle -/

section Line

variable (β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2)

/-- The straight-line family from the arc `β` of the half-plane to the half circle: the arc
number `v` is `c ↦ (1 - v) β (c) + v (sin (π c), -cos (π c))`. -/
noncomputable def line (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : EuclideanHalfSpace 2 :=
  ⟨(1 - (p.1 : ℝ)) • (β p.2).val + (p.1 : ℝ) • (semicircle p.2).val, by
    have h1 := (β p.2).2
    have h2 := (semicircle p.2).2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) h1) (mul_nonneg p.1.2.1 h2)⟩

/-- The first coordinate of a point of the straight-line family. -/
theorem val_line_zero (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    (line β p).val 0 = (1 - (p.1 : ℝ)) * (β p.2).val 0 + (p.1 : ℝ) * Real.sin (π * p.2) := by
  change ((1 - (p.1 : ℝ)) • (β p.2).val + (p.1 : ℝ) • semicirclePath p.2) 0 = _
  simp [semicirclePath_apply_zero]

/-- The second coordinate of a point of the straight-line family. -/
theorem val_line_one (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    (line β p).val 1 = (1 - (p.1 : ℝ)) * (β p.2).val 1 + (p.1 : ℝ) * -Real.cos (π * p.2) := by
  change ((1 - (p.1 : ℝ)) • (β p.2).val + (p.1 : ℝ) • semicirclePath p.2) 1 = _
  simp [semicirclePath_apply_one]

/-- The straight-line family starts at the arc `β`. -/
theorem line_zero (c : Icc (0 : ℝ) 1) : line β (0, c) = β c :=
  Subtype.ext (by simp [line])

/-- The straight-line family ends at the half circle. -/
theorem line_one (c : Icc (0 : ℝ) 1) : line β (1, c) = semicircle c :=
  Subtype.ext (by simp [line])

variable {β}

/-- Every arc of the straight-line family starts at `south`, if `β` does. -/
theorem line_bot (hb : β ⊥ = south) (v : Icc (0 : ℝ) 1) : line β (v, ⊥) = south := by
  refine Subtype.ext ?_
  change (1 - (v : ℝ)) • (β ⊥).val + (v : ℝ) • (semicircle ⊥).val = south.val
  rw [hb, semicircle_bot, ← add_smul, sub_add_cancel, one_smul]

/-- Every arc of the straight-line family ends at `north`, if `β` does. -/
theorem line_top (ht : β ⊤ = north) (v : Icc (0 : ℝ) 1) : line β (v, ⊤) = north := by
  refine Subtype.ext ?_
  change (1 - (v : ℝ)) • (β ⊤).val + (v : ℝ) • (semicircle ⊤).val = north.val
  rw [ht, semicircle_top, ← add_smul, sub_add_cancel, one_smul]

/-- The straight-line family from a smooth arc to the half circle is a smooth map of the
square. -/
theorem contMDiff_line (hβ : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ β) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (line β) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_of_model_comp ?_
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (β p.2).val) :=
    (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp (hβ.comp contMDiff_snd)
  have h3 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (semicircle p.2).val) :=
    (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp (contMDiff_semicircle.comp contMDiff_snd)
  exact (((contMDiff_const.sub h1).smul h2).add (h1.smul h3)).contMDiffOn

variable (hβ : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ β) (hb : β ⊥ = south) (ht : β ⊤ = north)
  (hpos : ∀ c : Icc (0 : ℝ) 1, 0 < (c : ℝ) → (c : ℝ) < 1 → 0 < (β c).val 0) {d : ℝ → ℝ}
  (hder : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t' => (β (projIcc 0 1 zero_le_one t')).val 1) (d t) (Icc 0 1) t)
  (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < d t)

include hder hd in
/-- An arc whose second coordinate has a positive derivative climbs strictly. -/
theorem strictMonoOn_height :
    StrictMonoOn (fun t' => (β (projIcc 0 1 zero_le_one t')).val 1) (Icc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).mono interior_subset)
    (fun t ht => hd t (interior_subset ht))

include hder hd in
/-- Every arc of the straight-line family from a climbing arc to the half circle climbs
strictly. -/
theorem val_line_one_lt (v : Icc (0 : ℝ) 1) {c c' : Icc (0 : ℝ) 1} (hcc : c < c') :
    (line β (v, c)).val 1 < (line β (v, c')).val 1 := by
  rw [val_line_one, val_line_one]
  have h1 : (β c).val 1 < (β c').val 1 := by
    have := strictMonoOn_height hder hd c.2 c'.2 hcc
    simpa only [projIcc_val] using this
  have hpi := Real.pi_pos
  have h2 : Real.cos (π * c') < Real.cos (π * c) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hpi.le c.2.1, by nlinarith [c.2.2]⟩
      ⟨mul_nonneg hpi.le c'.2.1, by nlinarith [c'.2.2]⟩ (mul_lt_mul_of_pos_left hcc hpi)
  have hv0 := v.2.1
  have hv1 := v.2.2
  change (1 - (v : ℝ)) * (β c).val 1 + (v : ℝ) * -Real.cos (π * c) <
    (1 - (v : ℝ)) * (β c').val 1 + (v : ℝ) * -Real.cos (π * c')
  rcases hv1.eq_or_lt with hv | hv
  · rw [hv]
    linarith
  · nlinarith [mul_pos (sub_pos.2 hv) (sub_pos.2 h1), mul_nonneg hv0 (sub_pos.2 h2).le]

include hder hd in
/-- Every arc of the straight-line family from a climbing arc to the half circle is
injective. -/
theorem injective_line (v : Icc (0 : ℝ) 1) : Function.Injective fun c => line β (v, c) := by
  intro c c' e
  have e1 : (line β (v, c)).val 1 = (line β (v, c')).val 1 := congrArg (fun y => y.val 1) e
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · exact absurd e1 (val_line_one_lt hder hd v hlt).ne
  · exact heq
  · exact absurd e1 (val_line_one_lt hder hd v hgt).ne'

include hb ht hpos in
/-- An arc of the straight-line family, from an arc that meets the boundary line at its two ends
only to the half circle, meets the boundary line at its two ends only. -/
theorem line_mem_boundary_iff (v c : Icc (0 : ℝ) 1) :
    line β (v, c) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ c = ⊥ ∨ c = ⊤ := by
  constructor
  · intro hmem
    by_contra hne
    push Not at hne
    have hc0 : (0 : ℝ) < c := lt_of_le_of_ne c.2.1 fun e => hne.1 (Subtype.ext e.symm)
    have hc1 : (c : ℝ) < 1 := lt_of_le_of_ne c.2.2 fun e => hne.2 (Subtype.ext e)
    rw [mem_boundary_euclideanHalfSpace_iff, val_line_zero] at hmem
    have h1 := hpos c hc0 hc1
    have h2 : 0 < Real.sin (π * c) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hv0 := v.2.1
    have hv1 := v.2.2
    change (1 - (v : ℝ)) * (β c).val 0 + (v : ℝ) * Real.sin (π * c) = 0 at hmem
    rcases hv1.eq_or_lt with hv | hv
    · rw [hv] at hmem
      linarith
    · nlinarith [mul_pos (sub_pos.2 hv) h1, mul_nonneg hv0 h2.le]
  · rintro (rfl | rfl)
    · rw [line_bot hb, mem_boundary_euclideanHalfSpace_iff]
      exact val_south_zero
    · rw [line_top ht, mem_boundary_euclideanHalfSpace_iff]
      exact val_north_zero

include hβ hder hd in
/-- Every arc of the straight-line family from a climbing arc to the half circle is an
immersion. -/
theorem injective_mfderiv_line (v c : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (fun c => line β (v, c)) c) := by
  rcases v.2.2.eq_or_lt with hv | hv
  · have hv' : v = 1 := Subtype.ext hv
    have hfun : (fun c => line β (v, c)) = semicircle := by
      funext c
      rw [hv', line_one]
    rw [hfun]
    exact injective_mfderiv_semicircle c
  · have hslice : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ fun c => line β (v, c) :=
      (contMDiff_line hβ).comp (contMDiff_const.prodMk contMDiff_id)
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
        (fun t : ℝ => line β (v, projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
      hslice.comp_contMDiffOn contMDiffOn_projIcc
    have hfun : (fun c => line β (v, c)) =
        fun s : Icc (0 : ℝ) 1 => (fun t : ℝ => line β (v, projIcc 0 1 zero_le_one t)) s := by
      funext c
      simp only [projIcc_val]
    rw [hfun]
    have hpi := Real.pi_pos
    have hsin : 0 ≤ Real.sin (π * c) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le c.2.1) (by nlinarith [c.2.2])
    have hY : HasDerivWithinAt
        ((fun y : EuclideanHalfSpace 2 => y.val 1) ∘
          fun t : ℝ => line β (v, projIcc 0 1 zero_le_one t))
        ((1 - (v : ℝ)) * d c + (v : ℝ) * (Real.sin (π * c) * π)) (Icc 0 1) c := by
      have h1 := (hder c c.2).const_mul (1 - (v : ℝ))
      have h2 : HasDerivWithinAt (fun t' : ℝ => (v : ℝ) * -Real.cos (π * t'))
          ((v : ℝ) * (Real.sin (π * c) * π)) (Icc 0 1) c := by
        have h3 : HasDerivAt (fun s : ℝ => π * s) π c := by
          simpa using (hasDerivAt_id (c : ℝ)).const_mul π
        have h4 := (((Real.hasDerivAt_cos _).comp (c : ℝ) h3).neg.const_mul (v : ℝ))
        have h5 : (v : ℝ) * -(-Real.sin (π * c) * π) = (v : ℝ) * (Real.sin (π * c) * π) := by
          ring
        rw [h5] at h4
        exact h4.hasDerivWithinAt
      have hval : ∀ t' ∈ Icc (0 : ℝ) 1,
          ((fun y : EuclideanHalfSpace 2 => y.val 1) ∘
            fun t : ℝ => line β (v, projIcc 0 1 zero_le_one t)) t' =
          (1 - (v : ℝ)) * (β (projIcc 0 1 zero_le_one t')).val 1 +
            (v : ℝ) * -Real.cos (π * t') := by
        intro t' ht'
        change (line β (v, projIcc 0 1 zero_le_one t')).val 1 = _
        rw [val_line_one]
        simp only [projIcc_of_mem _ ht']
      exact (h1.add h2).congr hval (hval c c.2)
    have hc : (1 - (v : ℝ)) * d c + (v : ℝ) * (Real.sin (π * c) * π) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hv) (hd c c.2))
        (mul_nonneg v.2.1 (mul_nonneg hsin hpi.le))).ne'
    have hne := mfderivWithin_ne_zero_of_comp (I := 𝓡∂ 2)
      (mdifferentiableAt_halfSpace_coord 1 _)
      ((hγ c c.2).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc zero_lt_one) c c.2) hY hc
    exact TwoArcsLift.injective_mfderiv_comp_val c
      ((hγ c c.2).mdifferentiableWithinAt (by simp)) hne

end Line

/-! ### The ends of a family of arcs -/

/-- A continuous map of the interval into a set of two different points is constant. -/
theorem eq_of_mem_pair {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : Icc (0 : ℝ) 1 → Y}
    (hf : Continuous f) {a b : Y} (hab : a ≠ b) (hmem : ∀ s, f s = a ∨ f s = b)
    (h0 : f 0 = a) (s : Icc (0 : ℝ) 1) : f s = a := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hcl : IsClosed (f ⁻¹' {a}) := isClosed_singleton.preimage hf
  have hop : IsOpen (f ⁻¹' {a}) := by
    have hc : (f ⁻¹' {a})ᶜ = f ⁻¹' {b} := by
      ext u
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
      constructor
      · intro hu
        exact (hmem u).resolve_left hu
      · intro hu hu'
        exact hab (hu'.symm.trans hu)
    rw [← isClosed_compl_iff, hc]
    exact isClosed_singleton.preimage hf
  have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, h0⟩
  exact (huniv ▸ mem_univ s : s ∈ f ⁻¹' {a})

/-! ### All the push-offs of the boundary segment have the class of the half circle -/

/-- **The bands over a push-off of the boundary segment have the class of the bands over the
half circle.**  In the closed half-plane with a finite set `X` of marked points that contains
`south` and `north`, let `h` be a smooth family of arcs from `south` to `north`, immersions of
the interval, that starts at the segment of the boundary line, and whose arcs at positive
parameters are injective and meet the boundary line at their two ends only.  Then a tangle whose
points are those of a vertical band over the last arc of the family and a tangle whose points
are those of a vertical band over the half circle have the same class in the skein module. -/
theorem mk_eq_of_pushOff (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    {X : Set (EuclideanHalfSpace 2)} (hX : X.Finite) (hsX : south ∈ X) (hnX : north ∈ X)
    (R : Type*) [CommRing R] (q : Rˣ)
    {h : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → EuclideanHalfSpace 2}
    (hsm : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ h)
    (h0 : ∀ c, h (0, c) = boundarySegment c)
    (hd : ∀ s c, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (fun c => h (s, c)) c))
    (hinj : ∀ s : Icc (0 : ℝ) 1, 0 < s → Function.Injective fun c => h (s, c))
    (hoff : ∀ s : Icc (0 : ℝ) 1, 0 < s → ∀ c : Icc (0 : ℝ) 1, 0 < (c : ℝ) → (c : ℝ) < 1 →
      h (s, c) ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hends : ∀ s, h (s, ⊥) = south ∧ h (s, ⊤) = north)
    {T T' : StatedTangle (𝓡∂ 2) X Unit} {η η' : Icc (0 : ℝ) 1 → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hη : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η) (hη' : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ η')
    (hT : T.1.1 = {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = h (1, c) ∧ |p.2 - η c| ≤ r})
    (hT' : T'.1.1 =
      {p : EuclideanHalfSpace 2 × ℝ | ∃ c, p.1 = semicircle c ∧ |p.2 - η' c| ≤ r'}) :
    mk o X R q T = mk o X R q T' := by
  obtain ⟨ε, hε, hslope⟩ := exists_slope_gt hsm h0
  have hεmem : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2⟩
  let e : Icc (0 : ℝ) 1 := ⟨ε, hεmem⟩
  have he : (0 : Icc (0 : ℝ) 1) < e := Subtype.coe_lt_coe.1 hε.1
  have hcompX : connectedComponentIn X south ≠ connectedComponentIn X north := by
    rw [IntervalArcLift.connectedComponentIn_eq_singleton_of_finite hX hsX,
      IntervalArcLift.connectedComponentIn_eq_singleton_of_finite hX hnX]
    exact fun e => south_ne_north (singleton_injective e)
  have hbd : ∀ s : Icc (0 : ℝ) 1, 0 < s → ∀ c,
      h (s, c) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ c = ⊥ ∨ c = ⊤ := by
    intro s hs c
    constructor
    · intro hmem
      by_contra hne
      push Not at hne
      have hc0 : (0 : ℝ) < c := lt_of_le_of_ne c.2.1 fun e => hne.1 (Subtype.ext e.symm)
      have hc1 : (c : ℝ) < 1 := lt_of_le_of_ne c.2.2 fun e => hne.2 (Subtype.ext e)
      exact hoff s hs c hc0 hc1 hmem
    · rintro (rfl | rfl)
      · rw [(hends s).1, mem_boundary_euclideanHalfSpace_iff]
        exact val_south_zero
      · rw [(hends s).2, mem_boundary_euclideanHalfSpace_iff]
        exact val_north_zero
  have hXs : ∀ s, h (s, ⊥) ∈ X ∧ h (s, ⊤) ∈ X := fun s => by
    rw [(hends s).1, (hends s).2]
    exact ⟨hsX, hnX⟩
  have hcs : ∀ s, connectedComponentIn X (h (s, ⊥)) ≠ connectedComponentIn X (h (s, ⊤)) :=
    fun s => by
      rw [(hends s).1, (hends s).2]
      exact hcompX
  -- the arc number `ε` of the family
  have hβ : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ fun c => h (e, c) :=
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨Tε, hTε⟩ := IntervalArcLift.exists_statedTangle_band (X := X) hβ (hd e) (hinj e he)
    (hbd e he) (hXs e) (hcs e) (η := fun _ => 0) contMDiff_const one_pos
  have h1 : mk o X R q Tε = mk o X R q T :=
    IntervalArcLift.mk_eq_of_band_family o R q hsm (s₀ := e) (s₁ := 1) e.2.2
      (fun s hs _ => hd s) (fun s hs _ => hinj s (he.trans_le hs))
      (fun s hs _ => hbd s (he.trans_le hs)) (fun s _ _ => hXs s) (fun s _ _ => hcs s)
      one_pos hr contMDiff_const hη hTε hT
  -- the straight-line family from the arc number `ε` to the half circle
  have hpos : ∀ c : Icc (0 : ℝ) 1, 0 < (c : ℝ) → (c : ℝ) < 1 → 0 < (h (e, c)).val 0 := by
    intro c hc0 hc1
    have hne := hoff e he c hc0 hc1
    rw [mem_boundary_euclideanHalfSpace_iff] at hne
    exact lt_of_le_of_ne (h (e, c)).2 (Ne.symm hne)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t' => (h (e, projIcc 0 1 zero_le_one t')).val 1)
        (fderivWithin ℝ (coord h 1) (Icc 0 1 ×ˢ Icc 0 1) (ε, t) ((0 : ℝ), (1 : ℝ)))
        (Icc 0 1) t := by
    intro t ht
    have h2 := hasDerivWithinAt_coord hsm 1 hεmem ht
    have e2 : projIcc (0 : ℝ) 1 zero_le_one ε = e := projIcc_of_mem _ hεmem
    have hfun : (fun t' => coord h 1 (ε, t')) =
        fun t' => (h (e, projIcc 0 1 zero_le_one t')).val 1 := by
      funext t'
      change (h (projIcc 0 1 zero_le_one ε, projIcc 0 1 zero_le_one t')).val 1 = _
      rw [e2]
    rwa [hfun] at h2
  have hdpos : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < fderivWithin ℝ (coord h 1) (Icc 0 1 ×ˢ Icc 0 1) (ε, t) ((0 : ℝ), (1 : ℝ)) :=
    fun t ht => zero_lt_one.trans (hslope ε (right_mem_Icc.2 hε.1.le) t ht)
  have hb := (hends e).1
  have ht := (hends e).2
  have hTε' : Tε.1.1 = {p : EuclideanHalfSpace 2 × ℝ |
      ∃ c, p.1 = line (fun c => h (e, c)) (0, c) ∧
        |p.2 - (fun _ : Icc (0 : ℝ) 1 => (0 : ℝ)) c| ≤ 1} := by
    rw [hTε]
    simp only [line_zero]
  have hT'' : T'.1.1 = {p : EuclideanHalfSpace 2 × ℝ |
      ∃ c, p.1 = line (fun c => h (e, c)) (1, c) ∧ |p.2 - η' c| ≤ r'} := by
    rw [hT']
    simp only [line_one]
  have h2 : mk o X R q Tε = mk o X R q T' :=
    IntervalArcLift.mk_eq_of_band_family o R q (contMDiff_line hβ) (s₀ := 0) (s₁ := 1)
      (Subtype.coe_le_coe.1 zero_le_one)
      (fun v _ _ => injective_mfderiv_line hβ hder hdpos v)
      (fun v _ _ => injective_line hder hdpos v)
      (fun v _ _ => line_mem_boundary_iff hb ht hpos v)
      (fun v _ _ => by rw [line_bot hb, line_top ht]; exact ⟨hsX, hnX⟩)
      (fun v _ _ => by rw [line_bot hb, line_top ht]; exact hcompX)
      one_pos hr' contMDiff_const hη' hTε' hT''
  rw [← h1, h2]

end Skein.HalfPlanePushOff
