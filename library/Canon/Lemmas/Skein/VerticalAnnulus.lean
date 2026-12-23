/-
A vertical annulus over a simple closed curve of the plane is a trivial framed knot.
-/
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Skein.Module

/-!
# Vertical annuli over simple closed curves of the plane

Let `γ` be a smooth regular simple closed curve of the plane, of period `1`, and let
`ηlo < ηhi` be smooth functions of period `1`.  The vertical segments `[ηlo τ, ηhi τ]` over the
points `γ τ` sweep out an annulus in `ℝ³`.  This file shows that the framed link swept out is a
trivial framed knot: it is isotopic to the image of the standard flat annulus under an oriented
coordinate ball.

The annulus is the band of half-width `1` along the curve of the middles of the segments, framed
by the vertical field of half the lengths of the segments.  This framed knot is compared with the
flat round annulus in four steps: the field is turned into the constant vertical field (both
point upwards), the vertical field into the field of horizontal normals
(`Diagram.PlaneDiagram.IsProjectionOf.blackboard_isotopic_horizontalFramed`), and knots framed by
their horizontal normals are classified by the knot and the writhe of the diagram
(`Diagram.PlaneDiagram.IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq`): here both
diagrams have no crossing, so the knots are trivial and the writhes vanish.  The unit circle framed
by its inward normals sweeps out a flat round annulus.

## Main definitions

* `Skein.VerticalAnnulus.core`, `Skein.VerticalAnnulus.field`: the curve of the middles of the
  vertical segments and the vertical field of their half-lengths, with period `2π`.
* `Skein.VerticalAnnulus.framedKnot`: the framed knot they form.

## Main results

* `Skein.VerticalAnnulus.bandSet_bandOfWidth_framedKnot`: the band of half-width `1` of the framed
  knot sweeps out the union of the vertical segments.
* `Skein.VerticalAnnulus.isotopic_inwardUnknot`: the framed knot is isotopic to the unit circle
  framed by its inward normals.
* `Skein.exists_isotopicB_standardAnnulus_of_vertical`: a framed link swept out by the vertical
  segments over a simple closed curve of the plane is isotopic to the standard annulus of an
  oriented ball.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace VerticalAnnulus

open Diagram (vertProj vertProjL vertProjL_apply vertical)

/-- The curve of the middles of the vertical segments `[ηlo τ, ηhi τ]` over the points `γ τ` of a
plane curve, with the parameter `θ = 2π τ`. -/
def core (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ηlo ηhi : ℝ → ℝ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[γ (θ / (2 * Real.pi)) 0, γ (θ / (2 * Real.pi)) 1,
    (ηlo (θ / (2 * Real.pi)) + ηhi (θ / (2 * Real.pi))) / 2]

/-- The vertical field of the half-lengths of the segments `[ηlo τ, ηhi τ]`, with the parameter
`θ = 2π τ`. -/
def field (ηlo ηhi : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((ηhi (θ / (2 * Real.pi)) - ηlo (θ / (2 * Real.pi))) / 2) • vertical

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ηlo ηhi : ℝ → ℝ}

/-- The height of the curve of the middles. -/
theorem core_apply_two (θ : ℝ) :
    core γ ηlo ηhi θ 2 = (ηlo (θ / (2 * Real.pi)) + ηhi (θ / (2 * Real.pi))) / 2 :=
  rfl

/-- The height of the field of the half-lengths. -/
theorem field_apply_two (θ : ℝ) :
    field ηlo ηhi θ 2 = (ηhi (θ / (2 * Real.pi)) - ηlo (θ / (2 * Real.pi))) / 2 := by
  simp [field]

/-- The vertical projection of the curve of the middles is the plane curve. -/
theorem vertProj_core (θ : ℝ) : vertProj (core γ ηlo ηhi θ) = γ (θ / (2 * Real.pi)) := by
  ext k
  fin_cases k <;> simp [vertProj, core]

/-- The field of the half-lengths is vertical. -/
theorem vertProj_field (θ : ℝ) : vertProj (field ηlo ηhi θ) = 0 := by
  ext k
  fin_cases k <;> simp [vertProj, field]

/-- A function of period `1` is invariant under the integer translations. -/
theorem apply_add_intCast {α : Type*} {f : ℝ → α} (h : ∀ τ, f (τ + 1) = f τ) (x : ℝ) (k : ℤ) :
    f (x + k) = f x := by
  simpa using (show Function.Periodic f 1 from h).int_mul k x

/-- Adding `2π` to the parameter `θ = 2π τ` adds `1` to `τ`. -/
theorem div_two_pi_add (θ : ℝ) : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  field_simp

section Smooth

variable (hγ : ContDiff ℝ ∞ γ) (hηlo : ContDiff ℝ ∞ ηlo) (hηhi : ContDiff ℝ ∞ ηhi)

include hγ hηlo hηhi in
/-- The curve of the middles is smooth. -/
theorem contDiff_core : ContDiff ℝ ∞ (core γ ηlo ηhi) := by
  have hd : ContDiff ℝ ∞ fun θ : ℝ => θ / (2 * Real.pi) := contDiff_id.div_const _
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.1 hγ 0).comp hd
  · exact (contDiff_euclidean.1 hγ 1).comp hd
  · exact ((hηlo.comp hd).add (hηhi.comp hd)).div_const 2

include hηlo hηhi in
/-- The field of the half-lengths is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ (field ηlo ηhi) := by
  have hd : ContDiff ℝ ∞ fun θ : ℝ => θ / (2 * Real.pi) := contDiff_id.div_const _
  exact (((hηhi.comp hd).sub (hηlo.comp hd)).div_const 2).smul contDiff_const

include hγ hηlo hηhi in
/-- The horizontal part of the velocity of the curve of the middles is the velocity of the plane
curve, up to the change of parameter. -/
theorem vertProj_deriv_core (θ : ℝ) :
    vertProj (deriv (core γ ηlo ηhi) θ) = (2 * Real.pi)⁻¹ • deriv γ (θ / (2 * Real.pi)) := by
  have hdiff : DifferentiableAt ℝ (core γ ηlo ηhi) θ :=
    (contDiff_core hγ hηlo hηhi).differentiable (by simp) θ
  rw [← Diagram.deriv_vertProj_comp hdiff]
  have h1 : (fun s => vertProj (core γ ηlo ηhi s)) = fun s => γ (s / (2 * Real.pi)) :=
    funext vertProj_core
  rw [h1]
  have hγd : HasDerivAt γ (deriv γ (θ / (2 * Real.pi))) (θ / (2 * Real.pi)) :=
    (hγ.differentiable (by simp) _).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) ((2 * Real.pi)⁻¹) θ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const ((2 * Real.pi)⁻¹)
  exact (hγd.scomp θ hlin).deriv

include hηlo hηhi in
/-- The derivative of the field of the half-lengths is vertical. -/
theorem vertProj_deriv_field (θ : ℝ) : vertProj (deriv (field ηlo ηhi) θ) = 0 := by
  have hdiff : DifferentiableAt ℝ (field ηlo ηhi) θ :=
    (contDiff_field hηlo hηhi).differentiable (by simp) θ
  rw [← Diagram.deriv_vertProj_comp hdiff]
  have h1 : (fun s => vertProj (field ηlo ηhi s)) = fun _ => 0 := funext vertProj_field
  rw [h1]
  exact deriv_const θ _

end Smooth

/-- The field of the half-lengths of segments of positive length vanishes nowhere. -/
theorem field_ne_zero (hlt : ∀ τ, ηlo τ < ηhi τ) (θ : ℝ) : field ηlo ηhi θ ≠ 0 := by
  intro h0
  have h2 := field_apply_two (ηlo := ηlo) (ηhi := ηhi) θ
  rw [h0] at h2
  have := hlt (θ / (2 * Real.pi))
  simp only [PiLp.zero_apply] at h2
  linarith

/-- Two points of the curve of the middles over the same point of a simple closed curve have
parameters which differ by a multiple of `2π`. -/
theorem exists_int_of_vertProj_core_eq (hinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k)
    {s t : ℝ} (h : vertProj (core γ ηlo ηhi s) = vertProj (core γ ηlo ηhi t)) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [vertProj_core, vertProj_core] at h
  obtain ⟨k, hk⟩ := hinj _ _ h
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨-k, ?_⟩
  have ht : t = (s / (2 * Real.pi) + k) * (2 * Real.pi) := by
    rw [← hk]
    field_simp
  rw [ht]
  push_cast
  field_simp
  ring

section Knot

variable (hγ : ContDiff ℝ ∞ γ) (hper : ∀ τ, γ (τ + 1) = γ τ) (hγ' : ∀ τ, deriv γ τ ≠ 0)
  (hinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k)
  (hηlo : ContDiff ℝ ∞ ηlo) (hηhi : ContDiff ℝ ∞ ηhi) (hlt : ∀ τ, ηlo τ < ηhi τ)
  (hplo : ∀ τ, ηlo (τ + 1) = ηlo τ) (hphi : ∀ τ, ηhi (τ + 1) = ηhi τ)

include hγ hγ' hηlo hηhi in
/-- The horizontal part of the velocity of the curve of the middles over a regular curve
vanishes nowhere. -/
theorem vertProj_deriv_core_ne_zero (θ : ℝ) : vertProj (deriv (core γ ηlo ηhi) θ) ≠ 0 := by
  rw [vertProj_deriv_core hγ hηlo hηhi]
  exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') (hγ' _)

include hγ hγ' hηlo hηhi hlt in
/-- The field of the half-lengths is nowhere tangent to the curve of the middles. -/
theorem field_ne_smul_deriv_core (θ c : ℝ) :
    field ηlo ηhi θ ≠ c • deriv (core γ ηlo ηhi) θ := by
  intro h
  have h1 := congrArg vertProjL h
  rw [map_smul, vertProjL_apply, vertProjL_apply, vertProj_field] at h1
  have hc : c = 0 :=
    (smul_eq_zero.1 h1.symm).resolve_right (vertProj_deriv_core_ne_zero hγ hγ' hηlo hηhi θ)
  rw [hc, zero_smul] at h
  exact field_ne_zero hlt θ h

include hγ hper hγ' hinj hηlo hηhi hlt hplo hphi in
/-- The framed knot of the vertical annulus over a simple closed curve `γ` of the plane: the
curve of the middles of the segments `[ηlo τ, ηhi τ]` over the points `γ τ`, framed by the vertical
field of their half-lengths. -/
def framedKnot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.ofContDiff (fun _ => core γ ηlo ηhi) (fun _ => field ηlo ηhi)
    (fun _ => contDiff_core hγ hηlo hηhi)
    (fun _ θ => by simp only [core, div_two_pi_add, hper, hplo, hphi])
    (fun _ θ h0 => vertProj_deriv_core_ne_zero hγ hγ' hηlo hηhi θ
      (by rw [h0]; exact map_zero vertProjL))
    (fun i j s t h => ⟨Subsingleton.elim i j,
      exists_int_of_vertProj_core_eq hinj (congrArg vertProj h)⟩)
    (fun _ => contDiff_field hηlo hηhi)
    (fun _ θ => by simp only [field, div_two_pi_add, hplo, hphi])
    (fun _ θ c => field_ne_smul_deriv_core hγ hγ' hηlo hηhi hlt θ c)

/-- The band of half-width `1` of the framed knot of a vertical annulus is a family of bands. -/
theorem isBandFamily_bandOfWidth_framedKnot :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).bandOfWidth 1) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).isBandFamily_bandOfWidth one_pos
    le_rfl (fun i j s t a b _ _ h => ?_) (fun i t a _ => ?_)
  · replace h : core γ ηlo ηhi s + a • field ηlo ηhi s =
        core γ ηlo ηhi t + b • field ηlo ηhi t := h
    have hv : vertProj (core γ ηlo ηhi s) = vertProj (core γ ηlo ηhi t) := by
      have h1 := congrArg vertProjL h
      simpa only [map_add, map_smul, vertProjL_apply, vertProj_field, smul_zero, add_zero]
        using h1
    obtain ⟨k, hk⟩ := exists_int_of_vertProj_core_eq hinj hv
    have e : s / (2 * Real.pi) = t / (2 * Real.pi) + k := by
      rw [sub_eq_iff_eq_add] at hk
      rw [hk]
      field_simp
      ring
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, core_apply_two, field_apply_two, smul_eq_mul,
      e, apply_add_intCast hplo, apply_add_intCast hphi] at h2
    have hpos := hlt (t / (2 * Real.pi))
    refine ⟨Subsingleton.elim i j, ?_, k, hk⟩
    have h3 : (a - b) * ((ηhi (t / (2 * Real.pi)) - ηlo (t / (2 * Real.pi))) / 2) = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  · change LinearIndependent ℝ ![deriv (core γ ηlo ηhi) t + a • deriv (field ηlo ηhi) t,
      field ηlo ηhi t]
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have h1 := congrArg vertProjL hxy
    simp only [map_add, map_smul, map_zero, vertProjL_apply, vertProj_field,
      vertProj_deriv_field hηlo hηhi, smul_zero, add_zero] at h1
    have hx : x = 0 :=
      (smul_eq_zero.1 h1).resolve_right (vertProj_deriv_core_ne_zero hγ hγ' hηlo hηhi t)
    rw [hx, zero_smul, zero_add] at hxy
    exact ⟨hx, (smul_eq_zero.1 hxy).resolve_right (field_ne_zero hlt t)⟩

/-- The band of half-width `1` of the framed knot of a vertical annulus sweeps out the union of
the vertical segments `[ηlo τ, ηhi τ]` over the points `γ τ`. -/
theorem bandSet_bandOfWidth_framedKnot :
    bandSet ((framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).bandOfWidth 1) =
      {p | ∃ τ, p 0 = γ τ 0 ∧ p 1 = γ τ 1 ∧ ηlo τ ≤ p 2 ∧ p 2 ≤ ηhi τ} := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hb : ∀ (i : Fin 1) (s t : ℝ),
      (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).bandOfWidth 1 i (s, t) =
        core γ ηlo ηhi (2 * Real.pi * s) + (1 * t) • field ηlo ηhi (2 * Real.pi * s) :=
    fun _ _ _ => rfl
  have e : ∀ s : ℝ, 2 * Real.pi * s / (2 * Real.pi) = s := fun s => by field_simp
  ext p
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rw [hb]
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hpos := hlt s
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · simp [core, field, e]
    · simp [core, field, e]
    · simp only [PiLp.add_apply, PiLp.smul_apply, core_apply_two, field_apply_two, smul_eq_mul, e]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, core_apply_two, field_apply_two, smul_eq_mul, e]
      nlinarith
  · rintro ⟨τ, h0, h1, h2, h3⟩
    have hpos : 0 < (ηhi τ - ηlo τ) / 2 := by linarith [hlt τ]
    refine ⟨0, τ, (p 2 - (ηlo τ + ηhi τ) / 2) / ((ηhi τ - ηlo τ) / 2), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
      constructor <;> linarith
    · rw [hb]
      ext k
      fin_cases k
      · simp [core, field, e, h0]
      · simp [core, field, e, h1]
      · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, core_apply_two,
          field_apply_two, smul_eq_mul, e, one_mul]
        rw [div_mul_cancel₀ _ hpos.ne']
        ring

/-- **The framed knot of a vertical annulus over a simple closed curve of the plane is trivial**:
it is isotopic to the unit circle framed by its inward horizontal normals. -/
theorem isotopic_inwardUnknot :
    (framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).IsotopicB Diagram.inwardUnknot := by
  set K := framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi with hK
  have himm : ∀ (i : Fin 1) (t : ℝ), vertProj (deriv (K.toLink i) t) ≠ 0 := fun _ t =>
    vertProj_deriv_core_ne_zero hγ hγ' hηlo hηhi t
  have hinj' : ∀ (i j : Fin 1) (s t : ℝ), vertProj (K.toLink i s) = vertProj (K.toLink j t) →
      Diagram.SameParam i j s t := fun i j s t h =>
    ⟨Subsingleton.elim i j, exists_int_of_vertProj_core_eq hinj h⟩
  have hDp := Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective K.toLink himm hinj'
  have hD0 := Diagram.PlaneDiagram.crossings_ofLinkInjective K.toLink himm hinj'
  -- the field and the constant vertical field both point upwards
  have h1 : K.IsotopicB (Knot.FramedLink.blackboard K.toLink vertical
      hDp.vertical_ne_smul_deriv) := by
    refine Knot.FramedLink.isotopic_of_framing_segment _ _ (fun _ _ => rfl)
      (fun u hu i t c h => ?_)
    have hpos := hlt (t / (2 * Real.pi))
    set m : ℝ := (1 - u) * ((ηhi (t / (2 * Real.pi)) - ηlo (t / (2 * Real.pi))) / 2) + u
      with hm
    have hm0 : 0 < m := by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [hm, ← h0]
        linarith
      · have := mul_nonneg (sub_nonneg.2 hu.2)
          (show (0 : ℝ) ≤ (ηhi (t / (2 * Real.pi)) - ηlo (t / (2 * Real.pi))) / 2 by linarith)
        linarith
    replace h : (1 - u) • field ηlo ηhi t + u • vertical =
        c • deriv (core γ ηlo ηhi) t := h
    have e : (1 - u) • field ηlo ηhi t + u • vertical = m • vertical := by
      rw [field, smul_smul, ← add_smul]
    rw [e] at h
    refine hDp.vertical_ne_smul_deriv i t (m⁻¹ * c) ?_
    change vertical = (m⁻¹ * c) • deriv (core γ ηlo ηhi) t
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hm0.ne', one_smul]
  -- the vertical field is turned into the horizontal normals
  have h2 := hDp.blackboard_isotopic_horizontalFramed
  -- knots framed by horizontal normals over diagrams without crossings
  have h3 : (Diagram.horizontalFramed K.toLink hDp.deriv_horizontal).IsotopicB
      Diagram.inwardUnknot := by
    refine (Diagram.PlaneDiagram.IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq
      (K₁ := Diagram.horizontalFramed K.toLink hDp.deriv_horizontal)
      (K₂ := Diagram.inwardUnknot) hDp
      (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩)
      Diagram.roundCircle_isProjectionOf_unknot
      (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩)).2 ⟨?_, ?_⟩
    · refine (Diagram.PlaneDiagram.isDiagramOf_ofLinkInjective K.toLink himm
        hinj').isotopic_unknot_of_crossingNumber_le_two ?_
      rw [Diagram.PlaneDiagram.crossingNumber_ofLinkInjective]
      norm_num
    · rw [Diagram.PlaneDiagram.writhe_eq_zero_of_crossings_eq_empty _ hD0,
        Diagram.PlaneDiagram.writhe_eq_zero_of_crossings_eq_empty _ Diagram.crossings_roundCircle]
  exact h1.trans (h2.trans h3)

end Knot

/-- The homothety of ratio `2 / 3` is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_two_thirds_smul :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 : ℝ) • p) := by
  have hc : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 : ℝ) • p :=
    contDiff_id.const_smul _
  refine ⟨hc.contMDiff, fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_,
    fun p _ q _ h => smul_right_injective _ (by norm_num : (2 / 3 : ℝ) ≠ 0) h⟩
  have hf : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 : ℝ) • p) z =
      (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((hasFDerivAt_id z).const_smul (2 / 3 : ℝ)).fderiv
  rw [hf, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- The flat round annulus between the radii `2 / 3` and `4 / 3` is the image of the standard
flat annulus under the homothety of ratio `2 / 3`. -/
theorem image_two_thirds_smul_standardAnnulus :
    (fun p : EuclideanSpace ℝ (Fin 3) => (2 / 3 : ℝ) • p) '' standardAnnulus =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ (1 - 1 / 3 : ℝ) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 ∧
        p 0 ^ 2 + p 1 ^ 2 ≤ (1 + 1 / 3 : ℝ) ^ 2} := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq2, hq1, hq4⟩, rfl⟩
    simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by rw [hq2, mul_zero], ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h2, h1, h4⟩
    refine ⟨(3 / 2 : ℝ) • p, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [h2]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · simp only [smul_smul]
      norm_num

end VerticalAnnulus

open VerticalAnnulus in
/-- **A vertical annulus over a simple closed curve of the plane is a trivial framed knot.**
A framed link of `ℝ³` swept out by the vertical segments `[ηlo τ, ηhi τ]` over the points `γ τ` of
a smooth regular simple closed curve of the plane is isotopic to the standard annulus of an
oriented ball. -/
theorem exists_isotopicB_standardAnnulus_of_vertical {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hper : ∀ τ, γ (τ + 1) = γ τ) (hγ' : ∀ τ, deriv γ τ ≠ 0)
    (hinj : ∀ τ τ', γ τ = γ τ' → ∃ k : ℤ, τ' = τ + k) {ηlo ηhi : ℝ → ℝ}
    (hηlo : ContDiff ℝ ∞ ηlo) (hηhi : ContDiff ℝ ∞ ηhi) (hlt : ∀ τ, ηlo τ < ηhi τ)
    (hplo : ∀ τ, ηlo (τ + 1) = ηlo τ) (hphi : ∀ τ, ηhi (τ + 1) = ηhi τ)
    (L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) =
      {p | ∃ τ, p 0 = γ τ 0 ∧ p 1 = γ τ 1 ∧ ηlo τ ≤ p 2 ∧ p 2 ≤ ηhi τ}) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
        (L' : Set (EuclideanSpace ℝ (Fin 3))) = φ '' standardAnnulus ∧ L.IsotopicB L' := by
  have hw : (0 : ℝ) < 1 / 3 := by norm_num
  have hw1 : (1 / 3 : ℝ) < 1 := by norm_num
  set K := framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi with hK
  have hband := isBandFamily_bandOfWidth_framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi
  have hLK : L = K.bandLink 1 hband :=
    FramedLink.ext (hL.trans
      (bandSet_bandOfWidth_framedKnot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).symm)
  have hcl := (isotopic_inwardUnknot hγ hper hγ' hinj hηlo hηhi hlt hplo hphi).skeinClass_eq
  rw [K.skeinClass_eq one_pos hband,
    Diagram.inwardUnknot.skeinClass_eq hw (Diagram.isBandFamily_inwardUnknot hw hw1)] at hcl
  refine ⟨fun p => (2 / 3 : ℝ) • p,
    Diagram.inwardUnknot.bandLink (1 / 3) (Diagram.isBandFamily_inwardUnknot hw hw1),
    isOrientedBall_two_thirds_smul, ?_, ?_⟩
  · rw [Knot.FramedLink.coe_bandLink, Diagram.bandSet_inwardUnknot hw hw1,
      image_two_thirds_smul_standardAnnulus]
  · rw [hLK]
    exact Quotient.exact hcl

end Skein
