/-
The total framing of the band link of curves with a normal field, by push-offs.
-/
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# The framing of a band along a framed link, by push-offs

For a framed link `K` of `ℝ³` given by curves with a normal field, the framed link swept out by
the thin bands along `K` (`Knot.FramedLink.bandLink`) has a total framing
(`Skein.FramedLink.framing`), defined by the Gauss linking integrals of the two edges of each
band.  Here it is computed by the push-offs of the components along the field.

* `Knot.FramedLink.gaussLinking_edgeCurve_bandOfWidth`: the linking integral of the two edges of
  a band is the linking integral of the component and its push-off.
* `Knot.FramedLink.framing_bandLink`: `4π` times the total framing of the band link is the sum
  over the components of the linking integrals of the component and its push-off.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace FramedLink

open Skein GaussLinking

variable {n : ℕ}

/-- The Gauss linking integral of the two edges of a band along a framed link in `ℝ³` is the
Gauss linking integral of the link component and its push-off along the field, by any amount not
exceeding the half-width of the band. -/
theorem gaussLinking_edgeCurve_bandOfWidth (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) {w ε : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w)
    (hε : 0 < ε) (hεw : ε ≤ w)
    (i : Fin n) :
    gaussLinking 1 (edgeCurve (K.bandOfWidth w) i 1) (edgeCurve (K.bandOfWidth w) i (-1)) =
      linkingIntegral (K.toFun i) (K.pushoff i ε) := by
  have hlev0 : 0 < ε / w := div_pos hε hwpos
  have hlev1 : ε / w ≤ 1 := (div_le_one hwpos).2 hεw
  -- the upper edge is moved down to the level of the push-off
  have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun v s => edgeCurve (K.bandOfWidth w) i v s)
    (c₂ := fun _ s => edgeCurve (K.bandOfWidth w) i (-1) s)
    (hw.contDiff_edgeCurve i ENat.LEInfty.out)
    ((hw.contDiff_edgeCurve_apply i (-1) ENat.LEInfty.out).comp contDiff_snd)
    (fun v s => hw.edgeCurve_add_one i v s) (fun _ s => hw.edgeCurve_add_one i (-1) s)
    (u := 1) (u' := ε / w) (fun v hv s s' => by
      have hv' : ε / w ≤ v ∧ v ≤ 1 := by
        rw [uIcc_of_ge hlev1] at hv
        exact hv
      exact hw.edgeCurve_ne (abs_le.2 ⟨by linarith, hv'.2⟩) (by norm_num)
        (Or.inr (by linarith)) s s')
  -- the lower edge is moved up to the core
  have h2 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun _ s => edgeCurve (K.bandOfWidth w) i (ε / w) s)
    (c₂ := fun v s => edgeCurve (K.bandOfWidth w) i v s)
    ((hw.contDiff_edgeCurve_apply i (ε / w) ENat.LEInfty.out).comp contDiff_snd)
    (hw.contDiff_edgeCurve i ENat.LEInfty.out)
    (fun _ s => hw.edgeCurve_add_one i (ε / w) s) (fun v s => hw.edgeCurve_add_one i v s)
    (u := -1) (u' := 0) (fun v hv s s' => by
      have hv' : -1 ≤ v ∧ v ≤ 0 := by
        rw [uIcc_of_le (by norm_num)] at hv
        exact hv
      exact hw.edgeCurve_ne (abs_le.2 ⟨by linarith, hlev1⟩) (abs_le.2 ⟨hv'.1, by linarith⟩)
        (Or.inr (by linarith)) s s')
  have e1 : edgeCurve (K.bandOfWidth w) i (ε / w) =
      fun s => (fun t => coords3 (K.pushoff i ε t)) (2 * Real.pi * s) := by
    funext s
    simp only [edgeCurve, bandOfWidth, pushoff]
    rw [mul_div_cancel₀ _ hwpos.ne']
  have e0 : edgeCurve (K.bandOfWidth w) i 0 =
      fun s => (fun t => coords3 (K.toFun i t)) (2 * Real.pi * s) := by
    funext s
    simp [edgeCurve, bandOfWidth]
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have h3 := gaussLinking_comp_mul_left hpi (2 * Real.pi) (fun t => coords3 (K.pushoff i ε t))
    (fun t => coords3 (K.toFun i t))
  rw [div_self hpi] at h3
  have hc0 : ContDiff ℝ 1 (K.toFun i) := (K.toLink.contDiff i).of_le (by exact_mod_cast le_top)
  have hcf : ContDiff ℝ 1 (K.framing i) := (K.contDiff_framing i).of_le (by exact_mod_cast le_top)
  have hc1 : ContDiff ℝ 1 (K.pushoff i ε) := hc0.add (hcf.const_smul ε)
  have hne : ∀ s t, K.pushoff i ε s ≠ K.toFun i t := by
    intro s t h
    have h' := hw.edgeCurve_ne (i := i) (j := i) (t := ε / w) (t' := 0)
      (abs_le.2 ⟨by linarith, hlev1⟩) (by simp) (Or.inr hlev0.ne') (s / (2 * Real.pi))
      (t / (2 * Real.pi))
    apply h'
    rw [e1, e0]
    simp only
    rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, h]
  calc gaussLinking 1 (edgeCurve (K.bandOfWidth w) i 1) (edgeCurve (K.bandOfWidth w) i (-1))
      = gaussLinking 1 (edgeCurve (K.bandOfWidth w) i (ε / w))
          (edgeCurve (K.bandOfWidth w) i (-1)) := h1
    _ = gaussLinking 1 (edgeCurve (K.bandOfWidth w) i (ε / w))
          (edgeCurve (K.bandOfWidth w) i 0) := h2
    _ = linkingIntegral (K.pushoff i ε) (K.toFun i) := by
        rw [e1, e0, h3]
        rfl
    _ = linkingIntegral (K.toFun i) (K.pushoff i ε) := linkingIntegral_symm hc1 hc0 hne

/-- The framing integral of the bands of half-width `w` along a framed link in `ℝ³` is the sum
over the components of the Gauss linking integrals of the component and its push-off along the
field, by any amount not exceeding `w`. -/
theorem framingIntegral_bandOfWidth (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) {w ε : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w)
    (hε : 0 < ε) (hεw : ε ≤ w) :
    framingIntegral (K.bandOfWidth w) = ∑ i, linkingIntegral (K.toFun i) (K.pushoff i ε) :=
  Finset.sum_congr rfl fun i _ => K.gaussLinking_edgeCurve_bandOfWidth hw hwpos hε hεw i

/-- The total framing of the framed link swept out by the bands of half-width `w` along a framed
link `K` in `ℝ³`: `4π` times it is the sum over the components of the Gauss linking integrals of
the component and its push-off along the field. -/
theorem framing_bandLink (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) {w ε : ℝ}
    (hw : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (K.bandOfWidth w)) (hwpos : 0 < w)
    (hε : 0 < ε) (hεw : ε ≤ w) :
    4 * Real.pi * ((K.bandLink w hw).framing : ℝ) =
      ∑ i, linkingIntegral (K.toFun i) (K.pushoff i ε) := by
  rw [← K.framingIntegral_bandOfWidth hw hwpos hε hεw]
  exact ((K.bandLink w hw).framingIntegral_eq hw rfl).symm

end FramedLink

end Knot
