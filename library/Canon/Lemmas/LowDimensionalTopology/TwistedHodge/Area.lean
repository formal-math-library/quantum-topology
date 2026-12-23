/-
The cones over the relator polygon have the area of the geodesic polygon.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Polygon

/-!
# The area of the relator polygon by cones

The integral of `dx / y` along a path differs from that along the geodesic with the same ends by
the integral of an invariant expression; so round the polygon of the relator the two sums agree.

## Main results

* `LowDimensionalTopology.TwistedHodge.re_sum_coneIntegral_area`
-/

open Complex Set MeasureTheory FlatConnection QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

/-- The density of the hyperbolic area. -/
def areaDensity (z : ℂ) : ℂ :=
  ((z.im ^ 2)⁻¹ : ℝ)

/-- A form whose differential is the hyperbolic area form. -/
def areaForm (z : ℂ) : ℂ :=
  (z.im⁻¹ : ℝ)

/-- The area density is smooth. -/
theorem contDiffOn_areaDensity : ContDiffOn ℝ ∞ areaDensity upperHalfPlaneSet :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((imCLM.contDiff.contDiffOn.pow 2).inv fun z hz => pow_ne_zero 2
      (ne_of_gt (show 0 < z.im from hz)))

/-- The form is smooth. -/
theorem contDiffOn_areaForm : ContDiffOn ℝ ∞ areaForm upperHalfPlaneSet :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (imCLM.contDiff.contDiffOn.inv fun z hz => ne_of_gt (show 0 < z.im from hz))

/-- The `∂̄` of the form is the area density. -/
theorem dzbar_areaForm {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    2 * I * dzbar areaForm z = areaDensity z := by
  have hz0 : z.im ≠ 0 := ne_of_gt hz
  have h1 : HasFDerivAt areaForm (ofRealCLM.comp ((-(z.im ^ 2)⁻¹) • imCLM)) z :=
    ofRealCLM.hasFDerivAt.comp z ((hasDerivAt_inv hz0).comp_hasFDerivAt z imCLM.hasFDerivAt)
  have h2 := (dz_eq_of_hasFDerivAt h1 (a := ((z.im ^ 2)⁻¹ : ℝ) * (I / 2))
    (b := -(((z.im ^ 2)⁻¹ : ℝ) * (I / 2))) fun v => by
      apply Complex.ext <;> simp <;> ring).2
  rw [h2, areaDensity]
  linear_combination (-((z.im ^ 2)⁻¹ : ℝ) : ℂ) * I_mul_I

/-- The area density is invariant. -/
theorem movedDensity_areaDensity (a : SL(2, ℝ)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ((‖deriv (moebius a) z‖ ^ 2 : ℝ) : ℂ) * areaDensity (moebius a z) = areaDensity z := by
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
    have := a.2
    rwa [Matrix.det_fin_two] at this
  have hne := normSq_pos.2 (denom_moebius_ne_zero a hz)
  have him : (moebius a z).im = z.im / normSq ((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) := by
    simp only [moebius, div_im]
    rw [← sub_div]
    congr 1
    simp
    linear_combination z.im * hdet
  rw [(hasDerivAt_moebius a hz).deriv, areaDensity, areaDensity, him, ← ofReal_mul, norm_inv,
    norm_pow, ← normSq_eq_norm_sq]
  congr 1
  have hz0 : z.im ≠ 0 := ne_of_gt hz
  field_simp

/-- The integral of `dx / y` along the geodesic between two points. -/
def geodesicArea (a z : ℂ) : ℝ :=
  2 * Real.arctan ((z.re - a.re) / (a.im + z.im))

/-- The invariant defect of `dx / y` against the geodesics from a point. -/
def areaDefect (a z v : ℂ) : ℝ :=
  (2 * I * v * (conj z - conj a) / ((z - conj z) * (z - conj a))).re

/-- Differences of images of two points. -/
theorem moebius_sub (a : SL(2, ℝ)) {z w : ℂ} (hz : (a 1 0 : ℂ) * z + (a 1 1 : ℂ) ≠ 0)
    (hw : (a 1 0 : ℂ) * w + (a 1 1 : ℂ) ≠ 0) :
    moebius a z - moebius a w =
      (z - w) / (((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) * ((a 1 0 : ℂ) * w + (a 1 1 : ℂ))) := by
  have hdet : (a 0 0 : ℂ) * (a 1 1 : ℂ) - (a 0 1 : ℂ) * (a 1 0 : ℂ) = 1 := by
    have := a.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [moebius, moebius, div_sub_div _ _ hz hw]
  congr 1
  linear_combination (z - w) * hdet

/-- The denominators at a conjugate point. -/
theorem denom_conj (a : SL(2, ℝ)) (z : ℂ) :
    (a 1 0 : ℂ) * conj z + (a 1 1 : ℂ) = conj ((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) := by
  simp

/-- The transformation commutes with conjugation. -/
theorem conj_moebius (a : SL(2, ℝ)) (z : ℂ) : conj (moebius a z) = moebius a (conj z) := by
  simp [moebius]

/-- The defect is invariant. -/
theorem areaDefect_moebius (m : SL(2, ℝ)) {a z : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet)
    (v : ℂ) :
    areaDefect (moebius m a) (moebius m z) (deriv (moebius m) z * v) = areaDefect a z v := by
  have hjz := denom_moebius_ne_zero m hz
  have hjzc : (m 1 0 : ℂ) * conj z + (m 1 1 : ℂ) ≠ 0 := by
    rw [denom_conj]; exact (map_ne_zero _).2 hjz
  have hjac : (m 1 0 : ℂ) * conj a + (m 1 1 : ℂ) ≠ 0 := by
    rw [denom_conj]; exact (map_ne_zero _).2 (denom_moebius_ne_zero m ha)
  have h1 : z - conj z ≠ 0 := fun e => by
    have := congrArg im e
    simp at this
    linarith [show 0 < z.im from hz]
  have h2 : z - conj a ≠ 0 := fun e => by
    have := congrArg im e
    simp at this
    linarith [show 0 < z.im from hz, show 0 < a.im from ha]
  rw [areaDefect, areaDefect, conj_moebius, conj_moebius, moebius_sub m hjz hjzc,
    moebius_sub m hjz hjac, moebius_sub m hjzc hjac, (hasDerivAt_moebius m hz).deriv]
  congr 1
  generalize (m 1 0 : ℂ) * z + (m 1 1 : ℂ) = p at *
  generalize (m 1 0 : ℂ) * conj z + (m 1 1 : ℂ) = q at *
  generalize (m 1 0 : ℂ) * conj a + (m 1 1 : ℂ) = r at *
  field_simp

/-- Along an edge the defect is the velocity of `dx / y` less that of the geodesic integral. -/
theorem hasDerivAt_geodesicArea {e e' : ℝ → ℂ} (he : IsEdge e e') {a : ℂ}
    (ha : a ∈ upperHalfPlaneSet)
    (t : ℝ) :
    HasDerivAt (fun t => geodesicArea a (e t))
      ((areaForm (e t) * e' t).re - areaDefect a (e t) (e' t)) t := by
  have hr : HasDerivAt (fun t => (e t).re) (e' t).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t (he.hasDerivAt t)
  have hi : HasDerivAt (fun t => (e t).im) (e' t).im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (he.hasDerivAt t)
  have hza : 0 < (e t).im := he.mem t
  have haa : 0 < a.im := ha
  have hY : a.im + (e t).im ≠ 0 := (add_pos haa hza).ne'
  refine ((((hr.sub_const a.re).div (hi.const_add a.im) hY).arctan).const_mul 2).congr_deriv ?_
  have h1 : e t - conj (e t) ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  have h2 : e t - conj a ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  have e1 : 2 * I * e' t * (conj (e t) - conj a) / ((e t - conj (e t)) * (e t - conj a)) =
      2 * I * e' t / (e t - conj (e t)) - 2 * I * e' t / (e t - conj a) := by
    field_simp
    ring
  have e2 : 2 * I * e' t / (e t - conj (e t)) = areaForm (e t) * e' t := by
    rw [sub_conj, areaForm]
    push_cast
    field_simp
  rw [areaDefect, e1, e2, sub_re, sub_sub_cancel]
  generalize he' : e' t = v
  generalize hz : e t = z at hza hY
  have e3 : (2 * I * v / (z - conj a)).re =
      2 * (v.re * (a.im + z.im) - (z.re - a.re) * v.im) /
        ((z.re - a.re) ^ 2 + (a.im + z.im) ^ 2) := by
    simp [div_re, normSq_apply]
    ring
  simp only [Pi.div_apply, hz, e3]
  generalize z.re - a.re = X
  generalize a.im + z.im = Y at hY
  field_simp
  ring

/-- Along an edge the integral of `dx / y` is that of the geodesic and the defect. -/
theorem re_edgeIntegral_areaForm {e e' : ℝ → ℂ} (he : IsEdge e e') :
    (edgeIntegral areaForm e e').re =
      geodesicArea (e 0) (e 1) + ∫ t in (0 : ℝ)..1, areaDefect (e 0) (e t) (e' t) := by
  have hc : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have hT : Continuous fun t => areaForm (e t) * e' t :=
    (contDiffOn_areaForm.continuousOn.comp_continuous hc he.mem).mul he.continuous_deriv
  have hG : Continuous fun t => areaDefect (e 0) (e t) (e' t) := by
    have := he.continuous_deriv
    refine continuous_re.comp (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    refine mul_ne_zero (fun h => ?_) fun h => ?_ <;>
    · have := congrArg im h
      simp at this
      linarith [show 0 < (e t).im from he.mem t, show 0 < (e 0).im from he.mem 0]
  have hTr : Continuous fun t => (areaForm (e t) * e' t).re := continuous_re.comp hT
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_geodesicArea he (he.mem 0) t) ((hTr.sub hG).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hTr.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)] at h
  have h0 : geodesicArea (e 0) (e 0) = 0 := by simp [geodesicArea]
  have hre : ∫ t in (0 : ℝ)..1, (areaForm (e t) * e' t).re = (edgeIntegral areaForm e e').re :=
    reCLM.intervalIntegral_comp_comm (hT.intervalIntegrable 0 1)
  linarith

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* SL(2, ℝ)}

/-- The corners are those of the geodesic polygon. -/
theorem coe_relatorVertex (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (j : ℕ) :
    ((relatorVertex h UpperHalfPlane.I j : UpperHalfPlane) : ℂ) = relatorCorner ι j := by
  have e : ι.comp (PresentedGroup.mk _) =
      (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.map.of]
      exact hι x
  rw [relatorVertex, relatorCorner, ← UpperHalfPlane.coe_I, moebius_coe]
  congr 2
  exact (congrArg (fun φ : FreeGroup _ →* _ => φ (FreeGroup.mk ((surfaceWord g).take j))) e).symm

/-- **The cones have the area of the geodesic polygon.** -/
theorem re_sum_coneIntegral_area (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    (∑ l, coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l) areaDensity).re =
      relatorArea h UpperHalfPlane.I := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hq : ContDiffOn ℝ 1 areaForm upperHalfPlaneSet := contDiffOn_areaForm.of_le (by simp)
  have hstokes : ∀ l, coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l) areaDensity =
      edgeIntegral areaForm (relatorEdge h ι l) (relatorEdgeDeriv h ι l) +
        (rayIntegral I areaForm (relatorCorner ι l) -
          rayIntegral I areaForm (relatorCorner ι (l + 1))) := fun l => by
    rw [add_sub, ← (relatorEdge_ends hι l).1, ← (relatorEdge_ends hι l).2,
      ← (isEdge_relatorEdge h ι l).cone_stokes hI hq, ← coneIntegral_const_mul]
    exact coneIntegral_congr fun z hz =>
      (dzbar_areaForm ((isEdge_relatorEdge h ι l).coneSet_subset hI hz)).symm
  simp only [hstokes, Finset.sum_add_distrib, sum_relatorCorner_sub, add_zero, re_sum]
  rw [relatorArea, Finset.sum_range]
  simp only [show ∀ i, geodesicAreaIntegral (relatorVertex h UpperHalfPlane.I i)
      (relatorVertex h UpperHalfPlane.I (i + 1)) =
      geodesicArea (relatorCorner ι i) (relatorCorner ι (i + 1)) from fun i => by
    rw [← coe_relatorVertex hι, ← coe_relatorVertex hι]; rfl]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← sum_letterSign_eq_zero fun x =>
    ∫ t in (0 : ℝ)..1, areaDefect I (basePath (moebius (markedGenerator h x) I) t)
      (basePathDeriv (moebius (markedGenerator h x) I) t)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hb := isEdge_basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I)
  have hf := re_edgeIntegral_areaForm (hb.moved (ι (letterShift g l)))
  obtain ⟨h0, h1⟩ := forwardEdge_ends hι l
  rw [forwardEdge] at h0 h1
  have hd : ∫ t in (0 : ℝ)..1, areaDefect
      (movedPath (ι (letterShift g l))
        (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I)) 0)
      (movedPath (ι (letterShift g l))
        (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I)) t)
      (movedPathDeriv (ι (letterShift g l))
        (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I))
        (basePathDeriv (moebius (markedGenerator h ((surfaceWord g).get l).1) I)) t) =
      ∫ t in (0 : ℝ)..1, areaDefect I
        (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) I) t)
        (basePathDeriv (moebius (markedGenerator h ((surfaceWord g).get l).1) I) t) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [movedPath, movedPathDeriv, basePath_zero]
      exact areaDefect_moebius _ hI (hb.mem t) _
  rw [hd, h0, h1] at hf
  rw [edgeIntegral_relatorEdge, forwardEdge, forwardEdgeDeriv]
  unfold letterSign
  revert hf
  cases ((surfaceWord g).get l).2 <;> intro hf
  · simp only [cond_false] at hf ⊢
    rw [neg_re, hf]
    simp only [geodesicArea]
    rw [← neg_sub (relatorCorner ι (↑l + 1)).re, neg_div, Real.arctan_neg,
      add_comm (relatorCorner ι (↑l + 1)).im]
    ring
  · simp only [cond_true] at hf ⊢
    rw [hf]
    ring

end LowDimensionalTopology.TwistedHodge
