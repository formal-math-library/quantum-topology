/-
The coordinate of the strip at a puncture, moved by a translation of the half plane.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Ends

/-!
# Moved coordinates at a puncture

At a puncture `(0, c)` the strip has the coordinate `q` of `puncturePoint c q`.  A vertex of a
rectangle has a family of charts, which differ by the translations of the half plane.  The
translation by `δ` is in the coordinate `q` a map that differs from the identity by a term which
decays with all derivatives.

## Main definitions

* `Links5.movedCoordinate`: the translation in the coordinate of the strip.

## Main results

* `Links5.halfPlanePoint_movedCoordinate`, `Links5.movedCoordinate_mem_strip`: its values.
* `Links5.vertexChart_movedCoordinate`: the charts of the vertex.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology

noncomputable section

namespace Links5

variable {δ : ℝ} {q : ℝ × ℝ}

/-- The point whose point in the half plane is the one of `q` moved by `δ`. -/
def movedCoordinate (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  q + equivRealProdCLM (log (1 + δ * (halfPlanePoint q)⁻¹) / (I * π))

/-- A small multiple of the inverse of the half plane point. -/
theorem exists_norm_mul_inv_halfPlanePoint_le (δ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ q : ℝ × ℝ, q.2 ≤ -T → ‖δ * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2 := by
  refine ⟨2 * |δ| + 1, by positivity, fun q hq => ?_⟩
  rw [norm_mul, norm_inv, norm_halfPlanePoint, ← Real.exp_neg, neg_neg, norm_real,
    Real.norm_eq_abs]
  have h1 : 2 * |δ| ≤ Real.exp (-(π * q.2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [Real.two_le_pi, abs_nonneg δ]
  have h2 : Real.exp (-(π * q.2)) * Real.exp (π * q.2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (π * q.2)]

/-- The half plane point of the moved coordinate. -/
theorem halfPlanePoint_movedCoordinate (h : 1 + δ * (halfPlanePoint q)⁻¹ ≠ 0) :
    halfPlanePoint (movedCoordinate δ q) = halfPlanePoint q + δ := by
  have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  rw [movedCoordinate, halfPlanePoint_add_log q h]
  field_simp

/-- Late at the puncture the moved coordinate keeps the edges. -/
theorem fst_movedCoordinate_edge (hq : q.1 = 0 ∨ q.1 = 1) (h : ‖δ * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2) :
    (movedCoordinate δ q).1 = q.1 := by
  have him : (halfPlanePoint q).im = 0 := by
    rw [FarFloer.ContactIndependence.halfPlanePoint_re_im, im_ofReal_mul, exp_ofReal_mul_I_im]
    rcases hq with e | e <;> simp [e]
  have hw : δ * (halfPlanePoint q)⁻¹ = ((δ * (halfPlanePoint q).re⁻¹ : ℝ) : ℂ) := by
    rw [show halfPlanePoint q = ((halfPlanePoint q).re : ℂ) from ext rfl him]
    push_cast
    simp
  have e : (equivRealProdCLM (log (1 + δ * (halfPlanePoint q)⁻¹) / (I * π))).1 =
      arg (1 + δ * (halfPlanePoint q)⁻¹) / π := FarFloer.Signs.fst_equivRealProd_log _
  rw [movedCoordinate, Prod.fst_add, e, hw, ← ofReal_one, ← ofReal_add, arg_ofReal_of_nonneg,
    zero_div, add_zero]
  rw [hw, norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.1 h).1]

/-- Late at the puncture the moved coordinate is in the strip. -/
theorem movedCoordinate_mem_strip (hq : q ∈ strip) (h : ‖δ * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2) :
    movedCoordinate δ q ∈ strip := by
  obtain ⟨hne, h1, -⟩ := re_im_log_one_add h
  have him : 0 ≤ (halfPlanePoint (movedCoordinate δ q)).im := by
    rw [halfPlanePoint_movedCoordinate hne]
    simpa using halfPlanePoint_im_nonneg hq
  have hs : (movedCoordinate δ q).1 = q.1 +
      (equivRealProdCLM (log (1 + δ * (halfPlanePoint q)⁻¹) / (I * π))).1 := rfl
  rw [halfPlanePoint_re_im, im_ofReal_mul, exp_ofReal_mul_I_im] at him
  set s := (movedCoordinate δ q).1
  have hsin := nonneg_of_mul_nonneg_right him (Real.exp_pos _)
  have hlo : -(1 / 2) ≤ s := by linarith [(abs_le.1 h1).1, hq.1.1]
  have hhi : s ≤ 3 / 2 := by linarith [(abs_le.1 h1).2, hq.1.2]
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · by_contra hc
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).not_ge hsin
  · by_contra hc
    have := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < π * s - π by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at this
    linarith

/-- The moved coordinate differs from the coordinate by a term that decays with all derivatives. -/
theorem endLimit_movedCoordinate_sub (δ : ℝ) :
    EndLimit (fun q => movedCoordinate δ q - q) (fun _ => 0) (-1) := by
  simpa [movedCoordinate] using endLimit_log_one_add endLimit_inv_halfPlanePoint δ

/-- **The charts of a vertex** at the coordinate of the strip. -/
theorem vertexChart_movedCoordinate (c : ℝ) (hq : q ∈ strip) (h0 : q.2 < 0)
    (h : ‖δ * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2) :
    vertexChart c δ (equivRealProdCLM.symm (movedCoordinate δ q)) =
      stripMap (equivRealProdCLM.symm (puncturePoint c q)) := by
  have hz : (equivRealProdCLM.symm (puncturePoint c q)).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply, puncturePoint] using
      (moveTime_mem_strip (τ := -c).2 (cornerPoint_mem hq h0).1.1).1
  have hE : cornerExp c (equivRealProdCLM.symm (puncturePoint c q)) =
      (halfPlanePoint q - 1) / (halfPlanePoint q + 1) := by
    rw [← halfPlanePoint_cornerPoint h0, ← cornerExp_zero, cornerExp, cornerExp]
    simp [puncturePoint, Punctured.moveTime, equivRealProdCLM_symm_apply]
    ring_nf
  have h1 := add_one_ne_zero h0
  have hne : cornerExp c (equivRealProdCLM.symm (puncturePoint c q)) ≠ 1 := fun e => by
    rw [hE, div_eq_one_iff_eq h1] at e
    exact two_ne_zero (α := ℂ) (by linear_combination -e)
  refine eq_vertexChart (norm_stripMap_le hz.1 hz.2) (fun e => hne ?_) ?_
  · have e' := congrArg stripInv e
    simp only [heightPoint] at e'
    rw [stripInv_stripMap hz, stripInv_stripMap (by simp)] at e'
    rw [cornerExp, e', sub_self, mul_zero, Complex.exp_zero]
  · rw [halfPlanePoint_cornerExp c hz hne, hE]
    have h2 : cexp (π * I * equivRealProdCLM.symm (movedCoordinate δ q)) =
        halfPlanePoint q + δ := by
      rw [← halfPlanePoint_movedCoordinate (re_im_log_one_add h).1, ← cornerExp_zero, cornerExp,
        ofReal_zero, zero_mul, sub_zero]
    rw [h2]
    field_simp
    ring

end Links5

end
