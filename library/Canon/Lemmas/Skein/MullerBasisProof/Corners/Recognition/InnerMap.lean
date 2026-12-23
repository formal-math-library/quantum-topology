/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Cusp

/-!
# The points near a cusp on the boundary as a small half-disc

In the small half-disc of radius `r` around a cusp on the boundary, scaled to the radius `1 / 8`,
the circle is the half-circle of radius `r`, the inside is the set of the points nearer than `r`
to the cusp, and the two radii on the axis lie on the two boundary sides at the cusp.

## Main definitions and statements

* `Surface.IdealRealization.innerMap`: the small half-disc.
* `Surface.IdealRealization.deepSet_eq_image`, `Surface.IdealRealization.innerMap_axis`,
  `Surface.IdealRealization.innerMap_circle`: its inside, its radii and its circle.
* `Surface.IdealRealization.disjoint_image_innerMap`: a connected set which leaves the small
  half-disc and avoids its circle does not meet it.
-/

open scoped Manifold Topology
open Set Metric Complex Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The small half-disc of radius `1 / 8` over the points at a distance up to `r` from the
cusp of `ψ`. -/
def innerMap (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c r : ℝ) (z : ℂ) :
    IdealRealization side :=
  ψ (squeezeInv c (((8 * r : ℝ) : ℂ) * z))

/-- The circle of the small half-disc is the half-circle of radius `r`. -/
theorem innerMap_circle (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c r θ : ℝ) :
    innerMap ψ c r ((1 / 8 : ℝ) * exp (θ * I)) = cuspArc ψ c r (2 / Real.pi * θ) := by
  have hpi := Real.pi_ne_zero
  rw [innerMap, cuspArc, ← mul_assoc, ← ofReal_mul, show 8 * r * (1 / 8) = r by ring,
    show Real.pi / 2 * (2 / Real.pi * θ) = θ by field_simp]

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)] {c r : ℝ}
  {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}
  (h : IsBoundaryFan hs.out c₀ n a k) (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c)
  (hr : 0 < r) (hr' : r ≤ c / 2)

include hr hr' in
omit [Finite F] [Nonempty F] hs in
private theorem scaled {z : ℂ} (hz : z ∈ innerPiece) :
    0 ≤ (((8 * r : ℝ) : ℂ) * z).re ∧ ‖((8 * r : ℝ) : ℂ) * z‖ = 8 * r * ‖z‖ ∧
      ‖((8 * r : ℝ) : ℂ) * z‖ ≤ c / 2 ∧ ((8 * r : ℝ) : ℂ) * z ≠ 0 := by
  have hn : ‖((8 * r : ℝ) : ℂ) * z‖ = 8 * r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, hn, ?_, mul_ne_zero (ofReal_ne_zero.2 (by linarith)) hz.1⟩
  · rw [re_ofReal_mul]
    exact mul_nonneg (by linarith) hz.2.1
  · rw [hn]
    nlinarith [hz.2.2]

include h hψ hc hr hr' in
/-- The points nearer than `r` to the cusp are the inside of the small half-disc. -/
theorem deepSet_eq_image :
    deepSet (a 0) (k 0) r = innerMap ψ c r '' (innerPiece ∩ {z | ‖z‖ < 1 / 8}) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hd, hlt⟩
    set w := bCuspMapC hs.out x - bCuspCentre hs.out (Sum.inl (a 0), k 0) with hw
    have h0 : 0 ≤ w.re := by
      rw [hw, sub_re, re_bCuspCentre_of_isMixed hs.out (isMixed_of_isBoundarySide hs.out h.first),
        sub_zero]
      exact re_bCuspMapC_nonneg hs.out hd
    have hne : w ≠ 0 := by
      intro h0'
      have := norm_bCuspMapC_sub_eq hs.out hd (c := (Sum.inl (a 0), k 0))
        (by rw [← hw, h0', norm_zero]; exact one_pos)
      rw [← hw, h0', norm_zero] at this
      exact (cuspRadius_pos x).ne this
    have h8 : (0 : ℝ) < (8 * r)⁻¹ := by positivity
    have hn : ‖(((8 * r)⁻¹ : ℝ) : ℂ) * w‖ < 1 / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h8.le, inv_mul_eq_div,
        div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨(((8 * r)⁻¹ : ℝ) : ℂ) * w, ⟨⟨mul_ne_zero (ofReal_ne_zero.2 h8.ne') hne,
      by rw [re_ofReal_mul]; exact mul_nonneg h8.le h0, hn.le⟩, hn⟩, ?_⟩
    rw [innerMap, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]
    exact (eq_squeezeInv hψ hc hd (by rw [hw]; ring) h0 (hlt.le.trans hr') hne).symm
  · rintro _ ⟨z, ⟨hz, hlt⟩, rfl⟩
    obtain ⟨h0, hn, hle, hne⟩ := scaled hr hr' hz
    obtain ⟨hd, he⟩ := chart_squeezeInv hψ hc h0 hle hne
    refine ⟨hd, ?_⟩
    show ‖bCuspMapC hs.out (ψ _) - _‖ < r
    rw [he, add_sub_cancel_left, hn]
    have : ‖z‖ < 1 / 8 := hlt
    nlinarith

omit [Finite F] [Nonempty F] hs in
private theorem axis_eq {u : ℝ} {z : ℂ} (h0 : z.re = 0) (hu : 8 * r * z.im = u) :
    ((8 * r : ℝ) : ℂ) * z = (u : ℂ) * I := by
  apply Complex.ext
  · rw [re_ofReal_mul, re_ofReal_mul, h0, I_re, mul_zero, mul_zero]
  · rw [im_ofReal_mul, im_ofReal_mul, I_im, mul_one, hu]

include h hψ hc hr hr' in
/-- The two radii of the small half-disc on the axis lie on the two sides at the cusp. -/
theorem innerMap_axis (hc' : c ≤ 1 / 16) {z : ℂ} (hz : z ∈ innerPiece) (h0 : z.re = 0) :
    ∃ u ∈ Ioc (0 : ℝ) r, u = 8 * r * ‖z‖ ∧ (innerMap ψ c r z = sidePt side (a 0) (k 0) u ∨
      innerMap ψ c r z = sidePt side (a (n - 1)) (k (n - 1) + 2) (1 - u)) := by
  have hn : ‖z‖ = |z.im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h0]
    simp [Real.sqrt_sq_eq_abs]
  have hu0 : 0 < 8 * r * ‖z‖ := mul_pos (by linarith) (norm_pos_iff.2 hz.1)
  have hu1 : 8 * r * ‖z‖ ≤ r := by nlinarith [hz.2.2]
  refine ⟨_, ⟨hu0, hu1⟩, rfl, ?_⟩
  obtain ⟨e₀, e₁⟩ := cuspArc_ends hc hc' h hψ hu0 (hu1.trans hr')
  rcases abs_choice z.im with e | e
  · refine Or.inr ?_
    rw [← e₁, innerMap, cuspArc, axis_eq h0 (u := 8 * r * ‖z‖) (by rw [hn, e]), mul_one,
      ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  · refine Or.inl ?_
    rw [← e₀, innerMap, cuspArc, axis_eq h0 (u := -(8 * r * ‖z‖)) (by rw [hn, e]; ring),
      mul_neg, mul_one, ofReal_neg, ofReal_neg, ofReal_div, ofReal_ofNat, ← neg_div,
      exp_neg_pi_div_two_mul_I, mul_neg, neg_mul]

include h hψ hc hr hr' in
/-- A connected set which leaves the small half-disc and avoids its circle does not meet it. -/
theorem disjoint_image_innerMap (hc' : c ≤ 1 / 16) {N : Set (IdealRealization side)}
    (hN : IsPreconnected N) {x : IdealRealization side} (hx : x ∈ closure N)
    (hx' : x ∉ innerMap ψ c r '' innerPiece)
    (hcirc : ∀ z ∈ innerPiece, ‖z‖ = 1 / 8 → innerMap ψ c r z ∉ N) :
    Disjoint N (innerMap ψ c r '' innerPiece) := by
  have hcl : IsClosed (innerMap ψ c r '' innerPiece) := by
    have := (innerMap_spec hψ h.first hc hc' hr hr').1.isClosed_range
    rwa [range_domRestrict] at this
  have hopen : IsOpen (deepSet (side := side) (a 0) (k 0) r) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    exact Filter.inter_mem (isOpen_cuspDomain.mem_nhds hy.1)
      (((continuousAt_bCuspMapC hy.1).sub continuousAt_const).norm.preimage_mem_nhds
        (Iio_mem_nhds hy.2))
  have hsub : N ⊆ (innerMap ψ c r '' innerPiece)ᶜ ∪ deepSet (a 0) (k 0) r := by
    intro y hy
    by_cases hi : y ∈ innerMap ψ c r '' innerPiece
    · obtain ⟨z, hz, rfl⟩ := hi
      refine Or.inr ?_
      rw [deepSet_eq_image h hψ hc hr hr']
      exact mem_image_of_mem _ ⟨hz, lt_of_le_of_ne hz.2.2 fun e => hcirc z hz e hy⟩
    · exact Or.inl hi
  have hdisj : Disjoint (innerMap ψ c r '' innerPiece)ᶜ (deepSet (a 0) (k 0) r) := by
    rw [deepSet_eq_image h hψ hc hr hr']
    exact disjoint_compl_left.mono_right (image_mono inter_subset_left)
  have hne : (N ∩ (innerMap ψ c r '' innerPiece)ᶜ).Nonempty := by
    rw [inter_comm]
    exact _root_.mem_closure_iff.1 hx _ hcl.isOpen_compl hx'
  exact disjoint_left.2 fun y hy =>
    hN.subset_left_of_subset_union hcl.isOpen_compl hopen hdisj hsub hne hy

end Surface.IdealRealization
