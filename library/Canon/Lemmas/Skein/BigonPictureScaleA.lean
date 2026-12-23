/-
The `A`-smoothing of a crossing in a picture of the box, at every scale.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Skein.BigonPictureScale
import Canon.Lemmas.Skein.BigonPictureScaleThrough
import Canon.Lemmas.Skein.BigonPictureShear
import Canon.Lemmas.Skein.BigonStrip.StdCores
import Canon.Lemmas.Tangle.EndInvariants

/-!
# The `A`-smoothing of a crossing in the box, at every scale

A framed tangle of the box which is exactly the standard `A`-smoothing of a crossing over the
square of a chart is fixed-end isotopic to one which is the `A`-smoothing with a round profile at
any scale `u ≤ 1`, and which still agrees with the crossing off the column over the square of
half side `2 u`.  The isotopy is made of two shears in the coordinates of the chart: one across
the box, which changes the profile and the scale (`Skein.Bigon.throughScale`), and one along the
depth (`Skein.Bigon.depthField`), which lifts the two strands to the heights of the crossing.

## Main results

* `Skein.Bigon.exists_through_scale`: the `A`-smoothing at the scale `u`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

/-- **The `A`-smoothing at a scale.**  The framed tangle which is exactly the standard
`A`-smoothing at the scale `1` over the square of a chart is fixed-end isotopic to one which is
the `A`-smoothing with a round profile at the scale `u` and a depth, and which is the crossing
`Bp` off the column over the square of half side `2 u`. -/
theorem exists_through_scale {f g : ℝ → ℝ} {Z₀ κ : ℝ} {ap cp aA cA : ℕ}
    {Bp : FramedTangleB ap cp} {BA : FramedTangleB aA cA}
    (hc : IsPictureChart Bp.width Bp.height f g Z₀ κ) {m : ℝ → ℝ} (hm : IsRoundAbs m) {l : ℝ}
    (hl : 0 < l) (hp : IsExactPictureOn f g Z₀ κ l crossCore Bp)
    (hA : IsExactPictureOn f g Z₀ κ l (throughCore smoothAbs 1 fun _ => 0) BA)
    (hoff : EqOff Bp BA (pictureColumn f Z₀ κ 2)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ BA' : FramedTangleB aA cA, BA.FixedEndIsotopic BA' ∧
      (∃ d, IsPictureOn f g Z₀ κ (5 / 2) (throughCore m u d) BA') ∧
      EqOff Bp BA' (pictureColumn f Z₀ κ (2 * u)) := by
  obtain ⟨hw, hh, hoff'⟩ := hoff
  -- the scale: a shear across the box
  obtain ⟨Ψ₁, hΨ₁, hΨ₁c, hΨ₁id, hmove₁⟩ := exists_isMoveOf_chartShear hc
    (contDiff_throughScale u hm) (throughScale_support hm hu) (fderiv_throughScale_gt hm hu)
  obtain ⟨B₁, hiso₁, hfr₁⟩ := hmove₁ aA cA BA hw.symm hh.symm
  have hpic₁ : IsExactPictureOn f g Z₀ κ l (throughCore m u fun _ => 0) B₁ := by
    have h := IsExactPictureOn.chartShear hc (contDiff_throughScale u hm)
      (throughScale_support hm hu) (Or.inl rfl) (fderiv_throughScale_gt hm hu) hΨ₁ hΨ₁c hΨ₁id
      hfr₁ hA fun x hx _ _ => fderiv_throughScale_depth u hm hx.2
    rwa [image_throughScale hm hu] at h
  -- the depth: a shear along the depth of the box
  obtain ⟨Ψ₂, hΨ₂, hΨ₂c, hΨ₂id, hmove₂⟩ := exists_isMoveOf_chartShear hc
    (contDiff_depthField u) depthField_support (fderiv_depthField_gt u)
  have hw₁ : BA.width = B₁.width := hiso₁.toTangleB.width_eq
  have hh₁ : BA.height = B₁.height := hiso₁.toTangleB.height_eq
  obtain ⟨B₂, hiso₂, hfr₂⟩ := hmove₂ aA cA B₁ (hw₁.symm.trans hw.symm) (hh₁.symm.trans hh.symm)
  have hpic₂ : IsExactPictureOn f g Z₀ κ l (throughCore m u (scaleDepth u)) B₂ := by
    have h := IsExactPictureOn.chartShear hc (contDiff_depthField u) depthField_support
      (Or.inr (Or.inl rfl)) (fderiv_depthField_gt u) hΨ₂ hΨ₂c hΨ₂id hfr₂ hpic₁
      fun x hx _ _ => fderiv_depthField_depth u hx.2
    rwa [image_depthField_throughCore u m] at h
  refine ⟨B₂, hiso₁.trans hiso₂, ⟨scaleDepth u, hpic₂.isPictureOn hl hc.2.2.2.1⟩,
    hw.trans (hw₁.trans hiso₂.toTangleB.width_eq), hh.trans (hh₁.trans hiso₂.toTangleB.height_eq),
    fun x hx => ?_⟩
  by_cases hcol : x.1 ∈ pictureColumn f Z₀ κ (5 / 2)
  · -- in the column both are exact pictures, which agree off the small square
    rw [hp x hcol, hpic₂ x hcol]
    have key : ∀ y : ℝ × ℝ × ℝ, x = (pictureChart f g Z₀ κ y,
        ((0 : ℝ), l * deriv g y.2.1, (0 : ℝ))) →
        (y ∈ crossCore ↔ y ∈ throughCore m u (scaleDepth u)) := fun y hy =>
      crossCore_iff_throughCore hm hu.1 fun h =>
        hx (hy ▸ pictureChart_mem_pictureColumn h.1 h.2)
    constructor
    · rintro ⟨y, hy, hy1, hy2, hxy⟩
      exact ⟨y, (key y hxy).mp hy, hy1, hy2, hxy⟩
    · rintro ⟨y, hy, hy1, hy2, hxy⟩
      exact ⟨y, (key y hxy).mpr hy, hy1, hy2, hxy⟩
  · -- off the column the two shears change nothing
    rw [mem_framing_chartShear_iff hc (contDiff_depthField u) depthField_support
        (Or.inr (Or.inl rfl)) (fderiv_depthField_gt u) hΨ₂ hΨ₂c hΨ₂id hfr₂ hcol,
      mem_framing_chartShear_iff hc (contDiff_throughScale u hm) (throughScale_support hm hu)
        (Or.inl rfl) (fderiv_throughScale_gt hm hu) hΨ₁ hΨ₁c hΨ₁id hfr₁ hcol]
    exact hoff' x fun h => hcol (pictureColumn_subset (by norm_num) h)

end Skein.Bigon
