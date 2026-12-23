/-
The `B`-smoothing of a crossing at every scale, in a picture chart of the box.
-/
import Canon.Lemmas.Skein.BigonPictureScaleTurn
import Canon.Lemmas.Skein.BigonPictureShearStep
import Canon.Lemmas.Skein.BigonStrip.StdCores

/-!
# The `B`-smoothing at every scale

A framed tangle of the box which is exactly the standard `B`-smoothing of a crossing over the
square of a picture chart is fixed-end isotopic to one which is the `B`-smoothing with a round
profile at any scale `u ≤ 1`, with a depth, and which is the crossing off the column over the
square of half side `2 u` (`Skein.Bigon.exists_turn_scale`).  Two shears of the chart: the
scaling `Skein.Bigon.turnScale` of the coordinate `ζ` along the box, then the shear
`Skein.Bigon.depthField` of the depth.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein.Bigon

/-- **The `B`-smoothing at every scale, in the box.**  The framed tangle which is exactly the
standard `B`-smoothing at the scale `1` over the square of a chart is fixed-end isotopic to one
which is the `B`-smoothing with a round profile at the scale `u` and a depth, and which is the
crossing `Bp` off the column over the square of half side `2 u`. -/
theorem exists_turn_scale {f g : ℝ → ℝ} {Z₀ κ : ℝ} {ap cp aB cB : ℕ}
    {Bp : FramedTangleB ap cp} {BB : FramedTangleB aB cB}
    (hc : IsPictureChart Bp.width Bp.height f g Z₀ κ) {m : ℝ → ℝ} (hm : IsRoundAbs m) {l : ℝ}
    (hl : 0 < l) (hp : IsExactPictureOn f g Z₀ κ l crossCore Bp)
    (hB : IsExactPictureOn f g Z₀ κ l (turnCore smoothAbs 1 fun _ => 0) BB)
    (hoff : EqOff Bp BB (pictureColumn f Z₀ κ 2)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ BB' : FramedTangleB aB cB, BB.FixedEndIsotopic BB' ∧
      (∃ d, IsPictureOn f g Z₀ κ (5 / 2) (turnCore m u d) BB') ∧
      EqOff Bp BB' (pictureColumn f Z₀ κ (2 * u)) := by
  obtain ⟨B₁, hiso₁, hex₁, hoff₁⟩ := hB.exists_chartShear hc hoff.1.symm hoff.2.1.symm
    (contDiff_turnScale hm) (turnScale_support hm hu) (Or.inr (Or.inr rfl))
    (fderiv_turnScale_gt hm hu) fun x hx _ _ => fderiv_turnScale_depth hm hx.2
  rw [image_turnScale hm hu] at hex₁
  obtain ⟨B₂, hiso₂, hex₂, hoff₂⟩ := hex₁.exists_chartShear hc (hoff₁.1.symm.trans hoff.1.symm)
    (hoff₁.2.1.symm.trans hoff.2.1.symm) (contDiff_depthField u) depthField_support
    (Or.inr (Or.inl rfl)) (fderiv_depthField_gt u) fun x hx _ _ => fderiv_depthField_depth u hx.2
  rw [image_depthField_turnCore] at hex₂
  exact ⟨B₂, hiso₁.trans hiso₂, ⟨scaleDepth u, hex₂.isPictureOn hl hc.2.2.2.1⟩,
    hp.eqOff hex₂ (((hoff.mono (pictureColumn_subset (by norm_num))).trans hoff₁).trans hoff₂)
      fun y hy => crossCore_iff_turnCore hm hu.1 hy⟩

end Skein.Bigon
