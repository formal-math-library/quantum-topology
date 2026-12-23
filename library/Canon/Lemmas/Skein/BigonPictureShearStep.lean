/-
One shear of an exact picture in a picture chart, and exact pictures which agree off a square.
-/
import Canon.Lemmas.Skein.BigonPictureScale
import Canon.Lemmas.Skein.BigonPictureShear
import Canon.Lemmas.Skein.BigonPictureCarry

/-!
# One shear of an exact picture

The two halves of a change of an exact picture in a picture chart of the box
(`Skein.Bigon.IsExactPictureOn`), in the form in which the changes of scale use them.

* `Skein.Bigon.IsExactPictureOn.exists_chartShear`: a framed tangle which is exactly the picture
  `P` over the square of a chart is fixed-end isotopic to one which is exactly the image of `P`
  under a shear of the chart, and is the same framed set off the column over the square.
* `Skein.Bigon.IsExactPictureOn.eqOff`: two framed tangles which are exact pictures over the
  square of half side `5/2`, and the same framed set off the column over it, are the same framed
  set off the column over a smaller square off which their pictures agree.
* `Skein.Bigon.EqOff.trans`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Bigon

variable {f g : ℝ → ℝ} {Z₀ κ : ℝ}

/-- Being the same framed set off a set is transitive. -/
theorem EqOff.trans {a c a' c' a'' c'' : ℕ} {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {B'' : FramedTangleB a'' c''} {K : Set (ℝ × ℝ × ℝ)} (h : EqOff B B' K)
    (h' : EqOff B' B'' K) : EqOff B B'' K :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun x hx => (h.2.2 x hx).trans (h'.2.2 x hx)⟩

/-- **One chart shear of an exact picture.**  A framed tangle `B` of the box of a picture chart
which is exactly the picture `P` over the square of the chart is fixed-end isotopic to one which
is exactly the image of `P` under a shear `q ↦ q + V q • e` of the chart, and which is `B` off
the column over the square: `V` is smooth, zero outside a box `|ξ|, |ζ| ≤ 5/2`, `|θ| ≤ Θ` of the
chart, with `∂V/∂e > -1`, and does not depend on the depth near the points of `P`. -/
theorem IsExactPictureOn.exists_chartShear {w h : ℝ} (hc : IsPictureChart w h f g Z₀ κ)
    {a c : ℕ} {B : FramedTangleB a c} (hw : B.width = w) (hh : B.height = h) {l : ℝ}
    {P : Set (ℝ × ℝ × ℝ)} (hP : IsExactPictureOn f g Z₀ κ l P B) {V : ℝ × ℝ × ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) {Θ : ℝ}
    (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    {e : ℝ × ℝ × ℝ} (he : e = (1, 0, 0) ∨ e = (0, 1, 0) ∨ e = (0, 0, 1))
    (hmono : ∀ q, -1 < fderiv ℝ V q e)
    (hflat : ∀ x ∈ P, |x.1| ≤ 5 / 2 → |x.2.2| ≤ 5 / 2 → fderiv ℝ V x (0, 1, 0) = 0) :
    ∃ B' : FramedTangleB a c, B.FixedEndIsotopic B' ∧
      IsExactPictureOn f g Z₀ κ l ((fun q => q + V q • e) '' P) B' ∧
      EqOff B B' (pictureColumn f Z₀ κ (5 / 2)) := by
  obtain ⟨Ψ, hΨ, hΨc, hΨid, hmove⟩ := exists_isMoveOf_chartShear hc hV hsupp hmono
  obtain ⟨B', hiso, hB'⟩ := hmove a c B hw hh
  exact ⟨B', hiso, hP.chartShear hc hV hsupp he hmono hΨ hΨc hΨid hB' hflat,
    hiso.toTangleB.width_eq, hiso.toTangleB.height_eq, fun x hx =>
      (mem_framing_chartShear_iff hc hV hsupp he hmono hΨ hΨc hΨid hB' hx).symm⟩

/-- **Exact pictures which agree off a smaller square.**  Two framed tangles which are exactly
the pictures `P` and `P'` over the square of half side `5/2` of a chart, and the same framed set
off the column over this square, are the same framed set off the column over the square of half
side `r` if `P` and `P'` have the same points off that square. -/
theorem IsExactPictureOn.eqOff {a c a' c' : ℕ} {B : FramedTangleB a c}
    {B' : FramedTangleB a' c'} {l : ℝ} {P P' : Set (ℝ × ℝ × ℝ)}
    (hP : IsExactPictureOn f g Z₀ κ l P B) (hP' : IsExactPictureOn f g Z₀ κ l P' B')
    (hoff : EqOff B B' (pictureColumn f Z₀ κ (5 / 2))) {r : ℝ}
    (hPP' : ∀ y : ℝ × ℝ × ℝ, ¬ (|y.1| ≤ r ∧ |y.2.2| ≤ r) → (y ∈ P ↔ y ∈ P')) :
    EqOff B B' (pictureColumn f Z₀ κ r) := by
  refine ⟨hoff.1, hoff.2.1, fun x hx => ?_⟩
  by_cases hcol : x.1 ∈ pictureColumn f Z₀ κ (5 / 2)
  · rw [hP x hcol, hP' x hcol]
    have key : ∀ y : ℝ × ℝ × ℝ, x = (pictureChart f g Z₀ κ y,
        ((0 : ℝ), l * deriv g y.2.1, (0 : ℝ))) → (y ∈ P ↔ y ∈ P') := fun y hy =>
      hPP' y fun hy' => hx (by rw [hy]; exact pictureChart_mem_pictureColumn hy'.1 hy'.2)
    constructor
    · rintro ⟨y, hy, h1, h2, h3⟩
      exact ⟨y, (key y h3).1 hy, h1, h2, h3⟩
    · rintro ⟨y, hy, h1, h2, h3⟩
      exact ⟨y, (key y h3).2 hy, h1, h2, h3⟩
  · exact hoff.2.2 x hcol

end Skein.Bigon
