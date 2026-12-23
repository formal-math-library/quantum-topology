import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window

/-!
# Sheets that are radial in a window

In a window the sheet of a piece is radial when, in a product of the tube that holds the filled
sutures and the rim circles parallel to them, height, sign and sheet are functions of the point of
the normal disc and the sheet is constant along rays. Radial rim circles are kept by the steps
that move a piece off a bad position in the levels, and give the child its product in the window.

Original definition: the data carried along one step of a genus bound argument.

## Main definitions

* `Canon.Sutured.IsRadialIn`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

/-- The sheet is radial in a product of the window: on the tube over `V` height, sign and sheet
are functions `H`, `S`, `F` of the point of the normal disc, `F` constant along rays, `H` rising
outwards, the rays to `V` leave `V` outside the piece only, and the filled sutures and the
circles parallel to them lie there; on the edge the sign at the filled sutures and the sheet at the
circles turn one way about the knot; each of these circles is joined within the product to a
filled suture. -/
def IsRadialIn {K : Knot} (W : Window K) (P : Piece SphereThree) (φ : SphereThree → ℂ) : Prop :=
  ∃ (points : Finset ℂ) (V : Set ℂ) (H S : ℂ → ℝ) (F : ℂ → ℂ), IsOpen V ∧ V ⊆ W.tips ∧
    (points : Set ℂ) ⊆ V ∧ P.filled = W.tube '' (univ ×ˢ (points : Set ℂ)) ∧
    (∀ θ, ∀ w ∈ V, P.height (W.tube (θ, w)) = H w ∧ P.sign (W.tube (θ, w)) = S w ∧
      φ (W.tube (θ, w)) = F w) ∧
    (∀ w ∈ V, 0 < fderiv ℝ H w w ∧ fderiv ℝ F w w = 0) ∧
    (∀ θ, ∀ w ∈ V, ∀ s ∈ Ico (0 : ℝ) 1, W.tube (θ, s • w) ∉ P.side ∨
      s • w ∈ V ∧ F (s • w) = F w ∧ H (s • w) < H w) ∧
    (∃ e : ℝ, (∀ w ∈ points, 0 < e * (fderiv ℝ H w w * fderiv ℝ S w (Complex.I * w) -
        fderiv ℝ H w (Complex.I * w) * fderiv ℝ S w w)) ∧
      ∀ w ∈ V, H w = 0 → F w = 1 → 0 < e * (fderiv ℝ F w (Complex.I * w)).im) ∧
    ∀ y, P.IsParallelToFilled φ y → ∃ (θ : Circle) (g : ℝ → ℂ), ContinuousOn g (Icc 0 1) ∧
      InjOn g (Icc 0 1) ∧ y = W.tube (θ, g 0) ∧ g 1 ∈ points ∧
      ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ V ∧ H (g t) = 0 ∧ S (g t) ≠ 0

end Canon.Sutured

end
