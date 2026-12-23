import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Parallel copies and threading of a framed link

A band along a component of a framed link is an injectively immersed strip that leaves the component in the
direction of the framing; bands of different components are disjoint. Parallel copies of a
component are longitudes of its band, each framed along it. Threading a polynomial along the link
expands it in every component, the power `Xⁱ` standing for `i` parallel copies of the component.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `e : ℝ × ℝ → M` is a band of half-width `δ`: it is smooth, has period one in the first
variable and, on the closed strip where the second variable is at most `δ` in absolute value, it is
an immersion, injective modulo the period. In a Hausdorff manifold such a band is an embedding of
a compact annulus. -/
structure IsSmoothBand (I : ModelWithCorners ℝ E H) (e : ℝ × ℝ → M) (δ : ℝ) : Prop where
  width_pos : 0 < δ
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e
  periodic : ∀ s, Function.Periodic (fun t => e (t, s)) 1
  injective : ∀ t t' s s', |s| ≤ δ → |s'| ≤ δ → e (t, s) = e (t', s') →
    s = s' ∧ ∃ k : ℤ, t' = t + k
  immersion : ∀ t s, |s| ≤ δ → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s))

end Port

end
