import Canon.Other.Proofs.Knot.Surface.BandLink
import Canon.Other.Proofs.Knot.Surface.MarkedDiagram
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Manifold.LinearOrientation

/-!
# The band link drawn by a marked diagram

In an oriented interval bundle over the surface a marked diagram draws a link: the components lie
over their curves, and at a crossing the marked corners and the orientation of the bundle decide
which branch is higher. The bands are the blackboard ones.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- The link of bands `L` is the one that the marked diagram `D` draws in the oriented interval
bundle `p : M → F` with the blackboard framing, component `i` of `D` being component `e i` of
`L`: the curves of `L` lie over those of `D`; the band vectors point along the fibres; and if a
path `γ` in the fibre over a double point, regular between its ends, runs from the branch `b` to
the branch `a`, then at each point between them lifts of the velocities at `a` and `b` followed by
the velocity of `γ` form a positive frame exactly when the corner spanned by the velocities of `D`
at `a` and `b` is marked.

-/
def IsRealisation (hdim : Module.finrank ℝ E' = 3) (o : ManifoldOrientation J M) (p : M → F)
    (D : MarkedDiagram I F) (L : BandLink J M) (e : Fin D.numComponents ≃ Fin L.numComponents) :
    Prop :=
  (∀ i t, p (L.curve (e i) t) = D.curve i t) ∧
  (∀ i t, mfderiv J I p (L.band i t).proj (L.band i t).2 = 0) ∧
  ∀ a b : Fin D.numComponents × ℝ, D.IsDouble a b →
    ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ) J ∞ γ → (∀ s, p (γ s) = D.curve a.1 a.2) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, curveVelocity J γ s ≠ 0) →
      γ 0 = L.curve (e b.1) b.2 → γ 1 = L.curve (e a.1) a.2 →
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ za zb : E',
        differential J I p (γ s) za = curveVelocity I (D.curve a.1) a.2 →
        differential J I p (γ s) zb = curveVelocity I (D.curve b.1) b.2 →
        (D.IsMarked a b ↔ IsPositiveFrame (o.orient (γ s))
          fun k => ![za, zb, (curveVelocity J γ s : E')] (Fin.cast hdim k))

end Canon.MarkedDiagram
