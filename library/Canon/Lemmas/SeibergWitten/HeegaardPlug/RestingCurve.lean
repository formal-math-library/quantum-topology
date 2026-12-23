/-
The wide curves of constant discs in the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# Wide curves at rest

A tuple of points of the surface is a constant disc. In the plug it has a wide curve that does not
move. The ends of the curves of all discs are such curves.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve`
-/

open FloerAnalysis FloerAnalysis.GenericCurves Metric SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A wide curve at rest.** The curve `X` over the fine field `N` with the scale `s` is that of
the constant disc `x`, in the frame `W` on the strip. The field `G` and the surface do not move, and
the surface has the places `x'` on the collars. -/
def AlignedField.IsRestingCurve {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    (s : FineScale w d) (u : (y : M) → TangentSpace (𝓡 3) y) (G : ExactField o)
    (x : SymmetricProductSpace S g) (x' : Fin g ⊕ Fin g → ℝ)
    (W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x) (X : WideCurve M g) : Prop :=
  let q (ζ : ℂ) := stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)
  X.Z = ∅ ∧ ∃ (K κ ℓ t K₁ : ℝ) (D : DiscSetting F s.handle P ν ε δ K κ ℓ
      (s.start + s.room / 2 + 3 / 2) s.strip s.right q (fun j _ => x' j) t)
    (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (R : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    (G' : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)),
    IsDiscPlan F s.handle P ν ε δ K κ ℓ 9 (s.start + s.room / 2 + 3 / 2) s.strip s.right q
      (fun j _ => x' j) ∧
    8 * μ ≤ ℓ ∧ ε * δ ≤ ℓ ∧ D.IsOver N ∧ D.IsAtRest ∧ D.u = u ∧ D.moving = (fun _ => G) ∧
    (∀ j, D.curve j = (N.guide j fun _ => x' j).curve) ∧
    IsWideFrame R P ν (fun j _ => x' j) (ε * δ / 5) G' ∧
    (∀ q ∈ HeegaardFloer.strip, ∀ v,
      GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G' q v) = W q.1 v) ∧
    D.IsWideCurve R G' (s.axis o ι a b c T L) K₁ (ε * δ / 10) (N.rayPlace s s.right)
      (N.rayPlace s s.strip) X

end SeibergWitten.HeegaardPlug
