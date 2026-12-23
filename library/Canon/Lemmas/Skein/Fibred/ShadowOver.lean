/-
Shadow diagrams and half-twist numbers of a band germ over a part of the surface.
-/
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Shadow diagrams and half-twist numbers over a part of the surface

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  The shadow diagram
of a system of closed curves of `M` and the half-twist number of a band germ are global notions.
For links with boundary the closed curves at hand show the link only over a part of the surface,
and the diagram that matters has arcs ending on the boundary of `F`.  This file gives the two
notions relative to a subset of the surface: a link diagram on a marked surface `(F, B)` which
over an open set `U` is the shadow of given curves, and the number of half twists of a band germ
over a set `K`.

## Main definitions

* `Skein.Fibred.IsShadowDiagramOver`: over the subset `U` the diagram is the shadow of the
  curves, with the marks of a shadow diagram at the crossings in `U`.
* `Skein.Fibred.IsHalfTwistNumberOver`: the signed number of the vertical points of a band germ
  whose shadow lies in `K`.

## Main results

* `Skein.Fibred.IsShadowDiagram.isShadowDiagramOver`,
  `Skein.Fibred.IsShadowDiagramOver.isShadowDiagram`: a shadow diagram is a shadow diagram over
  every subset, and a shadow diagram over the whole surface is a shadow diagram, so the notion
  over a subset gives `Skein.Fibred.IsShadowDiagram` back.
* `Skein.Fibred.isHalfTwistNumberOver_univ`: over the whole surface the half-twist number is
  `Skein.Fibred.IsHalfTwistNumber`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The link diagram `D` on the marked surface `(F, B)` is, **over the subset `U` of `F`**, a
shadow diagram of the curves `c i` of `M`: the part of `D` in `U` is the part in `U` of the
shadows of the `c i`, and at every crossing of the shadows in `U` the marked pair of opposite
corners is the pair swept counterclockwise from the upper branch to the lower branch, in any
fibre chart.  Nothing is asked of `D` outside `U`. -/
def IsShadowDiagramOver (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (c : Fin n → ℝ → M)
    (U : Set F) {B : Set F} (D : SurfaceDiagram B) : Prop :=
  D.carrier ∩ U = {y | ∃ i s, p (c i s) = y} ∩ U ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i j s s', p (c i s) = p (c j s') → p (c i s) ∈ e.source →
    p (c i s) ∈ U → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
    chartHeight ψ (c j s') < chartHeight ψ (c i s) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo 0 η₀,
      D.mark (p (c i s)) = ((fun q => q ∈ cornerSet e (fun t => e (p (c i t)))
        (fun t => e (p (c j t))) s s' η : F → Prop) : Filter.Germ (𝓝 (p (c i s))) Prop)

/-- The integer `h` is the **half-twist number over the subset `K`** of the surface of the band
germ `g`: the sum of the signs of its vertical points whose shadow lies in `K`, one for each
such vertical point with parameter in `[0, 1)`, the sign being computed in any fibre chart. -/
def IsHalfTwistNumberOver (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) (K : Set F) (h : ℤ) : Prop :=
  ∃ (V : Finset (Fin n × ℝ)) (σ : Fin n × ℝ → ℤ),
    (∀ x, x ∈ V ↔ x.2 ∈ Set.Ico (0 : ℝ) 1 ∧ IsVerticalAt o p g x.1 x.2 ∧
      p (g x.1 (x.2, 0)) ∈ K) ∧
    (∀ x ∈ V, ∀ e ψ, IsFibreChart o p e ψ → p (g x.1 (x.2, 0)) ∈ e.source →
      σ x = twistSign p e ψ g x.1 x.2) ∧
    h = ∑ x ∈ V, σ x

variable {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

/-- A shadow diagram of a system of curves is a shadow diagram of it over every subset of the
surface. -/
theorem IsShadowDiagram.isShadowDiagramOver {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)}
    (h : IsShadowDiagram o p c D) (U : Set F) : IsShadowDiagramOver o p c U D :=
  ⟨by rw [h.1], fun e ψ hψ i j s s' hss hsrc _ hne hlt => h.2 e ψ hψ i j s s' hss hsrc hne hlt⟩

/-- A diagram which is a shadow diagram over the whole surface is a shadow diagram. -/
theorem IsShadowDiagramOver.isShadowDiagram {c : Fin n → ℝ → M} {D : SurfaceDiagram (∅ : Set F)}
    (h : IsShadowDiagramOver o p c Set.univ D) : IsShadowDiagram o p c D :=
  ⟨by simpa using h.1,
    fun e ψ hψ i j s s' hss hsrc hne hlt => h.2 e ψ hψ i j s s' hss hsrc (Set.mem_univ _) hne hlt⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Over the whole surface the half-twist number of a band germ is its half-twist number. -/
theorem isHalfTwistNumberOver_univ {g : Fin n → ℝ × ℝ → M} {h : ℤ} :
    IsHalfTwistNumberOver o p g Set.univ h ↔ IsHalfTwistNumber o p g h := by
  constructor
  · rintro ⟨V, σ, hV, hσ, rfl⟩
    exact ⟨V, σ, fun x => by simpa using hV x, hσ, rfl⟩
  · rintro ⟨V, σ, hV, hσ, rfl⟩
    exact ⟨V, σ, fun x => by simpa using hV x, hσ, rfl⟩

end Skein.Fibred
