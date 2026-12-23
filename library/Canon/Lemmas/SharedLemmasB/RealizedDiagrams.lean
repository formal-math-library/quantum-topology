/-
The map from diagrams to framed links sends a simple diagram to its realizations.
-/
import Canon.Skein.Diagram.SkeinSpace

/-!
# Framed links of one diagram and the linear map on diagrams

`Diagram.MarkedDiagram.IsRealization` says that a set is a framed link of one marked diagram, and
`Kauffman.IsDiagramRealization` that a linear map from the skein space of diagrams to the skein
module of framed links sends every basic diagram to the class of its framed link.  As a basic
diagram has no vertices, its marks say nothing, and the second notion is the first one, extended
linearly from the parametrised diagrams without double points.
-/

open Kauffman Skein Skein.HalfSkeinModule
open scoped Manifold ContDiff

namespace SharedLemmasB.RealizedDiagrams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I M} {p : M → F} {R : Type*} [CommRing R] {Ab : Rˣ}

/-- A linear map realizes diagrams exactly when it sends each basic diagram to the class of every
framed link of every family of curves that runs once through the diagram. -/
theorem isDiagramRealization_iff
    {g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab} :
    IsDiagramRealization o p R Ab g ↔
      ∀ γ ∈ basicDiagrams F, ∀ (n : ℕ) (P : Diagram.MarkedDiagram (𝓡∂ 2) F n),
        γ.carrier = (⋃ k, Set.range (P k)) →
        (∀ i j s t, P i s = P j t → Diagram.SameParam i j s t) →
        ∀ L : HalfSkeinModule.Link I M, P.IsRealization o p (L : Set M) →
          g (diagramSkeinSpace.mk R (crossingUnit Ab) γ) = HalfSkeinModule.mk o R Ab L := by
  constructor
  · intro hg γ hγ n P hc hP L hL
    refine hg γ hγ L ⟨n, P, hc, ?_, fun i j s t h hne => absurd (hP i j s t h) hne, hL⟩
    rw [hγ.1, eq_comm, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨i, j, s, t, h, h', hne⟩
    exact hne (hP i j s t (h.trans h'.symm))
  · rintro hg γ hγ L ⟨n, P, hc, hx, -, hL⟩
    refine hg γ hγ n P hc (fun i j s t h => by_contra fun hne => ?_) L hL
    have hmem : P i s ∈ γ.crossings := hx ▸ ⟨i, j, s, t, rfl, h.symm, hne⟩
    rw [hγ.1] at hmem
    exact hmem

end SharedLemmasB.RealizedDiagrams
