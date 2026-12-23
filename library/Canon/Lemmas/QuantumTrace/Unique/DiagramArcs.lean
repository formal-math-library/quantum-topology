/-
A diagram of a tangle over a triangulated surface without crossings and without closed curves
is an arc system, and the tangle over it is the tangle of the arc system.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram

/-!
# Diagrams without crossings and without closed curves

The spanning half of the uniqueness of the quantum trace reduces every stated tangle to tangles
over diagrams (`Skein.IsTangleDiagram`), then removes the crossings and the closed curves of the
diagram.  What is left is a diagram of arcs without crossings.  This file identifies it with a
collared system of pairwise disjoint arcs (`Skein.IsArcSystem`), on which the quantum trace is
known.

## Main results

* `Skein.IsTangleDiagram.isArcSystem`: the arcs of a diagram without crossings and without
  closed curves form an arc system.
* `Skein.IsDiagramParam.isArcParam`: heights which are admissible for a diagram without closed
  curves are admissible for its arcs.
* `Skein.faceDiagramTangle_eq_arcSystemTangle`: the stated tangle over a diagram without closed
  curves is the stated tangle of its arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}
  {lam : Surface.IdealTriangulation S F E}

/-- Two different times of the arcs of a diagram without crossings, over one face, give two
different points of the face. -/
theorem IsTangleDiagram.eq_of_crossings_eq_empty {g : Fin 0 → F} {y : Fin 0 → ℝ → Fin 3 → ℝ}
    {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} (h0 : diagramCrossings g y f x = ∅)
    {j j' : Fin m} (hf : f j = f j') {τ τ' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1) (hx : x j τ = x j' τ') : j = j' ∧ τ = τ' := by
  by_contra hne
  have hmem : (f j, x j τ) ∈ diagramCrossings g y f x :=
    ⟨Sum.inr j, Sum.inr j', τ, τ', hτ, hτ', fun h => hne ⟨Sum.inr_injective (Prod.ext_iff.1 h).1,
      (Prod.ext_iff.1 h).2⟩, rfl, Prod.ext hf.symm hx.symm⟩
  rw [h0] at hmem
  exact hmem

/-- The arcs of a diagram without crossings and without closed curves form an arc system. -/
theorem IsTangleDiagram.isArcSystem {g : Fin 0 → F} {y : Fin 0 → ℝ → Fin 3 → ℝ}
    {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} (hd : IsTangleDiagram lam g y f x)
    (h0 : diagramCrossings g y f x = ∅) : IsArcSystem lam f x where
  isFaceArc j :=
    { contDiff := (hd.isFaceStrand j).contDiff
      sum_eq := (hd.isFaceStrand j).sum_eq
      mem := (hd.isFaceStrand j).mem
      deriv_ne := (hd.isFaceStrand j).deriv_ne
      injOn := fun _ hτ _ hτ' hx =>
        (IsTangleDiagram.eq_of_crossings_eq_empty h0 rfl hτ hτ' hx).2
      eq_zero_iff := (hd.isFaceStrand j).eq_zero_iff
      boundary₀ := (hd.isFaceStrand j).boundary₀
      boundary₁ := (hd.isFaceStrand j).boundary₁ }
  disjoint _ _ hf _ hτ _ hτ' hx :=
    (IsTangleDiagram.eq_of_crossings_eq_empty h0 hf hτ hτ' hx).1
  collar := hd.collar

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Admissible heights over a diagram without closed curves are admissible for its arcs. -/
theorem IsDiagramParam.isArcParam {g : Fin 0 → F} {y : Fin 0 → ℝ → Fin 3 → ℝ}
    {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {ηc : Fin 0 → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
    {r : ℝ} (hp : IsDiagramParam lam g y f x ηc ηa r) : IsArcParam lam f x ηa r := by
  refine ⟨hp.2.2.1, hp.2.2.2.1, ?_⟩
  have hc : loopBands lam g y ηc r = fun i : Fin 0 => i.elim0 := Subsingleton.elim _ _
  rw [← hc]
  exact hp.2.2.2.2

/-- The tangle over a diagram without closed curves is the tangle of its arcs. -/
theorem faceDiagramTangle_eq_arcSystemTangle {g : Fin 0 → F} {y : Fin 0 → ℝ → Fin 3 → ℝ}
    {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {ηc : Fin 0 → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
    {r : ℝ} (hp : IsDiagramParam lam g y f x ηc ηa r) (σ : Fin m → Bool → ℤˣ) :
    faceDiagramTangle hp σ = arcSystemTangle hp.isArcParam σ := by
  have key : ∀ (c c' : Fin 0 → ℝ × ℝ → S × ℝ)
      (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c (arcBands lam f x ηa r))
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' (arcBands lam f x ηa r)),
      StatedTangle.ofParam h σ = StatedTangle.ofParam h' σ := by
    intro c c' h h'
    obtain rfl : c = c' := Subsingleton.elim _ _
    rfl
  exact key _ _ _ _

end Skein
