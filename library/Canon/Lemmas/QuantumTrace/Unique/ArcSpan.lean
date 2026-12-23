/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSpanFaces
import Canon.Lemmas.QuantumTrace.Unique.Collared
import Canon.Lemmas.QuantumTrace.Unique.CoreDiagram
import Canon.Lemmas.QuantumTrace.Unique.DiagramArcs
import Canon.Lemmas.QuantumTrace.Unique.DiagramLoop
import Canon.Lemmas.QuantumTrace.Unique.Resolution
import Canon.Lemmas.QuantumTrace.Unique.VerticalFraming

/-!
# The span of the arc systems

The classes of the stated tangles of the arc systems of a triangulated surface without inner
edges span a submodule of its coarse stated skein module, `Skein.IsQuantumTrace.arcSpan`.  This
file shows that it contains the class of the stated tangle over every diagram.  For a diagram
without crossings, the closed curves are removed one by one, each for the scalar
`-(A² + A⁻²)`, and a diagram without closed curves and without crossings is an arc system.  A
diagram with a crossing is resolved there by the skein relation into two diagrams with fewer
crossings.  On a surface with one face every stated tangle is isotopic to the stated tangle over
a diagram, so the arc systems span the coarse stated skein module there; a surface with several
faces is the disjoint union of its faces.

## Main definitions and results

* `Skein.IsQuantumTrace.arcSpan`: the span of the classes of the stated tangles of the arc
  systems.
* `Skein.IsQuantumTrace.mk_faceDiagramTangle_mem_arcSpan_of_crossings_eq_empty`: it contains the
  class of the stated tangle over a diagram without crossings.
* `Skein.IsQuantumTrace.mk_faceDiagramTangle_mem_arcSpan`: it contains the class of the stated
  tangle over every diagram of a surface with one face.
* `Skein.exists_faceDiagramTangle`: on a surface with one face, every stated tangle is isotopic to
  the stated tangle over a diagram.
* `Skein.IsQuantumTrace.span_arcSystemTangle`: the classes of the stated tangles of the arc
  systems span the coarse stated skein module.
-/

open scoped Manifold ContDiff
open Set

universe u v t

noncomputable section

namespace Skein

/-- **Every stated tangle is vertical over a diagram**, up to isotopy.  Let `lam` be a smooth
ideal triangulation with one face all of whose edges are boundary edges.  Every stated tangle
of the surface is isotopic to the stated tangle over a diagram: its ends are moved into the
collars of the sides, its cores into general position, and its framing is made vertical. -/
theorem exists_faceDiagramTangle {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Subsingleton F]
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (n m : ℕ) (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F)
      (x : Fin m → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (r : ℝ)
      (_ : IsTangleDiagram lam g y f x) (hp : IsDiagramParam lam g y f x ηc ηa r)
      (σ : Fin m → Bool → ℤˣ), T.IsotopicB (faceDiagramTangle hp σ) := by
  have := lam.t2Space
  obtain ⟨n, m, c, a, f, hca, σ, hcol, hT⟩ := exists_isCollared h hside T
  obtain ⟨c', a', hca', g, y, x, hd, hcore, h2⟩ := exists_isCoreDiagram h hside hca hcol
  obtain ⟨y', x', ηc, ηa, r, hd', hp, h3⟩ :=
    exists_faceDiagramTangle_of_isCoreDiagram h hside hca' hd hcore
  exact ⟨n, m, g, y', f, x', ηc, ηa, r, hd', hp, σ, hT.trans ((h2 σ).trans (h3 σ))⟩

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} {lam : Surface.IdealTriangulation S F E}

/-- The span of the classes of the stated tangles of the arc systems of the triangulation
`lam`, in the coarse stated skein module of the surface. -/
def arcSpan (lam : Surface.IdealTriangulation S F E) (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) : Submodule R (CoarseStatedSkein o R A) :=
  Submodule.span R {y : CoarseStatedSkein o R A | ∃ (m : ℕ) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam f x)
    (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
    y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)}

/-- **Diagrams without crossings.**  Let `lam` be a smooth ideal triangulation all of whose
edges are boundary edges.  The class of the stated tangle over a diagram without crossings lies
in the span of the classes of the arc systems: by induction on the number of closed curves. -/
theorem mk_faceDiagramTangle_mem_arcSpan_of_crossings_eq_empty (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) :
    ∀ (n m : ℕ) (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F)
      (x : Fin m → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (r : ℝ)
      (_ : IsTangleDiagram lam g y f x) (hp : IsDiagramParam lam g y f x ηc ηa r)
      (σ : Fin m → Bool → ℤˣ), diagramCrossings g y f x = ∅ →
      CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) ∈ arcSpan lam o R A := by
  intro n
  induction n with
  | zero =>
    intro m g y f x ηc ηa r hd hp σ h0
    rw [faceDiagramTangle_eq_arcSystemTangle hp σ]
    exact Submodule.subset_span ⟨m, f, x, ηa, r, hd.isArcSystem h0, hp.isArcParam, σ, rfl⟩
  | succ n ih =>
    intro m g y f x ηc ηa r hd hp σ h0
    obtain ⟨hd', hp', h0', hmk⟩ := mk_faceDiagramTangle_loop (R := R) h hside A hd hp h0
    rw [hmk σ]
    exact Submodule.smul_mem _ _ (ih m _ _ f x _ ηa r hd' hp' σ h0')

/-- **Diagrams.**  Let `lam` be a smooth ideal triangulation with one face all of whose edges
are boundary edges.  The class of the stated tangle over a diagram lies in the span of the
classes of the arc systems: by induction on the number of crossings, a crossing being resolved
by the skein relation. -/
theorem mk_faceDiagramTangle_mem_arcSpan [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) :
    ∀ (N n m : ℕ) (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F)
      (x : Fin m → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (r : ℝ)
      (_ : IsTangleDiagram lam g y f x) (hp : IsDiagramParam lam g y f x ηc ηa r)
      (σ : Fin m → Bool → ℤˣ), (diagramCrossings g y f x).ncard = N →
      CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) ∈ arcSpan lam o R A := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n m g y f x ηc ηa r hd hp σ hN
    rcases (diagramCrossings g y f x).eq_empty_or_nonempty with h0 | hx
    · exact mk_faceDiagramTangle_mem_arcSpan_of_crossings_eq_empty h hside A n m g y f x ηc ηa r
        hd hp σ h0
    · obtain ⟨n₁, m₁, g₁, y₁, f₁, x₁, ηc₁, ηa₁, r₁, hd₁, hp₁, σ₁, n₂, m₂, g₂, y₂, f₂, x₂, ηc₂,
        ηa₂, r₂, hd₂, hp₂, σ₂, hlt₁, hlt₂, hmk⟩ :=
        exists_resolution (R := R) h hside A hd hp σ hx
      rw [hmk]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _
          (ih _ (hN ▸ hlt₁) n₁ m₁ g₁ y₁ f₁ x₁ ηc₁ ηa₁ r₁ hd₁ hp₁ σ₁ rfl))
        (Submodule.smul_mem _ _
          (ih _ (hN ▸ hlt₂) n₂ m₂ g₂ y₂ f₂ x₂ ηc₂ ηa₂ r₂ hd₂ hp₂ σ₂ rfl))

/-- **Coarse spanning for one face.**  Let `lam` be a smooth ideal triangulation with one face
all of whose edges are boundary edges.  The classes of the stated tangles of the arc systems
span the coarse stated skein module of the surface. -/
theorem span_arcSystemTangle_of_subsingleton [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) :
    Submodule.span R {y : CoarseStatedSkein o R A | ∃ (m : ℕ) (f : Fin m → F)
        (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam f x)
        (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
        y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} = ⊤ := by
  refine top_unique ?_
  rw [← TangleSkein.span_range_mk o ((𝓡∂ 2).boundary S) ℤˣ R A, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  obtain ⟨n, m, g, y, f, x, ηc, ηa, r, hd, hp, σ, hT⟩ := exists_faceDiagramTangle h hside T
  have hmk : TangleSkein.mk o ((𝓡∂ 2).boundary S) ℤˣ R A T =
      CoarseStatedSkein.mk o R A (faceDiagramTangle hp σ) :=
    TangleSkein.mk_eq_of_isotopicB o _ ℤˣ R A hT
  rw [hmk]
  exact mk_faceDiagramTangle_mem_arcSpan h hside A _ n m g y f x ηc ηa r hd hp σ rfl

/-- **Coarse spanning.**  Let `lam` be a smooth ideal triangulation all of whose edges are
boundary edges.  The classes of the stated tangles of the arc systems span the coarse stated
skein module of the surface: the surface is the disjoint union of its faces. -/
theorem span_arcSystemTangle {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) :
    Submodule.span R {y : CoarseStatedSkein o R A | ∃ (m : ℕ) (f : Fin m → F)
        (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam f x)
        (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
        y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} = ⊤ :=
  span_arcSystemTangle_of_forall_subsingleton h hside A
    fun _ _ _ _ _ _ _ _ _ _ h₀ hside₀ => span_arcSystemTangle_of_subsingleton h₀ hside₀ A

end IsQuantumTrace

end Skein
