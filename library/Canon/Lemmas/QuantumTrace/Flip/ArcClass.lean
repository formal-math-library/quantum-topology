/-
Vertical arcs of one kind in the square of a diagonal have one class in the skein module.
-/
import Canon.Lemmas.Skein.VerticalArcSummand
import Canon.Lemmas.QuantumTrace.SquareArcClass
import Canon.Lemmas.QuantumTrace.Flip.SquarePart
import Canon.Skein.TangleRelations

/-!
# Arcs across the square of a diagonal in a surface

Let `lam` be a smooth ideal triangulation of a surface in which the side `k₁` of the face `f₁`
and the side `k₂` of another face `f₂` lie on one edge, the diagonal, and no other two sides of
faces lie on one edge: the surface is the disjoint union of the square of the diagonal and of
triangles.  The square is a summand of the surface with its own smooth triangulation
(`Surface.IdealTriangulation.IsSmooth.exists_isSummand_square`), a vertical arc of the surface
which starts on a side of the square is a vertical arc of the square
(`Skein.IsSummand.isVerticalArc_boundaryPart`), and two vertical arcs between the same two
sides of a smooth ideal square, with the same states, are isotopic
(`Skein.StatedTangle.class_eq_of_squareArc`).  Hence such arcs have one class in the skein
module of the surface.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.coarseStatedSkein_mk_eq_of_squareArc`: two vertical arcs
  from the side after the diagonal in the first face to one and the same other side of the
  square, with the same states, represent the same element of the stated skein module.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

universe u v t

namespace Surface.IdealTriangulation

open Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **Arcs across the square of a diagonal have one class.**  Let `lam` be a smooth ideal
triangulation in which the side `k₁` of `f₁` and the side `k₂` of a different face `f₂` lie on
one edge and no other two sides of faces do.  Two vertical arcs which run from the edge of the
side `k₁ + 1` of `f₁` to one and the same of the three other sides of the square of this edge,
with the same states at their ends, represent the same element of the stated skein module of
the surface, for every ring of coefficients and every parameter.  The end points and the
heights of the arcs are arbitrary. -/
theorem IsSmooth.coarseStatedSkein_mk_eq_of_squareArc (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {K K' : StatedSurfaceTangle (𝓡∂ 2) S} {p₁ p₂ q₁ q₂ : S × ℝ} {ε ε' : ℤˣ}
    (hK : K.IsVerticalArc p₁ p₂ ε ε') (hK' : K'.IsVerticalArc q₁ q₂ ε ε')
    (hp₁ : p₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1)))
    (hq₁ : q₁.1 ∈ lam.edgeSet (lam.side f₁ (k₁ + 1))) {e : E} (hp₂ : p₂.1 ∈ lam.edgeSet e)
    (hq₂ : q₂.1 ∈ lam.edgeSet e)
    (he : e = lam.side f₁ (k₁ + 2) ∨ e = lam.side f₂ (k₂ + 1) ∨ e = lam.side f₂ (k₂ + 2))
    (R : Type*) [CommRing R] (r : Rˣ) :
    CoarseStatedSkein.mk o R r K = CoarseStatedSkein.mk o R r K' := by
  obtain ⟨U, ret, lamQ, g₁, g₂, -, hU, hsum, hres, hsm, hg₁, hg₂, hne, hF, hdU, hbU⟩ :=
    h.exists_isSummand_square hf hd hbase
  have hf₁U : lam.faceSet f₁ ⊆ U := hg₁ ▸ g₁.2
  have hf₂U : lam.faceSet f₂ ⊆ U := hg₂ ▸ g₂.2
  -- the first end points lie over the square
  have hrange : range (Subtype.val : U → S) = U := Subtype.range_coe
  have hpU : p₁.1 ∈ range (Subtype.val : U → S) := by
    rw [hrange]
    exact hf₁U (lam.edgeSet_side_subset_faceSet f₁ (k₁ + 1) hp₁)
  have hqU : q₁.1 ∈ range (Subtype.val : U → S) := by
    rw [hrange]
    exact hf₁U (lam.edgeSet_side_subset_faceSet f₁ (k₁ + 1) hq₁)
  obtain ⟨hK₀, -⟩ := hsum.isVerticalArc_boundaryPart hK hpU
  obtain ⟨hK₀', -⟩ := hsum.isVerticalArc_boundaryPart hK' hqU
  -- the retraction does not move the points of the square
  have hret : ∀ s : S, s ∈ (U : Set S) → (ret s : S) = s := fun s hs =>
    congrArg Subtype.val (hsum.leftInverse ⟨s, hs⟩)
  have hedge : ∀ {s : S} {e₀ : {e : E // lam.edgeSet e ⊆ U}}, s ∈ lam.edgeSet e₀.1 →
      ret s ∈ lamQ.edgeSet e₀ := by
    intro s e₀ hs
    rw [hres.mem_edgeSet_iff, hret s (e₀.2 hs)]
    exact hs
  -- the edge of the second end points, as an edge of the square
  have heU : lam.edgeSet e ⊆ U := by
    rcases he with rfl | rfl | rfl
    · exact (lam.edgeSet_side_subset_iff hU f₁ _).2 hf₁U
    · exact (lam.edgeSet_side_subset_iff hU f₂ _).2 hf₂U
    · exact (lam.edgeSet_side_subset_iff hU f₂ _).2 hf₂U
  have hs₁ : ∀ k, (lamQ.side g₁ k).1 = lam.side f₁ k := fun k => by
    rw [← hres.side_eq g₁ k, hg₁]
  have hs₂ : ∀ k, (lamQ.side g₂ k).1 = lam.side f₂ k := fun k => by
    rw [← hres.side_eq g₂ k, hg₂]
  refine hsum.mk_eq_of_isVerticalArc_of_class_eq R r hK hK' hpU hqU ?_
  refine StatedTangle.class_eq_of_squareArc hsm ⟨hne, hF, hdU, hbU, lamQ.side_surjective⟩
    (e := ⟨e, heU⟩) ?_ hK₀ hK₀' (hedge ?_) (hedge ?_) (hedge hp₂) (hedge hq₂)
  · rcases he with rfl | rfl | rfl
    · exact Or.inl (Subtype.ext (hs₁ _).symm)
    · exact Or.inr (Or.inl (Subtype.ext (hs₂ _).symm))
    · exact Or.inr (Or.inr (Subtype.ext (hs₂ _).symm))
  · rwa [hs₁]
  · rwa [hs₁]

end Surface.IdealTriangulation
