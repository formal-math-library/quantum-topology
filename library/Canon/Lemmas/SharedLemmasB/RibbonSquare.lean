import Canon.Lemmas.FurtherNotions.BorderedSurface.Equivalence
import Canon.Lemmas.RibbonGraph.Cylinder.Square
import Canon.RibbonGraph.Hom

/-!
# The two skein categories of the square agree

`RibbonGraphB.surfaceSystem` presents the skein category of an open set of an oriented surface.
`RibbonGraphB.RibbonCatIn` is the skein category of a set in an oriented surface.
For the open square, as a set in the plane, the second is the first. The category
`RibbonGraphB.RibbonCat` of isotopy classes is not compared with them here.

## Main definitions

* `SharedLemmasB.ribbonSquareFunctor`: the functor that sends a diagram over the square to the same
  diagram, read in the plane.

## Main statements

* `SharedLemmasB.isEquivalence_ribbonSquareFunctor`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB FurtherNotions.BorderedSurface
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace SharedLemmasB

/-- For an open set `U` of an oriented surface the functor from the category of ribbon diagrams
over `U` to the category of ribbon diagrams of the set `U` is an equivalence. -/
theorem isEquivalence_fromOpen {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] (U : Opens M) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    (fromOpen (U := U) (S := (U : Set M)) Subset.rfl C).IsEquivalence := by
  have hU : (U : Set M) \ interior (U : Set M) = ∅ := by
    rw [U.isOpen.interior_eq, sdiff_self]
  have key : ∀ (V : Opens M) (hV : V = Opens.interior (U : Set M)) (h : (V : Set M) ⊆ U),
      (fromOpen (U := V) h C).IsEquivalence := by
    rintro V rfl h
    have hχ : ∀ p ∈ (U : Set M) \ interior (U : Set M),
        ∃ χ : PlaneEmbedding M, IsHalfPlane (U : Set M) χ ∧ χ.toFun 0 = p := by
      simp [hU]
    have := full_fromOpen (C := C) hχ
    have := essSurj_fromOpen (C := C) hχ
    have := faithful_fromOpen (C := C) (hU ▸ isCompact_empty) hχ
    exact { }
  exact key U (Opens.ext U.isOpen.interior_eq.symm) Subset.rfl

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The functor from the skein category over the square to the skein category of the open square,
as a set in the plane: a diagram goes to the same diagram. -/
def ribbonSquareFunctor : Free k (surfaceSystem openSquareOpens C).Presented ⥤
    RibbonCatIn k (openSquareOpens : Set (ℝ × ℝ)) C :=
  freeFunctor k (fromOpen (U := openSquareOpens) Subset.rfl C)

/-- **The square.** The skein category over the square is that of the open square, as a set in the
plane. -/
theorem isEquivalence_ribbonSquareFunctor : (ribbonSquareFunctor k C).IsEquivalence := by
  have := isEquivalence_fromOpen openSquareOpens C
  have h : (freeFunctor k (fromOpen (U := openSquareOpens) Subset.rfl C)).IsEquivalence := { }
  exact h

variable {C}

/-- The functor sends the morphism of a diagram over the square to the morphism of the same
diagram in the plane. -/
theorem ribbonSquareFunctor_map_hom {A B : Boundary C} (F : Diagram A B) :
    (ribbonSquareFunctor k C).map ((Free.embedding k (surfaceSystem openSquareOpens C).Presented).map
      ((surfaceSystem openSquareOpens C).homMk F.toSurface)) =
      (F.toSurface.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl).toHom k :=
  freeFunctor_map_embedding k (fromOpen (U := openSquareOpens) Subset.rfl C)
    ((surfaceSystem openSquareOpens C).homMk F.toSurface)

end SharedLemmasB

end
