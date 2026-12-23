import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SmoothWeakPushout
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.RelatedClasses

/-!
# Smooth squares of semifree algebras

A smooth map `ψ : R ⟶ S` of semifree algebras and a map `φ : R ⟶ T` are completed by the cobase
change of a cell model of `ψ` to a square, commutative up to homotopy, whose side opposite to `ψ`
is smooth and whose `H₀` has a point over each compatible pair of points of `H₀(S)` and `H₀(T)`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The identity map has the class of the identity edge. -/
theorem homMk_algebraEdge_id (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge (𝟙 R.1)).toTruncated = 𝟙 _ :=
  (congrArg (fun e : Edge (algebraVertex R) (algebraVertex R) =>
      homMk (V := (truncation 2).obj (DGAlgebra k)) e.toTruncated)
    (Edge.ext (algebraEdge_id_edge_eq R))).trans (Truncated.HomotopyCategory.homMk_id _)

/-- Maps with one class induce one map on `H₀`. -/
theorem mapZeroHomology_eq_of_homMk_eq {f g : R.1 ⟶ S.1}
    (h : homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge f).toTruncated =
      homMk (algebraEdge g).toTruncated) :
    mapZeroHomology f = mapZeroHomology g := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge f)
    (algebraEdge (𝟙 S.1)) (algebraEdge g)).2 (by
      rw [homMk_algebraEdge_id]
      exact (Category.comp_id _).trans h)
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_compStruct c
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree S.2
  have e := mapZeroHomology_eval GS GR H
  rw [h₀, h₁, Category.comp_id] at e
  exact e.symm

end SatakeTheory.RankOne.DerivedGeometry

end
