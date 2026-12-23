/-
Systems of fields in which not every field splits along a cut.
-/
import Canon.Lemmas.QuantisationTheory.BlobPoints.System
import Canon.Lemmas.TopManifold.Double

/-!
# Labelled points on a cut

A field of labelled points with a point on the interior of a cut does not split there, and every
field splits after an isotopy.  So labelled points in surfaces form a two-dimensional system of
fields that is none of maps.

## Main results

* `QuantisationTheory.BlobPoints.not_split_of_apply_ne_none`: a point on the cut prevents splitting.
* `QuantisationTheory.BlobPoints.exists_fields_not_split`: along a cut that meets the interior some
  system of fields has a field that does not split, while each splits after an isotopy.
* `QuantisationTheory.BlobPoints.mem_inner_of_homeomorph_torus`: every point of a surface
  homeomorphic to the torus is interior.
-/

open Set

noncomputable section

namespace QuantisationTheory.BlobPoints

open BlobComplex PointModel

variable {n : ℕ} {L : Type}

open Classical in
/-- One labelled point at an interior point. -/
def onePoint {W : Manifold (n + 1)} (a : L) {y : W} (hy : y ∈ inner W) : (pointsIn n L).Field W :=
  ⟨fun x => if x = y then some a else none, le_rfl,
    (finite_singleton y).subset fun x hx => by
      by_contra h
      exact hx (if_neg h),
    fun x hx => by
      by_cases h : x = y
      · exact ⟨rfl, h ▸ hy⟩
      · exact absurd (if_neg h) hx⟩

/-- A field with a point on the cut is glued from no field on the cut manifold. -/
theorem not_split_of_apply_ne_none {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (pointsIn n L).Field W) {p : g.seam} (h : w.1 (g.proj (g.fst p).1) ≠ none)
    (x : (pointsIn n L).Field X) : (pointsIn n L).glue g x ≠ some w :=
  fun hx => h ((exists_glue_eq_some_iff g w).1 ⟨x, hx⟩ p)

/-- Along a cut that meets the interior some system of fields has a field that does not split,
while each splits after an isotopy. -/
theorem exists_fields_not_split {X W : Manifold (n + 1)} (g : Gluing X W) {p : g.seam}
    (hp : g.proj (g.fst p).1 ∈ inner W) :
    ∃ S : SystemOfFields (n + 1), (∃ w : S.Field W, ∀ x, S.glue g x ≠ some w) ∧
      ∀ w : S.Field W, ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧
        ∃ x, S.glue g x = some (S.map e w) :=
  ⟨pointsIn n Unit,
    ⟨onePoint () hp, not_split_of_apply_ne_none g (onePoint () hp) (p := p)
      fun h => Option.some_ne_none () ((if_pos rfl).symm.trans h)⟩,
    exists_isotopic_split g⟩

/-- Every point of a surface homeomorphic to the torus is interior. -/
theorem mem_inner_of_homeomorph_torus {W : Manifold 2} (e : W ≃ₜ Circle × Circle) (y : W) :
    y ∈ inner W := by
  have h : TopManifold.boundary 2 W = ∅ := by
    rw [← image_eq_empty (f := e), TopManifold.image_boundary e]
    exact TopManifold.isTopologicalManifold_torus.boundary_eq_empty_iff.2
      TopManifold.exists_chart_circle_prod_circle
  intro hy
  have : y ∈ TopManifold.boundary 2 (W : Type) := hy
  rw [h] at this
  exact this

end QuantisationTheory.BlobPoints

end
