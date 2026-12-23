/-
Stratified manifolds with boundary are topological manifolds with boundary.
-/
import Canon.Lemmas.OrientedStratified.Interior
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.BoundaryLastCoordinate

/-!
# The boundary of a stratified manifold

A stratified manifold with boundary is a topological manifold with boundary, and its boundary points
are the points outside the interior.

## Main results

* `OrientedStratified.Stratification.isTopologicalManifold`
* `OrientedStratified.Stratification.boundary_eq`
-/

open Set TopManifold SignedModel
open scoped Manifold

noncomputable section

universe u

namespace OrientedStratified

/-- The coordinates in Mathlib's half-space of the signed points of sign `σ`. -/
def halfSheet (j : ℕ) (σ : ℤˣ) :
    OpenPartialHomeomorph (SignedModel (halfSpace (j + 1))) (EuclideanHalfSpace (j + 1)) :=
  OpenPartialHomeomorph.transHomeomorph
    { toFun p := (⟨WithLp.toLp 2 p.2.1, p.2.2⟩ :
        {y : EuclideanSpace ℝ (Fin (j + 1)) // 0 ≤ y (Fin.last j)})
      invFun v := (σ, ⟨WithLp.ofLp v.1, v.2⟩)
      source := {p | p.1 = σ}
      target := univ
      map_source' _ _ := trivial
      map_target' _ _ := rfl
      left_inv' _ hp := Prod.ext hp.symm rfl
      right_inv' _ _ := rfl
      open_source := (isOpen_discrete {σ}).preimage continuous_fst
      open_target := isOpen_univ
      continuousOn_toFun := (((PiLp.continuous_toLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _).continuousOn
      continuousOn_invFun := (continuous_const.prodMk
        (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)).continuousOn }
    (lastHalfSpaceHomeomorph j)

/-- A manifold with signed charts in the half-space has charts in Mathlib's half-space, and the
first coordinate vanishes at the points that are no interior points. -/
theorem exists_halfSpaceChart {j : ℕ} {X : Type*} [TopologicalSpace X]
    (a : MaximalAtlas (degreeGroupoid (halfSpace (j + 1))) X) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace (j + 1)), x ∈ Φ.source ∧
      ((Φ x).1 0 = 0 ↔ x ∉ interiorPoints a) := by
  obtain ⟨e, he, hx⟩ := a.exists_mem_source x
  refine ⟨e ≫ₕ halfSheet j (e x).1, ⟨hx, rfl⟩, ?_⟩
  have hI : interior (halfSpace (j + 1)) = lastIn j (Ioi 0) :=
    (interior_lastIn j _).trans (by rw [interior_Ici])
  rw [mem_interiorPoints_iff keepsInterior_degreeGroupoid he hx, hI]
  refine (Eq.congr_left (lastHalfSpaceHomeomorph_apply_zero j _)).trans ?_
  exact ⟨fun h h' => (h' : (0 : ℝ) < _).ne' h, fun h => ((e x).2.2.eq_or_lt).elim Eq.symm
    fun h' => absurd h' h⟩

namespace Stratification

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- A stratified manifold with boundary is a topological manifold. -/
theorem isTopologicalManifold (S : Stratification halfSpace (n + 1) X) :
    IsTopologicalManifold (n + 1) X := by
  have := S.t2Space
  have := S.secondCountableTopology
  refine isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨?_⟩⟩
  exact
    { atlas := univ
      chartAt x := (exists_halfSpaceChart S.orientation x).choose
      mem_chart_source x := (exists_halfSpaceChart S.orientation x).choose_spec.1
      chart_mem_atlas _ := mem_univ _ }

/-- Its boundary points are the points outside the interior. -/
theorem boundary_eq (S : Stratification halfSpace (n + 1) X) :
    boundary (n + 1) X = S.interiorᶜ := ext fun x =>
  have ⟨Φ, hx, h⟩ := exists_halfSpaceChart S.orientation x
  (mem_boundary_iff_of_mem_source Φ hx).trans h

end Stratification

end OrientedStratified
