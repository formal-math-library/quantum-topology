/-
Planar points of a surface and Euclidean points of its product with a 1-manifold.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.Boundary

/-!
# Planar points and products with a 1-manifold

Let `q : T × F → N` be a local homeomorphism, where every point of `T` has a neighbourhood
homeomorphic to an open subset of the line and every point of `F` that is not planar is a
boundary point of `F` (for instance `F` a surface of finite type).  Then the point `q (t, y)` has
a neighbourhood in `N` homeomorphic to an open subset of `ℝ³` exactly when `y` is a planar point
of `F`.

## Main statements

* `Surface.isPlanarAt_iff_exists_chart_of_isLocalHomeomorph`: the statement above.
* `Surface.isPlanarAt_iff_of_isLocalHomeomorph`: the same for `F` a surface of type `(g, n, 0)`.
-/

open Set Topology

namespace Surface

/-- The real line as the Euclidean space of dimension one. -/
noncomputable def realEuclideanHomeomorph : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

variable {N T F : Type*} [TopologicalSpace N] [TopologicalSpace T] [TopologicalSpace F]

/-- **Planar points of a factor.**  Let `q : T × F → N` be a local homeomorphism, `T` a space
locally homeomorphic to the line and `F` a space whose points that are not planar are boundary
points.  Then `q (t, y)` has a neighbourhood in `N` homeomorphic to an open subset of `ℝ³` exactly
when `y` is a planar point of `F`.  One direction is invariance of domain. -/
theorem isPlanarAt_iff_exists_chart_of_isLocalHomeomorph
    (hT : ∀ t : T, ∃ ψ : OpenPartialHomeomorph T ℝ, t ∈ ψ.source)
    (hF : TopManifold.boundary 2 F = {s : F | ¬ IsPlanarAt s}) (q : T × F → N)
    (hq : IsLocalHomeomorph q) (t : T) (y : F) :
    IsPlanarAt y ↔
      ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), q (t, y) ∈ ψ.source := by
  obtain ⟨e, he, hqe⟩ := hq (t, y)
  obtain ⟨χ, hχ⟩ := hT t
  have hT' : ∃ ψ : OpenPartialHomeomorph T (EuclideanSpace ℝ (Fin 1)), t ∈ ψ.source :=
    ⟨χ.transHomeomorph realEuclideanHomeomorph, by simpa using hχ⟩
  have hsymm : e.symm (q (t, y)) = (t, y) := by
    rw [hqe]
    exact e.left_inv he
  have hmem : q (t, y) ∈ e.target := by
    rw [hqe]
    exact e.map_source he
  constructor
  · intro hy
    obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 1) (m := 2) hT' hy
    refine ⟨e.symm.trans Θ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hmem, ?_⟩
    rw [mem_preimage, hsymm]
    exact hΘ
  · rintro ⟨ψ, hψ⟩
    by_contra hy
    have hyb : y ∈ TopManifold.boundary 2 F := by
      rw [hF]
      exact hy
    have hy' : ∃ Φ : OpenPartialHomeomorph F (EuclideanHalfSpace 2), y ∈ Φ.source := by
      obtain ⟨Φ, hΦ, -⟩ := hyb
      exact ⟨Φ, hΦ⟩
    obtain ⟨Φ, hΦ, h0⟩ := (TopManifold.mem_boundary_prod_iff' (k := 2) (m := 1) hT' hy').2 hyb
    have hb : q (t, y) ∈ TopManifold.boundary (2 + 1) N := by
      refine ⟨e.symm.trans Φ, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        refine ⟨hmem, ?_⟩
        rw [mem_preimage, hsymm]
        exact hΦ
      · change (Φ (e.symm (q (t, y)))).1 0 = 0
        rw [hsymm]
        exact h0
    exact TopManifold.notMem_boundary_of_mem_source (n := 3) ψ hψ hb

/-- **Planar points of a fibre.**  Let `q : T × F → N` be a local homeomorphism, `T` a space
locally homeomorphic to the line and `F` a surface of type `(g, n, 0)`.  Then `q (t, y)` has a
neighbourhood in `N` homeomorphic to an open subset of `ℝ³` exactly when `y` is a planar point of
`F`, that is, when `y` is not on a boundary circle of `F`. -/
theorem isPlanarAt_iff_of_isLocalHomeomorph
    (hT : ∀ t : T, ∃ ψ : OpenPartialHomeomorph T ℝ, t ∈ ψ.source) {g n : ℕ}
    (hF : IsOfType F g n 0) (q : T × F → N) (hq : IsLocalHomeomorph q) (t : T) (y : F) :
    IsPlanarAt y ↔
      ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), q (t, y) ∈ ψ.source :=
  isPlanarAt_iff_exists_chart_of_isLocalHomeomorph hT
    hF.topManifold_boundary_eq_setOf_not_isPlanarAt q hq t y

end Surface
