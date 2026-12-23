/-
Spaces with a finite CW structure: compactness, connected components, examples.
-/
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.FiniteDiscrete
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.Topology.CWComplex.Homeomorph
import Canon.Lemmas.Topology.CWComplex.IntervalFinite
import Canon.Lemmas.Topology.CWComplex.Points
import Canon.Lemmas.Topology.CWComplex.Sphere
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Spaces with a finite CW structure

A space with a CW structure that has finitely many cells is compact and has finitely many
connected components.  Such structures exist on finite discrete spaces, on the circle, on the
spheres and on products, and they are carried along homeomorphisms.  A finite space in which
the point cells form a cell structure has a finite cell structure, whether or not it is
Hausdorff.
-/

universe u

open Set Metric

namespace Topology

open RelCWComplex

section Properties

variable {X : Type*} [TopologicalSpace X]

/-- A CW complex with finitely many cells is compact: it is a finite union of closed cells. -/
theorem CWComplex.isCompact_of_finite (C : Set X) [CWComplex C] [RelCWComplex.Finite C] :
    IsCompact C := by
  have hf : _root_.Finite (Σ n, cell C n) := finite_cells_of_finite (C := C)
  have hC : (⋃ x : Σ n, cell C n, closedCell x.1 x.2) = C := by
    refine Eq.trans ?_ (CWComplex.union (C := C))
    ext y
    simp only [mem_iUnion, Sigma.exists]
  rw [← hC]
  exact isCompact_iUnion fun x => isCompact_closedCell

/-- A space with a finite CW structure is compact. -/
theorem CWComplex.compactSpace_of_finite [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] : CompactSpace X :=
  ⟨CWComplex.isCompact_of_finite (univ : Set X)⟩

/-- A space with a finite CW structure has finitely many connected components: every closed
cell is connected, and the space is the union of the closed cells. -/
theorem CWComplex.finite_connectedComponents [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] : _root_.Finite (ConnectedComponents X) := by
  have hf : _root_.Finite (Σ n, cell (univ : Set X) n) :=
    finite_cells_of_finite (C := (univ : Set X))
  refine Finite.of_surjective
    (fun x : Σ n, cell (univ : Set X) n => (map x.1 x.2 0 : ConnectedComponents X)) ?_
  intro c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  have hy : y ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), closedCell n j := by
    rw [CWComplex.union (C := (univ : Set X))]
    exact mem_univ y
  obtain ⟨n, j, hyj⟩ := mem_iUnion₂.1 hy
  refine ⟨⟨n, j⟩, ?_⟩
  have hconn : IsPreconnected (closedCell (C := (univ : Set X)) n j) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).isPreconnected.image _ (continuousOn n j)
  exact ConnectedComponents.coe_eq_coe'.2
    (hconn.subset_connectedComponent hyj (map_zero_mem_closedCell n j))

/-- An infinite totally disconnected space has infinitely many connected components. -/
theorem infinite_connectedComponents_of_totallyDisconnected [TotallyDisconnectedSpace X]
    [Infinite X] : Infinite (ConnectedComponents X) := by
  refine Infinite.of_injective (fun x : X => (x : ConnectedComponents X)) fun x y h => ?_
  have hxy : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.1 h
  rw [connectedComponent_eq_singleton] at hxy
  exact hxy

end Properties

section Examples

/-- A finite CW structure on the whole of a space is carried along a homeomorphism to a finite
CW structure on the whole of the other space. -/
theorem exists_finite_cwComplex_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y]
    (h : ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X)) (e : X ≃ₜ Y) :
    ∃ _ : CWComplex (univ : Set Y), RelCWComplex.Finite (univ : Set Y) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨cwComplexOfHomeomorph c e, ?_⟩
  have hf : _root_.Finite (Σ n, c.cell n) := finite_cells_of_finite (C := (univ : Set X))
  exact @finite_of_finite_cells Y _ (univ : Set Y) ∅
    (@CWComplex.instRelCWComplex _ _ _ (cwComplexOfHomeomorph c e)) hf

/-- A finite space in which a set is closed as soon as it meets every one-point set in a closed
set has a finite cell structure, with its points as cells of dimension zero. -/
theorem exists_finite_cwComplex_of_points {X : Type*} [TopologicalSpace X] [_root_.Finite X]
    (h : ∀ A : Set X, (∀ x, IsClosed (A ∩ {x})) → IsClosed A) :
    ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X) := by
  refine ⟨cwComplexOfPoints h, ?_⟩
  let _ : CWComplex (univ : Set X) := cwComplexOfPoints h
  apply finite_of_finite_cells
  let f : ((n : ℕ) × cell (univ : Set X) n) → X := fun c => match c with
    | ⟨0, x⟩ => x
    | ⟨_ + 1, x⟩ => PEmpty.elim x
  refine Finite.of_injective f ?_
  rintro ⟨_ | n, x⟩ ⟨_ | m, y⟩ hxy
  · have hxy' : x = y := hxy
    rw [hxy']
  · exact PEmpty.elim y
  · exact PEmpty.elim x
  · exact PEmpty.elim x

/-- A finite space with the indiscrete topology has a finite cell structure. -/
theorem exists_finite_cwComplex_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] [_root_.Finite X] :
    ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X) :=
  exists_finite_cwComplex_of_points fun A _ => by
    rw [IndiscreteTopology.isClosed_iff]
    rcases eq_empty_or_nonempty A with hA | ⟨a, ha⟩
    · exact Or.inl hA
    · right
      by_contra hne
      obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem A).1 hne
      have hcl : IsClosed (A ∩ {a}) := ‹∀ x, IsClosed (A ∩ {x})› a
      rw [IndiscreteTopology.isClosed_iff] at hcl
      rcases hcl with h0 | h1
      · exact (h0 ▸ (⟨ha, rfl⟩ : a ∈ A ∩ {a}) : a ∈ (∅ : Set X))
      · have hb' : b ∈ A ∩ {a} := h1 ▸ mem_univ b
        exact hb hb'.1

/-- The one-point compactification of `ℝⁿ`, the sphere of dimension `n`, has a finite CW
structure, with two cells. -/
theorem _root_.OnePoint.exists_finite_cwComplex (n : ℕ) :
    ∃ _ : CWComplex (univ : Set (OnePoint (Fin n → ℝ))),
      RelCWComplex.Finite (univ : Set (OnePoint (Fin n → ℝ))) :=
  ⟨OnePoint.cwComplex n, CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _⟩

/-- The unit sphere of `ℝⁿ⁺¹` has a finite CW structure. -/
theorem _root_.EuclideanSpace.exists_finite_cwComplex_sphere (n : ℕ) :
    ∃ _ : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  exists_finite_cwComplex_of_homeomorph (OnePoint.exists_finite_cwComplex n)
    (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := Fin n → ℝ) (by simp))

/-- The circle `ℝ / ℤ` has a finite CW structure. -/
theorem _root_.UnitAddCircle.exists_finite_cwComplex :
    ∃ _ : CWComplex (univ : Set UnitAddCircle), RelCWComplex.Finite (univ : Set UnitAddCircle) :=
  ⟨UnitAddCircle.cwComplex, UnitAddCircle.finite_cwComplex⟩

/-- The product of two spaces with finite CW structures has a finite CW structure. -/
theorem exists_finite_cwComplex_prod {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X))
    (hY : ∃ _ : CWComplex (univ : Set Y), RelCWComplex.Finite (univ : Set Y)) :
    ∃ _ : CWComplex (univ : Set (X × Y)), RelCWComplex.Finite (univ : Set (X × Y)) := by
  obtain ⟨cX, hcX⟩ := hX
  obtain ⟨cY, hcY⟩ := hY
  exact ⟨CWComplex.prod X Y, CWComplex.finite_prod⟩

/-- The interval `[-1, 1]` is a subset of the real line with a finite CW structure. -/
theorem exists_finite_cwComplex_Icc :
    ∃ _ : CWComplex (Icc (-1 : ℝ) 1), RelCWComplex.Finite (Icc (-1 : ℝ) 1) :=
  ⟨CWComplex.iccNegOneOne, CWComplex.finite_iccNegOneOne⟩

end Examples

end Topology
