/-
The numbers of simplices of a triangulated closed 3-manifold.
-/
import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Manifold3.VirtualFibringCriterion.Proofs.TriangulationExists
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount

/-!
# The Euler characteristic of a closed 3-manifold

A closed 3-manifold has Euler characteristic zero: it has a triangulation, whose signed count of
simplices vanishes because every vertex link is a sphere.

## Main results

* `Manifold3.eulerCharacteristic_eq_card`
* `Manifold3.eulerCharacteristic_eq_zero_of_closed`
-/

open Set Topology AlgebraicTopology TopManifold

namespace Manifold3

/-- The Euler characteristic of a triangulated 3-manifold is the alternating sum of the numbers
of its simplices. -/
theorem eulerCharacteristic_eq_card {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : IsTopologicalManifold 3 X) (T : TriangulationB X) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X =
      Fintype.card (T.Simplex 0) - Fintype.card (T.Simplex 1) + Fintype.card (T.Simplex 2) -
        Fintype.card (T.Simplex 3) := by
  let _ := T.cwComplex
  have : RelCWComplex.Finite (univ : Set X) :=
    CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _
  have hcell : ∀ n, Nat.card (RelCWComplex.cell (univ : Set X) n) = Fintype.card (T.Simplex n) :=
    fun n => (Nat.card_congr Equiv.ulift).trans Nat.card_eq_fintype_card
  have hzero : ∀ n, 4 ≤ n → Fintype.card (T.Simplex n) = 0 := fun n hn =>
    Fintype.card_eq_zero_iff.2 ⟨fun s => by
      obtain ⟨t, -, htc, hst⟩ := Export.exists_tetrahedron_of_triangulation T hX.toOther s.2.1
      have := Finset.card_le_card hst
      rw [s.2.2, htc] at this
      omega⟩
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_cwComplex (univ : Set X)
  refine ⟨⟨N, hN.of_homeomorph (Homeomorph.Set.univ X)⟩, ?_⟩
  rw [eulerCharacteristic, show (fun n : ℕ => (-1 : ℤ) ^ n * ((bettiNumber n X).toNat : ℤ)) =
      fun n => (-1 : ℤ) ^ n * (Module.finrank ℤ _ : ℤ) from funext fun n => by
        rw [toNat_bettiNumber], CWComplex.finsum_finrank_singularHomology_univ,
    finsum_eq_sum_of_support_subset (s := Finset.range 4)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hcell]
    ring
  · intro n hn
    simp only [Function.mem_support, hcell] at hn
    simp only [Finset.coe_range, mem_Iio]
    by_contra h
    exact hn (by rw [hzero n (not_lt.1 h)]; simp)

/-- A closed 3-manifold has homology of finite type and Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero_of_closed {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : IsTopologicalManifold 3 X) (hb : TopManifold.boundary 3 X = ∅) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X = 0 := by
  have := hX.t2Space
  obtain ⟨T⟩ := nonempty_triangulationB hX
  obtain ⟨hN, h⟩ := eulerCharacteristic_eq_card hX T
  refine ⟨hN, ?_⟩
  have hb' : Canon.manifoldBoundary 3 X = ∅ := hX.boundary_eq_other ▸ hb
  have h1 := (Export.otherTriangulation T).card_edgeFaces_eq_add hX.toOther hb'
  have h2 := (Export.otherTriangulation T).card_triangleFaces_eq hX.toOther hb'
  have hk : ∀ k, ((Export.otherTriangulation T).simplicesOfDim k).card =
      Fintype.card (T.Simplex k) := fun k => by
    classical
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun s => by
      simp [Canon.Triangulation.simplicesOfDim])
  rw [h, ← hk, ← hk, ← hk, ← hk, h1, h2]
  push_cast
  ring

end Manifold3
