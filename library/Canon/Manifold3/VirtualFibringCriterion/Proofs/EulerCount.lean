/-
The numbers of simplices of a triangulated 3-manifold with toroidal boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.TopManifold.CollarDouble.Consumers
import Canon.Manifold3.ToroidalBoundary
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCountClosed

/-!
# The Euler count of a triangulated 3-manifold

When the boundary of a compact 3-manifold is empty or consists of tori, a
triangulation has as many vertices and triangles together as edges and tetrahedra together: the
double is a closed manifold, whose Euler characteristic is zero as every vertex link of a
triangulation of it is a sphere, and is twice that of the manifold less that of the boundary.

## Main results

* `Manifold3.eulerCharacteristic_eq_zero_of_hasToroidalBoundary`
* `Manifold3.card_simplex_add_eq_of_hasToroidalBoundary`
-/

open Set Topology AlgebraicTopology TopManifold

namespace Manifold3

/-- A compact 3-manifold with empty or toroidal boundary has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero_of_hasToroidalBoundary {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (hbd : HasToroidalBoundary M) :
    eulerCharacteristic M = 0 := by
  have hM : IsTopologicalManifold 3 M := IsTopologicalManifold.of_chartedSpace
  obtain ⟨T⟩ := nonempty_triangulationB hM
  obtain ⟨⟨N₁, hN₁⟩, -⟩ := eulerCharacteristic_eq_card hM T
  set Y := TopManifold.boundary 3 M with hY
  -- the boundary
  obtain ⟨k, ⟨f⟩⟩ := hbd
  have hcircle : IsHomologyFinite Circle 3 :=
    (AlgebraicTopology.isHomologyFinite_sphere 1).of_homeomorph
      Circle.homeomorphEuclideanSphere.symm
  obtain ⟨hT, hT0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hcircle
  obtain ⟨hk, hk0⟩ := hT.fin_prod k
  have hYfin : IsHomologyFinite Y (5 + k) := hk.of_homeomorph f.symm
  have hY0 : eulerCharacteristic Y = 0 := by
    rw [eulerCharacteristic_eq_of_homeomorph f, hk0, hT0, mul_zero]
  -- the double
  let D := (CollarDouble.lift Y (∅ : Set M))ᶜ
  have : CompactSpace ↥(collarDouble Y) := compactSpace_collarDouble_of_eq_boundary (n := 3) hY
  let eD : D ≃ₜ ↥(collarDouble Y) :=
    (Homeomorph.setCongr (eq_univ_of_forall fun _ => not_false)).trans (Homeomorph.Set.univ _)
  have : CompactSpace D := eD.symm.compactSpace
  have hDm : IsClosedManifold 3 D := (isClosedManifold_of_compactSpace
    (exists_chart_collarDouble_of_eq_boundary (n := 3) hY)).of_homeomorph eD.symm
  obtain ⟨-, hD0⟩ := eulerCharacteristic_eq_zero_of_closed
    (isClosedManifold_iff_isTopologicalManifold.1 hDm).1 hDm.boundary_eq_empty
  -- its two pieces
  let U := CollarDouble.upperPiece Y (∅ : Set M)
  let V := CollarDouble.lowerPiece Y (∅ : Set M)
  let eU : ContinuousMap.HomotopyEquiv U M :=
    (CollarDouble.upperPieceHomotopyEquiv Y (∅ : Set M)).trans
      ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M)).toHomotopyEquiv
  let eV : V ≃ₜ U := ((CollarDouble.reflectCompl Y (∅ : Set M)).image U |>.trans
    (Homeomorph.setCongr (CollarDouble.reflectCompl_image_upperPiece Y ∅))).symm
  let eY : ↥((Subtype.val ⁻¹' (∅ : Set M) : Set Y)ᶜ) ≃ₜ Y :=
    (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _)
  let eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V)
      ↥((Subtype.val ⁻¹' (∅ : Set M) : Set Y)ᶜ) :=
    { toFun := ⟨CollarDouble.collarProj Y ∅, CollarDouble.continuous_collarProj Y ∅⟩
      invFun := ⟨fun y => ⟨CollarDouble.equatorCompl Y ∅ y, CollarDouble.equatorCompl_mem Y ∅ y⟩,
        (CollarDouble.continuous_equatorCompl Y ∅).subtype_mk _⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨
        { toFun := CollarDouble.collarSlide Y ∅
          continuous_toFun := CollarDouble.continuous_collarSlide Y ∅
          map_zero_left := fun w => CollarDouble.collarSlide_zero Y ∅ w
          map_one_left := fun w => Subtype.ext (CollarDouble.collarSlide_one Y ∅ w) }⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  let eI' : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Y := eI.trans eY.toHomotopyEquiv
  let N := max N₁ (5 + k)
  have hU := hN₁.of_homotopyEquiv eU
  have hV := hU.of_homeomorph eV.symm
  obtain ⟨-, hsum⟩ := IsHomologyFinite.of_cover U V
    (by rw [(CollarDouble.isOpen_upperPiece Y ∅).interior_eq,
      (CollarDouble.isOpen_lowerPiece Y ∅).interior_eq,
      CollarDouble.upperPiece_union_lowerPiece Y ∅])
    (hU.mono (le_max_left N₁ (5 + k))) (hV.mono (le_max_left N₁ (5 + k)))
    ((hYfin.of_homotopyEquiv eI').mono (le_max_right N₁ (5 + k)))
  rw [hD0, eulerCharacteristic_eq_of_homeomorph eV, eulerCharacteristic_eq_of_homotopyEquiv eU,
    eulerCharacteristic_eq_of_homotopyEquiv eI', hY0] at hsum
  omega

/-- A triangulated compact 3-manifold with empty or toroidal boundary has as many vertices and
triangles together as edges and tetrahedra together. -/
theorem card_simplex_add_eq_of_hasToroidalBoundary {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (hbd : HasToroidalBoundary M) (T : TriangulationB M) :
    Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 2) =
      Fintype.card (T.Simplex 1) + Fintype.card (T.Simplex 3) := by
  have h := (eulerCharacteristic_eq_card IsTopologicalManifold.of_chartedSpace T).2
  rw [eulerCharacteristic_eq_zero_of_hasToroidalBoundary hbd] at h
  omega

end Manifold3
