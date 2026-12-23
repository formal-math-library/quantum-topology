/-
The numbers of cells of a closed orientable 3-manifold.
-/
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.Duality.Oriented.EulerOdd
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.TopManifold.OrientationChains

/-!
# The numbers of cells of a closed orientable 3-manifold

The Euler characteristic of a closed orientable manifold of odd dimension vanishes, by Poincaré
duality.  So the alternating number of cells of every finite cell structure on a closed
orientable 3-manifold, in any universe, is zero.

## Main results

* `Manifold.eulerCharacteristic_eq_zero_of_isOrientableB`: `χ = 0` for a closed orientable
  manifold of odd dimension, in the lowest universe.
* `Manifold.finsum_neg_one_pow_card_cell_eq_zero`: the alternating number of cells.
-/

universe u

open CategoryTheory AlgebraicTopology Module
open scoped Manifold

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- **The Euler characteristic of a closed orientable manifold of odd dimension is zero.** -/
theorem eulerCharacteristic_eq_zero_of_isOrientableB {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (hor : IsOrientableB I M) {d : ℕ} (hE : finrank ℝ E = d + 1) (hd : Odd (d + 1)) :
    eulerCharacteristic M = 0 := by
  obtain ⟨μ, hgen, hμ⟩ := isOrientableB_iff_exists_isLocallyConsistent.1 hor
  have hchart : ∀ x : M,
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d + 1))), x ∈ e.source := by
    intro x
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1
      BoundarylessManifold.isInteriorPoint
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
    exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ⟨he, Set.mem_univ _⟩⟩
  have hex : ∃ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (d + 1),
      (∀ x, Submodule.span ℤ {μ x} = ⊤) ∧ IsLocallyConsistent ℤ (d + 1) μ := hE ▸ ⟨μ, hgen, hμ⟩
  obtain ⟨μ', hgen', hμ'⟩ := hex
  obtain ⟨O, hO, -⟩ := exists_isOrientation_of_isLocallyConsistent hchart hgen' hμ'
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I M
  exact Oriented.eulerCharacteristic_eq_zero_of_odd hO hd hN

/-- **The alternating number of cells of a closed orientable manifold of odd dimension is
zero**, for every finite cell structure and in any universe. -/
theorem finsum_neg_one_pow_card_cell_eq_zero {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (hor : IsOrientableB I M) {d : ℕ} (hE : finrank ℝ E = d + 1) (hd : Odd (d + 1))
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set M) n) : ℤ) = 0 := by
  obtain ⟨o⟩ := hor
  have : Small.{0} M := small_of_compactSpace_chartedSpace H M
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let cs' : ChartedSpace H (Shrink.{0} M) := h.isLocalHomeomorph.chartedSpace h.surjective
  have hman' : IsManifold I 1 (Shrink.{0} M) :=
    isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph I I 1 h :=
    isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  obtain ⟨o', -⟩ := (Orientation.existsUnique_preserves_of_isLocalDiffeomorph le_rfl o hld
    h.surjective fun x y hxy => ⟨id, h.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, o.preservesAt_id x⟩).exists
  have : BoundarylessManifold I (Shrink.{0} M) := by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [← hld.image_boundary one_ne_zero h.surjective,
      ModelWithCorners.Boundaryless.boundary_eq_empty, Set.image_empty]
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  rw [← Topology.CWComplex.finsum_finrank_singularHomology_univ,
    ← eulerCharacteristic_eq_zero_of_isOrientableB (M := Shrink.{0} M) (I := I) ⟨o'⟩ hE hd,
    eulerCharacteristic_eq_finsum_finrank]
  refine finsum_congr fun k => ?_
  exact congrArg (fun n : ℕ => (-1 : ℤ) ^ k * (n : ℤ))
    (singularHomologyCongr ℤ h k).finrank_eq

end Manifold
