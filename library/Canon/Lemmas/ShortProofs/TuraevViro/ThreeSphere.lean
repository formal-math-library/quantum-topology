/-
The 3-sphere as a triangulated cobordism with corners between empty surfaces.
-/
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Canon.Lemmas.TuraevViro.SphereTriangulation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The triangulated 3-sphere as a cobordism

The boundary of the 4-simplex triangulates `S³`, a cobordism with corners from the empty surface
to itself, so that a value of the state sum maps can be computed on it.

* `ShortProofs.TuraevViroSphere.emptySurface`: the empty surface with its empty triangulation.
* `ShortProofs.TuraevViroSphere.threeSphereCobordism`: the triangulated cobordism.
-/

open scoped Manifold
open BordismB Manifold TriangulationB TuraevViro SphereTriangulation

noncomputable section

namespace ShortProofs.TuraevViroSphere

/-- The empty surface with its empty triangulation. -/
def emptySurface :
    SurfaceTriangulation false
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (Fin.elim0 : Fin 0 → (ClosedOrientedManifold.empty 1).carrier) where
  triangulation := emptyTriangulation _
  smooth _ hs := hs.elim
  marked := Fin.elim0
  simplex_marked j := j.elim0
  closure := emptyClosure _ _ _

/-- No segment of a side is collapsed in `S³`, whose surfaces are empty. -/
theorem not_sameSegment (a b : threeSphere.carrier) : ¬ threeSphere.SameSegment a b :=
  fun ⟨_, _, y, _⟩ => isEmptyElim y

open Geometry.SimplicialComplex in
/-- The boundary of the 4-simplex is a combinatorial 3-manifold with boundary. -/
theorem isManifold_complex (dec : DecidableEq (Fin 5 →₀ ℝ)) :
    @IsCombinatorialManifoldWithBoundary _ _ _ dec
      (onFinsupp (𝕜 := ℝ)
        (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex) 3 := by
  have h : onFinsupp (𝕜 := ℝ)
      (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex =
        stdSimplexBoundary 4 := rfl
  obtain rfl : dec = fun a b => Finsupp.instDecidableEq a b := Subsingleton.elim _ _
  have hm := stdSimplexBoundary.isCombinatorialManifold 2
  exact h ▸ ⟨hm.1, fun v hv => Or.inl (hm.2 v hv)⟩

open Geometry.SimplicialComplex in
/-- Every triangle of the boundary of the 4-simplex lies on two tetrahedra. -/
theorem boundary_complex :
    ((onFinsupp (𝕜 := ℝ)
      (AbstractSimplicialComplex.simplexBoundaryB 3).toPreAbstractSimplicialComplex).boundary
        3).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro t ⟨-, u, hu, -, hcard, w, -, huniq⟩
  obtain ⟨b, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
  have hinj := single_one_injective (ι := Fin 5)
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have key : ∀ b : Finset (Fin 5), b.card = 3 → ∃ x y, x ∉ b ∧ y ∉ b ∧ x ≠ y := by decide
  obtain ⟨x, y, hx, hy, hxy⟩ := key b hcard
  have hface : ∀ z, z ∉ b → (insert z b).image (fun i => Finsupp.single i (1 : ℝ)) = w := by
    intro z hz
    have hc : (insert z b).card = 4 := by rw [Finset.card_insert_of_notMem hz, hcard]
    refine huniq _ ⟨(image_single_mem_faces_onFinsupp _ _).2
        ⟨Finset.insert_nonempty z b, fun h => ?_⟩,
      Finset.image_subset_image (Finset.subset_insert z b), ?_⟩
    · rw [h, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · rw [Finset.card_image_of_injective _ hinj, hc]
  have h := Finset.image_injective hinj ((hface x hx).trans (hface y hy).symm)
  rcases Finset.mem_insert.1 (h ▸ Finset.mem_insert_self x b : x ∈ insert y b) with h' | h'
  · exact hxy h'
  · exact hx h'

/-- The triangulated `S³` as a cobordism with corners between empty surfaces. -/
def threeSphereCobordism : CobordismTriangulation threeSphere emptySurface emptySurface where
  triangulation := threeSphereTriangulation _ not_sameSegment
  relative :=
    { source := Fin.elim0
      target := Fin.elim0
      source_strictMono := fun a => a.elim0
      target_strictMono := fun a => a.elim0
      singleton_mem := (threeSphereTriangulation _ not_sameSegment).singleton_mem
      isManifold := isManifold_complex _
      boundary_faces := fun s => iff_of_false
        (fun h => Set.notMem_empty _ (boundary_complex ▸ h))
        (fun h => h.elim (fun ⟨_, ha, _⟩ => ha.elim) fun ⟨_, ha, _⟩ => ha.elim)
      common_faces := fun a ha => ha.elim
      isOrientation := Eq.mpr
        (congrArg _ (setOf_isPositiveOrdering_threeSphere _ not_sameSegment))
        isOrientation_positiveFacets_three
      source_orientation := fun t => (t 0).elim0
      target_orientation := fun t => (t 0).elim0
      disc_sides := fun j => j.elim0 }
  source_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero
  target_point x := by
    have h : (1 : ℝ) = 0 := x.2.2.symm.trans (Finset.sum_eq_zero fun i _ => i.elim0)
    exact absurd h one_ne_zero

end ShortProofs.TuraevViroSphere
