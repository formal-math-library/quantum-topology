import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.LiftedGrid
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.CocycleVanishing
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.GridSum
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Null

/-!
# A large cut from an essential square

In an orientable 3-manifold a square over a covered polyhedron, constant on its border and not
null-homotopic in the simply connected covering, gives a large cut: otherwise the integral cycle
of a simplicial approximation is the boundary of a finite chain of lifted tetrahedra, and the
approximation is null-homotopic.
-/

open Set Topology Geometry Canon.PiTwo
open scoped Manifold Classical Topology.Homotopy

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- A square over the interior of a covered polyhedron which is essential in the simply connected
covering of an orientable 3-manifold gives a large cut. -/
theorem IsCoveredPolyhedron.exists_isLargeCut [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : IsCoveredPolyhedron p K K₂ ρ coord)
    (hM : IsOrientableManifold 3 M) {C : Set M}
    (hC : C ⊆ ρ '' (K.space \ plBoundary 3 K.space))
    (hCs : ∀ s ∈ K.faces, (ρ '' convexHull ℝ (s : Set E) ∩ C).Nonempty →
      Disjoint (convexHull ℝ (s : Set E)) (plBoundary 3 K.space))
    {z : X} (u : Ω^ (Fin 2) X z) (hu : ∀ y, p (u y) ∈ C)
    (hne : ¬ GenLoop.Homotopic u GenLoop.const) : ∃ A, IsLargeCut p K ρ A := by
  by_contra hno
  obtain ⟨φ, hφ⟩ := @exists_weightMap M X E _ _ _ _ _ p K K₂ ρ coord h ⟨z⟩
  obtain ⟨n, g, v₀, x₀, F, hn, hv₀, hbd, hg, hgout, hF, hnull⟩ :=
    h.exists_gridApproximation hφ (hC.trans (image_mono sdiff_subset)) hCs u hu
  obtain ⟨P, hP⟩ := exists_tetrahedralOrientation hM h.finite_K
    (h.isPLMapOn.1.mono h.space_subset) (h.injOn.mono h.space_subset)
  refine hne (hnull (genLoop_homotopic_const (faces := liftedFaces p K ρ)
    (fun s hs t ht htne ↦ down_closed hs ht htne)
    (fun s hs _ ↦ h.continuousOn_weightMap hφ hs) hn hg hv₀ hbd F hF fun A _ H hH ↦ ?_))
  refine h.sum_eq_zero_of_not_isLargeCut hP (fun t ↦ g ∘ gridCorner t)
    (fun t _ ↦ ⟨hg t, fun i ↦ hgout _⟩) (fun f hf ↦ ?_) hno hH
  refine sum_gridCorner_edges (f := fun a b ↦ f (g a) (g b)) (fun a b ↦ hf _ _) fun a b ha hb ↦ ?_
  have := hf v₀ v₀
  rw [hbd a ha, hbd b hb]
  omega

end Canon.SphereTheorem
