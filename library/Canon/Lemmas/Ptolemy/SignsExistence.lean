/-
Signs of a triangulation exist, are unique and change with the orientation.
-/
import Canon.Lemmas.Ptolemy.SignPairing

/-!
# Existence and uniqueness of signs

The tetrahedra of an ordered gluing embedded off its vertices in an oriented 3-manifold, in
particular those of a triangulation of a manifold with collapsed boundary, have exactly one tuple of
signs, and the
opposite orientation negates it.

## Main results

* `Ptolemy.existsUnique_hasSigns`, `Ptolemy.existsUnique_hasSigns_complementMap`.
* `Ptolemy.HasSigns.neg_orientation`: the signs of the opposite orientation.
-/

noncomputable section

open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M] [IsManifold I 1 M]
  {τ : Type v} {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), M)}

/-- An ordered gluing embedded in an oriented manifold has exactly one tuple of signs. -/
theorem existsUnique_hasSigns (o : Manifold.Orientation I M) (hord : g.IsOrdered)
    (hι : Topology.IsEmbedding ι) :
    ∃! ε, HasSigns o g ι ε := by
  have hc : ∀ t, ContinuousOn (tetrahedronMap g ι t) openTetrahedron := fun t =>
    (continuousOn_tetrahedronMap g ι t).mono fun _ => mem_domain_of_mem_openTetrahedron
  have hy : (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) ∈ openTetrahedron :=
    fun i => Fin.cases (by norm_num [simplexPoint]) (fun j => by norm_num [simplexPoint]) i
  have h := fun t => Manifold.Orientation.exists_hasLocalSign (by norm_num) o
    isOpen_openTetrahedron (hc t) (injOn_tetrahedronMap hι.injective t) hy
  choose ε hε using h
  exact ⟨ε, ⟨hord, hι, hε⟩, fun ε' hε' => funext fun t => Manifold.Orientation.HasLocalSign.unique
    isOpen_openTetrahedron (hc t) (injOn_tetrahedronMap hι.injective t) hy
    (hε'.sign t) (hε t)⟩

/-- The local sign for the opposite orientation is the negative. -/
theorem hasLocalSign_neg_orientation {o : Manifold.Orientation I M}
    {f : EuclideanSpace ℝ (Fin 3) → M} {y : EuclideanSpace ℝ (Fin 3)} {s : ℤ}
    (h : o.HasLocalSign f y s) : (-o).HasLocalSign f y (-s) := by
  obtain ⟨A, hA, hp⟩ := h
  refine ⟨A, ?_, hp⟩
  rcases hA with ⟨e, hA⟩ | ⟨e, hA⟩
  · refine Or.inr ⟨by rw [e], hA.trans ?_⟩
    exact (neg_neg (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from o.toFun (f y))).symm
  · exact Or.inl ⟨by rw [e, neg_neg], hA⟩

/-- The signs of the opposite orientation are the negatives. -/
theorem HasSigns.neg_orientation {o : Manifold.Orientation I M} {ε : τ → ℤ}
    (h : HasSigns o g ι ε) : HasSigns (-o) g ι (-ε) :=
  ⟨h.isOrdered, h.isEmbedding, fun t => hasLocalSign_neg_orientation (h.sign t)⟩

/-- A triangulation of a manifold with collapsed boundary has exactly one tuple of signs. -/
theorem existsUnique_hasSigns_complementMap {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (g : TetrahedralGluing τ)
    (hord : g.IsOrdered) (h : g.space ≃ₜ BoundaryCollapse N)
    (hcone : BoundaryCollapse.conePoints N ⊆ h '' g.idealVertices) :
    ∃! ε, HasSigns o g (g.complementMap h hcone) ε :=
  existsUnique_hasSigns o hord (g.isEmbedding_complementMap h hcone)

end Ptolemy

end
