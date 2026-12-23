import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.Separating
import Canon.Other.Proofs.Manifold.ThurstonNorm

/-!
# Non-separating components of representing surfaces

A closed surface that represents a non-zero class of a closed connected orientable three-manifold
with torsion-free second homology has a component that does not separate, and the complexity of
the surface bounds the genus of that component.

## Main results

* `Canon.exists_nonseparating_component`
* `Canon.IsSurfaceOfType.isClosedOrientableSurfaceIn`
-/

noncomputable section

open Set Topology

namespace Canon

variable {N : Type} [TopologicalSpace N]

/-- A closed connected surface of a given genus, two-sided in a space, is a closed orientable
surface there and has a fundamental class. -/
theorem IsSurfaceOfType.isClosedOrientableSurfaceIn {Q : Set N} {g : ℕ}
    (hQ : IsSurfaceOfType g 0 Q) (h2 : IsTwoSided Q) :
    IsClosedOrientableSurfaceIn Q ∧ ∃ c, IsFundamentalClass 2 Q c := by
  have := hQ.compactSpace
  have := hQ.connectedSpace
  have hint : manifoldInterior 2 Q = univ := eq_univ_of_forall hQ.mem_manifoldInterior
  exact ⟨⟨⟨inferInstance, hQ.orientable.1.t2Space, hQ.orientable.1.secondCountable, hint⟩,
      hQ.orientable, h2⟩,
    hQ.orientable.exists_isFundamentalClass (manifoldBoundary_eq_empty_iff.2 hint)⟩

/-- A relatively open subset of a two-sided set is two-sided. -/
theorem IsTwoSided.mono {S C : Set N} (h : IsTwoSided S) (hCS : C ⊆ S)
    (hC : IsOpen (Subtype.val ⁻¹' C : Set S)) : IsTwoSided C := by
  obtain ⟨c, hc, hc0⟩ := h
  have hi : IsOpenEmbedding (inclusion hCS) :=
    ⟨IsEmbedding.inclusion hCS, by rwa [range_inclusion]⟩
  exact ⟨c ∘ Prod.map (inclusion hCS) id, hc.comp (hi.prodMap .id), fun x => hc0 (inclusion hCS x)⟩

/-- **A surface representing a non-zero class has a non-separating component**, whose negative
Euler characteristic is at most the complexity of the surface. -/
theorem exists_nonseparating_component [ConnectedSpace N]
    (hN : IsClosedTopologicalManifold 3 N) (ho : IsOrientableManifold 3 N)
    (htf : ∀ (k : ℤ) (x : singularHomology 2 N), k • x = 0 → k = 0 ∨ x = 0)
    {S : Set N} {α : singularHomology 2 N} {c : ℤ} (hS : IsRepresentedBySurface S α)
    (hα : α ≠ 0) (hc : HasThurstonComplexity S c) :
    ∃ (C : Set N) (g : ℕ), IsSurfaceOfType g 0 C ∧ IsTwoSided C ∧ IsConnected Cᶜ ∧
      2 * (g : ℤ) - 2 ≤ c ∧ 0 ≤ c := by
  obtain ⟨-, ⟨hcl, -, h2⟩, k, C, γ, hfam, hγ, hsum⟩ := hS
  obtain ⟨m, D, g, b, hfam', hD, hcD⟩ := hc
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hα)
  obtain ⟨x, hx, hxi⟩ := hfam.2.subset (mem_range_self i)
  have hCi : IsTwoSided (C i) := by
    rw [← hxi]
    refine h2.mono (connectedComponentIn_subset S x) ?_
    obtain ⟨_⟩ := hcl.exists_chartedSpace
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    rw [connectedComponentIn_eq_image hx, Subtype.val_injective.preimage_image]
    exact isOpen_connectedComponent
  obtain ⟨j, hj⟩ := hfam'.2.symm.subset ⟨x, hx, hxi⟩
  have hb : b j = 0 := by
    have hcon : manifoldBoundary 2 (D j) = ∅ := by
      rw [hj]
      exact manifoldBoundary_eq_empty_iff.2 (hγ i).1.interior_eq_univ
    obtain ⟨e⟩ := (hD j).boundaryComponents
    by_contra hne
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.pos_of_ne_zero hne⟩)
    exact (hcon.subset y.2).elim
  have hle : max 0 (-surfaceEulerChar (g j) (b j)) ≤ c :=
    hcD ▸ Finset.single_le_sum (f := fun l => max 0 (-surfaceEulerChar (g l) (b l)))
      (fun l _ => le_max_left _ _) (Finset.mem_univ j)
  refine ⟨C i, g j, hj ▸ hb ▸ hD j, hCi, by_contra fun hsep => hi ?_, ?_,
    (le_max_left _ _).trans hle⟩
  · exact singularHomologyMap_eq_zero_of_separating hN ho htf hCi
      (hxi ▸ isConnected_connectedComponentIn_iff.2 hx) hsep (hγ i)
  · have h1 := (le_max_right _ _).trans hle
    simp only [surfaceEulerChar, hb, Nat.cast_zero] at h1
    omega

end Canon

end
