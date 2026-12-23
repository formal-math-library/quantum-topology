/-
The innermost filling for two families of tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.InnermostFilling
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Thick

/-!
# Segments between tori

When the components of the two crossing surfaces are tori, no segment carries the group of one of
them, so a segment returning to its torus gives an innermost filled pinch.

## Main results

* `NormalSurfaces.TorusPosition.exists_innermost_filling_tori`
-/

noncomputable section

open Set Function Topology Filter Canon
open scoped Manifold ContDiff Topology.Homotopy unitInterval

namespace NormalSurfaces.TorusPosition

/-- A path component of a locally path connected set that is injective on fundamental groups is
injective. -/
theorem isPi1Injective_pathComponentIn {X : Type*} [TopologicalSpace X] {S : Set X}
    [LocallyPathConnectedSpace S] (hS : IsPi1Injective S) (s : X) :
    IsPi1Injective (pathComponentIn S s) :=
  hS.of_components_subset pathComponentIn_subset fun y hy z hz => by
    rw [← pathComponentIn_congr hy]
    refine (joinedIn_iff_joined (pathComponentIn_subset hy)
      (connectedComponentIn_subset _ _ hz)).2 ?_
    rw [connectedComponentIn_eq_image (pathComponentIn_subset hy)] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [← pathComponent_eq_connectedComponent] at hw

/-- The path component of `T` at a point of a closed piece holds that closed piece, if it is
compact. -/
theorem closure_piece_subset_component {X : Type*} [TopologicalSpace X] [T2Space X] {S T : Set X}
    {y z : X} (hc : IsCompact (pathComponentIn T y))
    (hz : z ∈ closure (pathComponentIn (T \ S) y)) :
    closure (pathComponentIn (T \ S) y) ⊆ pathComponentIn T z := by
  have h : closure (pathComponentIn (T \ S) y) ⊆ pathComponentIn T y :=
    closure_minimal (fun u hu => hu.mono sdiff_subset) hc.isClosed
  rw [pathComponentIn_congr (h hz)]
  exact h

/-- The loops of a component of `T` that misses `S` lie in its piece. -/
theorem loop_mem_piece {X : Type*} [TopologicalSpace X] {S T : Set X}
    [LocallyPathConnectedSpace T] (hS : IsClosed S) (hT : IsClosed T) {y : X} (hy : y ∈ T \ S)
    (hd : Disjoint (closure (pathComponentIn (T \ S) y)) S) (l : Path y y) (hl : ∀ t, l t ∈ T)
    (t : I) : l t ∈ closure (pathComponentIn (T \ S) y) := by
  let P := pathComponentIn (T \ S) y
  have hclP : closure P ⊆ P := fun x hx =>
    (closure_piece_sdiff hS hT y).le ⟨hx, disjoint_left.1 hd hx⟩
  have hclopen : IsClopen {u | l u ∈ P} := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
    · rw [show P = closure P from subset_closure.antisymm hclP]
      exact isClosed_closure.preimage l.continuous
    · obtain ⟨V, hV, huV, hsub⟩ :=
        exists_isOpen_subset_piece hS (T := T) (pathComponentIn_subset hu)
      filter_upwards [(hV.preimage l.continuous).mem_nhds huV,
        (hS.isOpen_compl.preimage l.continuous).mem_nhds (pathComponentIn_subset hu).2]
        with w hw hw'
      exact JoinedIn.trans hu (hsub ⟨hw, hl w, hw'⟩)
  exact subset_closure (((isClopen_iff.1 hclopen).resolve_left (nonempty_iff_ne_empty.1
    ⟨0, show l 0 ∈ P from l.source.symm ▸ mem_pathComponentIn_self hy⟩)).ge (mem_univ t) :)

variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]

/-- For two families of injective tori, a segment of the second between points of the first with
paths homotopic into it gives a filled pinch that meets the second family in its paired part
alone, if from each way out of the first there is another way back. -/
theorem exists_innermost_filling_tori {M : Type*} [TopologicalSpace M] {ι : X → M} {O : Set M}
    (hι : IsOpenEmbedding ι) (hO : range ι = O) {S T : Set M}
    (o : ManifoldOrientation (𝓡 3) X) (hB : Chartwise.SpheresBoundBalls (univ : Set X))
    (hπ₂ : ∀ x, Subsingleton (π_ 2 X x))
    (hSts : IsTwoSided (ι ⁻¹' S)) (hSc : IsCompact (ι ⁻¹' S))
    (hSint : manifoldInterior 2 (ι ⁻¹' S) = univ) (hSinj : IsPi1Injective (ι ⁻¹' S))
    (hStor : ∀ s ∈ ι ⁻¹' S, Nonempty (pathComponentIn (ι ⁻¹' S) s ≃ₜ Circle × Circle))
    (hTts : IsTwoSided (ι ⁻¹' T)) (hTc : IsCompact (ι ⁻¹' T))
    (hTint : manifoldInterior 2 (ι ⁻¹' T) = univ) (hTinj : IsPi1Injective (ι ⁻¹' T))
    (hTtor : ∀ t ∈ ι ⁻¹' T, Nonempty (pathComponentIn (ι ⁻¹' T) t ≃ₜ Circle × Circle))
    (hback : ∀ s ∈ ι ⁻¹' S, ∀ (y : X) (θ : Path s y), (∀ t : I, t ≠ 0 → θ t ∉ ι ⁻¹' S) →
      ∃ s' ∈ ι ⁻¹' S, ∃ θ' : Path s' y, (∀ t : I, t ≠ 0 → θ' t ∉ ι ⁻¹' S) ∧
        ¬ ∃ η : Path s s', (∀ t, η t ∈ ι ⁻¹' S) ∧ (θ.trans θ'.symm).Homotopic η)
    (C : Crossing S T O)
    (hcirc : ∀ p ∈ S ∩ T ∩ O,
      ∃ γ : C(Circle, M), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ O)
    (hinj : IsPi1Injective (ι ⁻¹' S ∩ ι ⁻¹' T))
    {y₀ : X} (hy₀ : y₀ ∈ ι ⁻¹' T \ ι ⁻¹' S)
    (hne : (closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S).Nonempty)
    (hpaths : ∀ z ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S,
      ∀ z' ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀) ∩ ι ⁻¹' S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (ι ⁻¹' T \ ι ⁻¹' S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ ι ⁻¹' S) ∧ θ.Homotopic η) :
    ∃ (C' : Crossing S T O) (P : C'.Pinch) (f : (S ∩ O : Set M) × ℝ → M),
      P.IsFilling f ∧ P.rim.Nonempty ∧ IsPreconnected ((fun y => (P.pair y : M)) '' P.part) ∧
        f '' P.region ∩ T ⊆ (fun y => (P.pair y : M)) '' P.part := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hSint).locallyPathConnectedSpace
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hTint).locallyPathConnectedSpace
  have hcomp : ∀ t ∈ ι ⁻¹' T, IsCompact (pathComponentIn (ι ⁻¹' T) t) := fun t ht => by
    obtain ⟨e⟩ := hTtor t ht
    exact isCompact_iff_compactSpace.2 e.symm.compactSpace
  refine exists_innermost_filling_ambient hι hO o hB hπ₂ hSts hSc hSint hSinj hTts hTc hTint hTinj
    hback C hcirc hinj ?_ ?_ hy₀ hne hpaths
  · intro y hy z hz s hs _ hK ⟨b, hb, hbK⟩ ⟨δ, hδ⟩
    obtain ⟨eA⟩ := hStor s hs
    have hsub := closure_piece_subset_component (hcomp y hy.1) hz.1
    obtain ⟨eE⟩ := hTtor z (hb.source_mem)
    exact not_exists_loops_into_part_of_torus eA (isPi1Injective_pathComponentIn hSinj s) eE
      hsub ⟨hb, hbK⟩ hK hz.1 (mem_pathComponentIn_self hs)
      ⟨δ, fun l hl => hδ l fun t => pathComponentIn_subset (hl t)⟩
  · intro y₁ hy₁ z hz y hy hd hK ⟨b, hb, hbK⟩ ⟨δ, hδ⟩
    obtain ⟨eA⟩ := hTtor y hy.1
    have hsub := closure_piece_subset_component (hcomp y₁ hy₁.1) hz.1
    obtain ⟨eE⟩ := hTtor z (hb.source_mem)
    exact not_exists_loops_into_part_of_torus eA (isPi1Injective_pathComponentIn hTinj y) eE
      hsub ⟨hb, hbK⟩ hK hz.1 (mem_pathComponentIn_self hy.1)
      ⟨δ, fun l hl => hδ l fun t =>
        loop_mem_piece hSc.isClosed hTc.isClosed hy hd l (fun u => pathComponentIn_subset (hl u)) t⟩

end NormalSurfaces.TorusPosition

end
