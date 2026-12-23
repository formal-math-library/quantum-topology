import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Two criteria for maximal cut systems

Disjoint curves with curves crossing one of them once each and missing the others cut a connected
surface to a connected one. A surface embedded in the sphere with connected holes
left out, each reaching the closure of the image, is disconnected by every
embedded circle.

## Main results

* `isCutSystem_of_meetsOnce`;
* `not_isConnected_compl_range_of_planar_holes`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- An embedded circle disconnects a space embedded in the two-sphere when what is left out falls
into connected sets which reach the closure of the image. -/
theorem not_isConnected_compl_range_of_planar_holes {X : Type*} [TopologicalSpace X]
    {e : X → UnitSphere 2} (he : Topology.IsEmbedding e) {ι : Type*}
    {D : ι → Set (UnitSphere 2)} (hD : (range e)ᶜ = ⋃ i, D i)
    (hpre : ∀ i, IsPreconnected (D i)) (hmeet : ∀ i, (D i ∩ closure (range e)).Nonempty)
    {f : Circle → X} (hf : Continuous f) (hi : Injective f) : ¬ IsConnected (range f)ᶜ := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  have hn : e x ∉ range (e ∘ f) := fun ⟨z, hz⟩ => hx ⟨z, he.injective hz⟩
  refine not_isPreconnected_compl_circle_sphere (he.continuous.comp hf) (he.injective.comp hi) hn ?_
  set A := e '' (range f)ᶜ with hA
  have hAK : A = range e \ range (e ∘ f) := by
    rw [range_comp, hA, compl_eq_univ_sdiff, image_sdiff he.injective, image_univ]
  have hApre : IsPreconnected A := h.isPreconnected.image e he.continuous.continuousOn
  have hKc : IsClosed (range (e ∘ f)) := (isCompact_range (he.continuous.comp hf)).isClosed
  have hKe : range (e ∘ f) ⊆ range e := range_comp_subset_range f e
  have hxA : e x ∈ A := ⟨x, hx, rfl⟩
  have hB : ∀ i, IsPreconnected (A ∪ D i) := fun i => by
    obtain ⟨y, hyD, hy⟩ := hmeet i
    have hyK : y ∉ range (e ∘ f) := fun hK =>
      (hD.ge (mem_iUnion.2 ⟨i, hyD⟩) : y ∈ (range e)ᶜ) (hKe hK)
    have hyA : y ∈ closure A := by
      rw [hAK, sdiff_eq, inter_comm]
      exact hKc.isOpen_compl.inter_closure ⟨hyK, hy⟩
    have h1 : IsPreconnected (A ∪ {y}) := hApre.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hyA))
    have h2 := h1.union y (.inr rfl) hyD (hpre i)
    rwa [union_assoc, singleton_union, insert_eq_of_mem hyD] at h2
  have hcover : (range (e ∘ f))ᶜ = ⋃ o : Option ι, o.elim A (fun i => A ∪ D i) := by
    ext v
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hv
      by_cases hve : v ∈ range e
      · exact ⟨none, by rw [Option.elim, hAK]; exact ⟨hve, hv⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hD.le (show v ∈ (range e)ᶜ from hve))
        exact ⟨some i, .inr hi⟩
    · rintro ⟨_ | i, hv⟩ hvK
      · exact (hAK ▸ hv).2 hvK
      · rcases hv with hv | hv
        · exact (hAK ▸ hv).2 hvK
        · exact (hD.ge (mem_iUnion.2 ⟨i, hv⟩) : v ∈ (range e)ᶜ) (hKe hvK)
  rw [hcover]
  refine isPreconnected_iUnion ⟨e x, mem_iInter.2 ?_⟩ ?_
  · rintro (_ | i)
    · exact hxA
    · exact .inl hxA
  · rintro (_ | i)
    · exact hApre
    · exact hB i

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- Disjoint curves of a connected surface with dual curves form a cut system. -/
theorem isCutSystem_of_meetsOnce [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hm : ∀ i, (x i).MeetsOnce (y i))
    (hd : ∀ i j, i ≠ j → Disjoint (x i).range (y j).range) : IsCutSystem x := by
  classical
  have key : ∀ s : Finset (Fin n), IsPreconnected (⋃ i ∈ s, (x i).range)ᶜ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isPreconnected_univ
    | @insert j s hj ih =>
      rw [Finset.set_biUnion_insert, compl_union, inter_comm, ← sdiff_eq]
      refine isPreconnected_diff_of_odd o
        (s.finite_toSet.isClosed_biUnion fun i _ => (x i).isCompact_range.isClosed).isOpen_compl
        ih ?_ ?_ (hm j).1 ⟨0, by rw [(hm j).2]; norm_num⟩
      · rw [subset_compl_iff_disjoint_right, disjoint_iUnion₂_right]
        exact fun i hi => hx fun h => hj (h ▸ hi)
      · rw [subset_compl_iff_disjoint_right, disjoint_iUnion₂_right]
        exact fun i hi => (hd i j fun h => hj (h ▸ hi)).symm
  refine ⟨hx, ?_, by simpa using key Finset.univ⟩
  rw [nonempty_compl]
  intro h
  have hint : interior (⋃ i, (x i).range) = ∅ :=
    interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (x i).toFun)
      (s := fun _ => univ) (by simp) (fun i t _ => ((x i).contMDiff_toFun t).of_le (by simp))
      (by simp [SimpleClosedCurve.range])
  rw [h, interior_univ] at hint
  exact empty_ne_univ hint.symm

end Canon
