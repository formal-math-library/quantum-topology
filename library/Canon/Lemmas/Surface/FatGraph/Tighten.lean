/-
Maps which are not tight can be made smaller.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Transfer
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Lemmas.Surface.FatGraph.Slide

/-!
# Tightening

A representative which is not tight has a bundle.  Sliding its vertex leaves out letters of the
images, and the edges without letters left form a forest, which is contracted.  Either darts are
lost or the images get shorter on the same graph, and the growth does not rise; it drops if the
map is irreducible.

* `Surface.FatGraph.exists_isSmaller_of_not_isTight`: the smaller representative.
-/

noncomputable section

open scoped Classical Manifold

namespace Surface

namespace FatGraph

variable {G : FatGraph} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

namespace FatMap.IsBundle

variable {g : FatMap G G} {h : G.Dart} {s₀ : g.Strands}

/-- **A slide which empties no edge** shortens the images on the same graph. -/
theorem exists_shorter (hB : g.IsBundle h s₀) (hr : Represents g f) (hA : g.emptied s₀ = ∅) :
    ∃ g' : FatMap G G, Represents g' f ∧ (∀ d, (g'.word d).Sublist (g.word d)) ∧
      (g'.word s₀.1).length < (g.word s₀.1).length := by
  have hne : ∀ d, g.keptImage s₀ d ≠ [] := fun d e => by
    obtain ⟨x, hx, -⟩ := g.exists_mem_keptImage_notMem s₀ (d := d) (by simp [hA])
    rw [e] at hx
    exact List.not_mem_nil hx
  have hq : ∀ d, ∃ x ∈ (FatMap.id G).word d, g.keptImage s₀ x ≠ [] := fun d =>
    ⟨d, by simp, hne d⟩
  have hw : ∀ d, (hB.slide (FatMap.id G) hq).word d = g.keptImage s₀ d := fun d => by
    rw [hB.slide_word, FatMap.id_word, List.flatMap_singleton]
  refine ⟨hB.slide (FatMap.id G) hq, hr.congr fun F F' hF hF' => ?_,
    fun d => hw d ▸ g.keptImage_sublist s₀ d, hw s₀.1 ▸ g.length_keptImage_lt s₀⟩
  obtain ⟨P, hP⟩ := (FatMap.id G).exists_isBlowUpSpaceMap
  exact (hB.homotopic_slide _ hq hP hF hF').trans
    (hP.homotopic_comp hF (by rw [FatMap.comp_id]; exact hF)).symm

/-- **A slide which empties edges** lives on a graph with fewer darts. -/
theorem exists_fewer (hB : g.IsBundle h s₀) (hr : Represents g f) (hG : G.IsConnected)
    (huniv : ¬ G.IsContractible Set.univ) (hA : (g.emptied s₀).Nonempty) :
    ∃ (G' : FatGraph) (g' : FatMap G' G') (ι : G'.Dart → G.Dart), Represents g' f ∧
      Function.Injective ι ∧ ¬ Function.Surjective ι ∧ (∀ z, ι (G'.τ z) = G.τ (ι z)) ∧
      ∀ z, ((g'.word z).map ι).Sublist (g.word (ι z)) := by
  set A := g.emptied s₀ with hAdef
  have hcon : G.IsContractible A := hr.isContractible_emptied hB
  obtain ⟨G', ι, q, hι, -, hτ, hreal, hqw, hdel⟩ :=
    exists_contraction hG hcon fun e => huniv (e ▸ hcon)
  have hmem : ∀ z, ι z ∈ q.word z ∧ ι z ∉ A := fun z => by
    have : ι z ∈ (q.word z).filter fun x => x ∉ A := by rw [hqw]; exact List.mem_singleton_self _
    simpa using this
  have hq : ∀ z, ∃ d ∈ q.word z, g.keptImage s₀ d ≠ [] := fun z => by
    obtain ⟨x, hx, -⟩ := g.exists_mem_keptImage_notMem s₀ (hmem z).2
    exact ⟨ι z, (hmem z).1, List.ne_nil_of_mem hx⟩
  obtain ⟨g', hw', hhom⟩ := hdel G' (hB.slide q hq) fun z => by
    obtain ⟨x, hx, hxA⟩ := g.exists_mem_keptImage_notMem s₀ (hmem z).2
    rw [hB.slide_word]
    exact ⟨x, List.mem_flatMap.2 ⟨ι z, (hmem z).1, hx⟩, hxA⟩
  have hwz : ∀ z, (g'.word z).map ι = (g.keptImage s₀ (ι z)).filter fun x => x ∉ A := fun z => by
    rw [hw', hB.slide_word, List.filter_flatMap, flatMap_eq_flatMap_filter _
      (fun x => decide (x ∉ A)), hqw, List.flatMap_singleton]
    intro x _ hx
    rw [decide_eq_false_iff_not, not_not] at hx
    exact List.filter_eq_nil_iff.2 fun e he => by
      simpa using (g.mem_emptied_iff s₀).1 hx e he
  refine ⟨G', g', ι, ?_, hι, fun hs => ?_, hτ, fun z => ?_⟩
  · obtain ⟨Φ, qb, hqb₁, hqb₂, hind⟩ := (isRealised_iff q).1 hreal
    refine hr.of_intertwined hind fun P F F' hP hF hF' => ?_
    obtain ⟨M, hM⟩ := (hB.slide q hq).exists_isBlowUpSpaceMap
    have hP' : q.IsBlowUpSpaceMap P := ⟨qb, hqb₁, hqb₂, hP⟩
    exact (hhom F' P M hF' hP' hM).symm.trans (hB.homotopic_slide q hq hP' hF hM)
  · obtain ⟨d, hd⟩ := hA
    obtain ⟨z, rfl⟩ := hs d
    exact (hmem z).2 hd
  · rw [hwz]
    exact List.filter_sublist.trans (g.keptImage_sublist s₀ _)

end FatMap.IsBundle

/-- **Tightening.** A representative on a connected graph which is not contractible and which is
not tight has a smaller one, of smaller growth if it is irreducible. -/
theorem exists_isSmaller_of_not_isTight {g : FatMap G G} (hG : G.IsConnected)
    (huniv : ¬ G.IsContractible Set.univ) (hr : Represents g f) (ht : ¬ g.IsTight) :
    ∃ (G' : FatGraph) (g' : FatMap G' G'), Represents g' f ∧ g'.IsSmaller g ∧
      (g.IsIrreducible → g'.growth < g.growth) := by
  have : Nonempty G.Dart := hG.1
  obtain ⟨h, s₀, hB⟩ := g.exists_isBundle ht
  rcases (g.emptied s₀).eq_empty_or_nonempty with hA | hA
  · obtain ⟨g', hr', hsub, hlt⟩ := hB.exists_shorter hr hA
    have hsub' : ∀ d, ((g'.word d).map id).Sublist (g.word d) := by simpa using hsub
    refine ⟨G, g', hr', ⟨g.growth_le_of_sublist g' Function.injective_id hsub',
      Or.inr ⟨rfl, ?_, id⟩⟩, fun hi => hi.growth_lt_of_sublist g' Function.injective_id
        (fun _ => rfl) hsub' (Or.inr ⟨s₀.1, hlt⟩)⟩
    exact Finset.sum_lt_sum (fun d _ => (hsub d).length_le) ⟨s₀.1, Finset.mem_univ _, hlt⟩
  · obtain ⟨G', g', ι, hr', hι, hns, hτ, hsub⟩ := hB.exists_fewer hr hG huniv hA
    refine ⟨G', g', hr', ⟨g.growth_le_of_sublist g' hι hsub, Or.inl ?_⟩,
      fun hi => hi.growth_lt_of_sublist g' hι hτ hsub (Or.inl hns)⟩
    exact (Nat.card_le_card_of_injective ι hι).lt_of_ne fun e =>
      hns ((Nat.bijective_iff_injective_and_card ι).2 ⟨hι, e⟩).2

end FatGraph

end Surface

end
