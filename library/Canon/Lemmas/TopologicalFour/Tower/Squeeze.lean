import Canon.Lemmas.TopologicalFour.Tower.Ends
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Squeezing the components of a stage

Finitely many homeomorphisms with pairwise disjoint supports combine into one.  So if each of
finitely many compact sets can be moved into a small open set by a homeomorphism supported in its
own open region, one homeomorphism moves all of them, and a compact neighbourhood of their union
goes with them: that neighbourhood is the next stage of the squeezed tower, each of its components
being small.

## Main statements

* `TopologicalFour.exists_homeomorph_of_disjoint_supports`: the combined homeomorphism;
* `TopologicalFour.exists_squeeze`: the squeezed compact neighbourhood.
-/

open Metric Set Topology

namespace TopologicalFour

/-- Finitely many homeomorphisms, each fixing the points outside its own member of a pairwise
disjoint family, combine into one. -/
theorem exists_homeomorph_of_disjoint_supports {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {U : ι → Set α} (hU : Pairwise (Function.onFun Disjoint U)) (h : ι → α ≃ₜ α)
    (hh : ∀ i x, x ∉ U i → h i x = x) :
    ∃ H : α ≃ₜ α, (∀ i, EqOn H (h i) (U i)) ∧ ∀ x, x ∉ ⋃ i, U i → H x = x := by
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ H : α ≃ₜ α,
      (∀ i ∈ s, EqOn H (h i) (U i)) ∧ ∀ x, x ∉ ⋃ i ∈ s, U i → H x = x by
    obtain ⟨H, h₁, h₂⟩ := this Finset.univ
    exact ⟨H, fun i => h₁ i (Finset.mem_univ i), fun x hx => h₂ x (by simpa using hx)⟩
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨.refl α, by simp, fun x _ => rfl⟩
  | cons a s ha ih =>
    obtain ⟨H, h₁, h₂⟩ := ih
    have hfix : ∀ x ∈ U a, H x = x := fun x hx => h₂ x fun hx' => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
      exact (hU fun e : i = a => ha (e ▸ hi)).notMem_of_mem_left hxi hx
    refine ⟨H.trans (h a), fun i hi x hx => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_cons.mp hi with rfl | hi
      · simp [hfix x hx]
      · have hxa : h i x ∉ U a := by
          have hne : i ≠ a := fun e => ha (e ▸ hi)
          by_contra hmem
          by_cases hxi : h i x ∈ U i
          · exact (hU hne).notMem_of_mem_left hxi hmem
          · exact hxi (((h i).injective (hh i _ hxi)).symm ▸ hx)
        simpa [h₁ i hi hx] using hh a _ hxa
    · simp only [Finset.mem_cons, mem_iUnion, exists_prop, not_exists, not_and] at hx
      have hs : x ∉ ⋃ i ∈ s, U i := by simpa using fun i hi => hx i (.inr hi)
      simpa [h₂ x hs] using hh a x (hx a (.inl rfl))

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- If each of finitely many compact sets is moved into a small open set inside its own region by
a homeomorphism supported there, then one homeomorphism supported in the regions moves a compact
neighbourhood of each into that small set, and every component of the union of the moved
neighbourhoods is small. -/
theorem exists_squeeze {ι : Type*} [Finite ι] {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hU : Pairwise (Function.onFun Disjoint U)) {G W : ι → Set X} (hG : ∀ i, IsCompact (G i))
    (hGU : ∀ i, G i ⊆ U i) (h : ι → X ≃ₜ X) (hh : ∀ i x, x ∉ U i → h i x = x)
    (hWo : ∀ i, IsOpen (W i)) (hGW : ∀ i, h i '' G i ⊆ W i) {r : ℝ}
    (hball : ∀ i, ∃ c, W i ⊆ closedBall c r) :
    ∃ (H : X ≃ₜ X) (V : ι → Set X), (∀ x, x ∉ ⋃ i, U i → H x = x) ∧ (∀ i, IsCompact (V i)) ∧
      (∀ i, G i ⊆ interior (V i) ∧ V i ⊆ U i ∧ H '' V i ⊆ W i ∩ U i) ∧
      ∀ x ∈ H '' ⋃ i, V i, diam (connectedComponentIn (H '' ⋃ i, V i) x) ≤ 2 * r := by
  obtain ⟨H, h₁, h₂⟩ := exists_homeomorph_of_disjoint_supports hU h hh
  have hopen : ∀ i, IsOpen (U i ∩ H ⁻¹' (W i ∩ U i)) := fun i =>
    (hUo i).inter (((hWo i).inter (hUo i)).preimage H.continuous)
  have hsub : ∀ i, G i ⊆ U i ∩ H ⁻¹' (W i ∩ U i) := fun i x hx => by
    refine ⟨hGU i hx, ?_⟩
    rw [mem_preimage, h₁ i (hGU i hx)]
    refine ⟨hGW i (mem_image_of_mem _ hx), ?_⟩
    by_contra hn
    exact hn (((h i).injective (hh i _ hn)).symm ▸ hGU i hx)
  choose V hVc hGV hVU using fun i => exists_compact_between (hG i) (hopen i) (hsub i)
  have himage : ∀ i, H '' V i ⊆ W i ∩ U i := fun i =>
    image_subset_iff.mpr fun x hx => (hVU i hx).2
  refine ⟨H, V, h₂, hVc, fun i => ⟨hGV i, fun x hx => (hVU i hx).1, himage i⟩, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_connectedComponentIn_subset (K := fun i => H '' V i)
    (fun i => ((hVc i).image H.continuous).isClosed)
    (fun i j hij => (hU hij).mono ((himage i).trans inter_subset_right)
      ((himage j).trans inter_subset_right))
    (image_iUnion.subset) hx
  obtain ⟨c, hc⟩ := hball i
  have hW : connectedComponentIn (H '' ⋃ i, V i) x ⊆ closedBall c r :=
    hi.trans ((himage i).trans (inter_subset_left.trans hc))
  exact (diam_mono hW isBounded_closedBall).trans
    (diam_closedBall ((dist_nonneg (x := x) (y := c)).trans (hW (mem_connectedComponentIn hx))))

end TopologicalFour
