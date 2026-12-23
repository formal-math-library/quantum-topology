/-
The complexity `χ₋` of a surface: homeomorphisms and finite families of pieces.
-/
import Canon.Surface.ChiMinus
import Canon.Lemmas.Surface.DiscType

/-!
# Transport of the complexity `χ₋`

Two tools to show that a space has a complexity (`Surface.HasChiMinus`).

## Main results

* `Surface.HasChiMinus.of_homeomorph`: a space homeomorphic to a surface of complexity `c` has
  complexity `c`.
* `Surface.hasChiMinus_of_fintype`: a space cut into pairwise disjoint open pieces of finite
  type, indexed by any finite type, has the sum of the contributions of the pieces as its
  complexity.
-/

namespace Surface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A space homeomorphic to a compact orientable surface of complexity `c` has complexity
`c`. -/
theorem HasChiMinus.of_homeomorph {c : ℕ} (h : HasChiMinus S c) (e : S ≃ₜ T) :
    HasChiMinus T c := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hc⟩ := h
  refine ⟨k, fun j => e '' C j, g, n, fun j => e.isOpenMap _ (hopen j), fun i j hij => ?_, ?_,
    fun j => (htype j).of_homeomorph (e.image (C j)), hc⟩
  · exact (Set.disjoint_image_iff e.injective).2 (hdisj hij)
  · rw [← Set.image_iUnion, hcover, Set.image_univ, e.surjective.range_eq]

/-- A space cut into pairwise disjoint open pieces that are surfaces of finite type, indexed by a
finite type, has a complexity: the sum of the contributions of the pieces. -/
theorem hasChiMinus_of_fintype {ι : Type*} [Fintype ι] (C : ι → Set S) (g n : ι → ℕ)
    (hopen : ∀ i, IsOpen (C i)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ i, C i = Set.univ) (htype : ∀ i, IsOfType (C i) (g i) (n i) 0) :
    HasChiMinus S (∑ i, chiMinusOfType (g i) (n i)) := by
  let σ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => C (σ j), fun j => g (σ j), fun j => n (σ j),
    fun j => hopen _, fun i j hij => hdisj (σ.injective.ne hij), ?_, fun j => htype _, ?_⟩
  · rw [σ.surjective.iUnion_comp C, hcover]
  · exact (Fintype.sum_equiv σ _ _ fun j => rfl).symm

end Surface
