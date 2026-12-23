/-
The closed model surface less parametrised discs.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact

/-!
# The closed model less discs

The closed model surface has infinitely many points, so any finite number of disjoint discs fits
in it, and the complement of the open unit discs of `n` disjoint parametrised planes is a surface
of type `(g, n, 0)`.

## Main results

* `StableMappingClass.Closing.isOfType_compl_discs`: the type of the complement.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Closing

/-- The closed model surface is infinite. -/
theorem infinite_closedModel (g : ℕ) : Infinite (Canon.HandlebodyProfile.Surface g) := by
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  exact Infinite.of_injective (fun z => e.symm (Surface.circleStandard g z))
    (e.symm.injective.comp (Surface.injective_circleStandard g))

/-- **The closed model of genus `g` less `n` discs has type `(g, n, 0)`.** -/
theorem isOfType_compl_discs {g n : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2) → Canon.HandlebodyProfile.Surface g}
    (hP : ∀ i, IsOpenEmbedding (P i))
    (hd : Pairwise fun i j => Disjoint (range (P i)) (range (P j))) :
    Surface.IsOfType ↥(⋃ i, P i '' ball 0 1)ᶜ g n 0 := by
  obtain ⟨h⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  refine ⟨fun i => h ∘ P i, ∅, fun i => h.isOpenEmbedding.comp (hP i), fun i j hij => ?_,
    fun i => by simp, rfl, ⟨h.subtype fun x => ?_⟩⟩
  · simp only [image_comp]
    exact (disjoint_image_iff h.injective).2
      ((hd hij).mono (image_subset_range _ _) (image_subset_range _ _))
  · simp [h.injective.eq_iff]

end StableMappingClass.Closing
