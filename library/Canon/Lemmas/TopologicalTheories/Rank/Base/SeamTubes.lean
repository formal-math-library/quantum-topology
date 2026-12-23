/-
A twisted class near the seam, read as classes of tubes.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TubeCochain
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.TwistedCup

/-!
# A twisted class as classes of tubes

Let a map carry an open band to the space of a twisted class whose zero set it pulls back into the
cores of disjoint tubes of the band, in each of which the class is an integral class at a group
element.  Then on small simplices of the band the class is the sum of the classes of the tubes,
each at its group element.

## Main results

* `FarTopology.Rank.Base.exists_cover_pullCochain_eq_sum`: the comparison.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology SingularSimplex
open TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank.Base

variable {P M Y : Type} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
  {Γ : Type} [Group Γ] {ι : Type} [Fintype ι]

/-- **The class is the sum of the classes of the tubes** on small simplices. -/
theorem exists_cover_pullCochain_eq_sum {Ψ : C(Y, P)} {b : C(Y, M)} (hb : Function.Injective b)
    (t : ι → C(Circle × ℂ, Y)) (ht : ∀ i, IsOpenEmbedding (t i))
    (hdisj : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))
    {x : singularCochain P (MonoidAlgebra ℂ Γ) 2} {Z : Set P} (hx : IsVanishingOn x Zᶜ)
    (hZ : ∀ y, Ψ y ∈ Z → ∃ i, y ∈ t i '' (univ ×ˢ ({0} : Set ℂ)))
    {g : ι → Γ} {v : ι → singularCochain (Circle × ℂ) ℤ 2} {w : ι → singularCochain M ℤ 2}
    (hxv : ∀ i σ, pullCochain (Ψ.comp (t i)) x σ = MonoidAlgebra.single (g i) ((v i σ : ℤ) : ℂ))
    (hwv : ∀ i, singularCochainMap ℤ ℤ 2 (b.comp (t i)) (w i) = v i)
    (hw : ∀ i, IsVanishingOn (w i) (b '' (t i '' (univ ×ˢ ({0} : Set ℂ))))ᶜ) :
    ∃ 𝒰 : Set (Set Y), (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = univ ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌, (∃ V ∈ 𝒰, ∀ s, toMap σ s ∈ V) →
        pullCochain Ψ x σ = ∑ i, MonoidAlgebra.single (g i)
          (intCochain (w i) ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)) := by
  classical
  set C : Set Y := ⋃ i, t i '' (univ ×ˢ ({0} : Set ℂ))
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_singleton).image (t i).continuous).isClosed
  refine ⟨insert Cᶜ (range fun i => range (t i)), ?_, ?_, ?_⟩
  · rintro V (rfl | ⟨i, rfl⟩)
    exacts [hC.isOpen_compl, (ht i).isOpen_range]
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ C
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨_, mem_insert_of_mem _ ⟨i, rfl⟩, image_subset_range _ _ hi⟩
    · exact ⟨_, mem_insert _ _, hy⟩
  have hoff : ∀ (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌) i,
      (∀ s, toMap σ s ∉ t i '' (univ ×ˢ ({0} : Set ℂ))) →
        MonoidAlgebra.single (g i)
          (intCochain (w i) ((TopCat.toSSet.map (TopCat.ofHom b)).app (op ⦋2⦌) σ)) = 0 := by
    intro σ i h
    rw [isVanishingOn_intCochain (hw i) _ fun s hs => ?_, MonoidAlgebra.single_zero]
    rw [toMap_toSSet_map] at hs
    obtain ⟨y, hy, hys⟩ := hs
    exact h s (hb hys ▸ hy)
  rintro σ ⟨V, rfl | ⟨i, rfl⟩, hσ⟩
  · rw [Finset.sum_eq_zero fun i _ => hoff σ i fun s hs => hσ s (mem_iUnion_of_mem i hs)]
    refine hx _ fun s hs => ?_
    rw [toMap_toSSet_map] at hs
    obtain ⟨i, hi⟩ := hZ _ hs
    exact hσ s (mem_iUnion_of_mem i hi)
  · obtain ⟨τ, rfl⟩ : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (t i))).app (op ⦋2⦌) τ = σ :=
      ⟨ofMap (Rho.liftThrough (ht i).isEmbedding (toMap σ) hσ), ext_toMap fun s => by
        rw [toMap_toSSet_map, toMap_ofMap]
        exact Rho.apply_liftThrough (ht i).isEmbedding _ hσ s⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => hoff _ j fun s hs => ?_]
    · refine (hxv i τ).trans ?_
      rw [← hwv i, singularCochainMap_apply]
      rfl
    · exact disjoint_left.1 (hdisj hj) (image_subset_range _ _ hs) (hσ s)

end FarTopology.Rank.Base

end
