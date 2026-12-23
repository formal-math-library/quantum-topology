import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LinearGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Recell
import Canon.Lemmas.Published5.StringNet.BoundaryIso
import Canon.Lemmas.Published5.StringNet.SquareCollar

/-!
# Surfaces without squares in moved discs

When finitely many disjoint discs are moved inside themselves, an automorphism of the surface moves
them all. So the surfaces without small squares round the centres of the old discs and of the new
ones are isomorphic, with their collars.

## Main results

* `Published5.StringNet.isSurfaceEmbedding_of_isSurfaceAut`: automorphisms are embeddings.
* `Published5.StringNet.exists_isCollarIso`: the isomorphism of the two surfaces.
-/

open Set Filter Topology Supplements.StringNet
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

namespace Published5.StringNet

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **An automorphism of a surface** is an embedding. -/
theorem isSurfaceEmbedding_of_isSurfaceAut {φ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ) :
    IsSurfaceEmbedding σ σ φ where
  continuous := φ.continuous
  injective := φ.injective
  positive e he e' he' x hx hx' := by
    obtain ⟨g, hg, -, -, hd⟩ := exists_chartDisc (σ := σ) (univ_mem (f := 𝓝 x)) isCompact_unitSquare
      (squareRing (proj 0))
    have hd := hd (AffineMap.id ℝ ℂ) (by simp) fun _ h => h
    obtain ⟨e₀, he₀, h₀⟩ := orientation.exists_chart (proj 0)
    subst hg
    exact (isSurfaceEmbedding_squareRing hd).positive_of_comp he₀ h₀
      ((isSurfaceEmbedding_squareRing (hφ.disc hd)).positive e₀ he₀ e' he' _ h₀ hx') he hx

variable {A : Type} [Finite A] {g h : A → ℂ → S} {R : A → ℂ ≃ₜ ℂ}

/-- **The surfaces without small squares in old and new discs** are isomorphic, with their
collars. -/
theorem exists_isCollarIso (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare))
    (hd' : ∀ a, IsEmbeddedDisc σ univ (h a))
    (hh : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))
    (hR : ∀ a, IsPlaneAut (R a))
    (hgh : ∀ a, ∀ z ∈ collarBox, h a z = g a (R a z)) :
    ∃ φ, IsCollarIso (squareCollars hd hg) (squareCollars hd' hh) φ := by
  have := σ.t2Space
  obtain ⟨φ, hφ, hφg, -⟩ := exists_multiDiscMove hd hg (fun a => (hR a).isSquareMove)
    fun a => (hR a).symm.isSquareMove
  have e a z (hz : z ∈ collarBox) : φ (g a z) = h a z :=
    (hφg a z (centredBox_subset_unitSquare (by norm_num) hz)).trans (hgh a z hz).symm
  have hbox : φ '' (⋃ a, g a '' centredBox squareCentre (1 / 32)) =
      ⋃ a, h a '' centredBox squareCentre (1 / 32) := by
    simp_rw [image_iUnion, ← image_comp]
    exact iUnion_congr fun a => image_congr fun z hz =>
      e a z (centredBox_subset (by norm_num) (by norm_num) hz)
  have hmem x : φ x ∈ holedSurface hd' ↔ x ∈ holedSurface hd := by
    refine not_congr ?_
    rw [← hbox, φ.injective.mem_set_image]
  refine ⟨fun x => ⟨φ x, (hmem x).2 x.2⟩, isSurfaceEmbedding_codRestrict
    ((isSurfaceEmbedding_of_isSurfaceAut hφ).comp (isSurfaceEmbedding_val σ _)) _ _, fun y => ?_,
    fun a x => Subtype.ext (e a _ (squareRing_mem_centredBox_iff.2 ?_))⟩
  · exact ⟨⟨φ.symm y, (hmem _).1 (by simp)⟩, Subtype.ext (φ.apply_symm_apply y)⟩
  · linarith [(ringRadius_mem x.2).2]

end Published5.StringNet
