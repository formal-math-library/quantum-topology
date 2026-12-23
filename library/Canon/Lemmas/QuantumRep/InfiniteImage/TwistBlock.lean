/-
The block criterion for the products of the two disc twists of the standard handlebody.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockCriterion
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistProduct

/-!
# The block criterion for products of the two disc twists

The neck twist and the bridge twist of the neighbourhood of the standard handlebody of genus
`g ≥ 2` restrict to Dehn twists of the standard surface.  Let `N i` be finitely many framed
links of the neighbourhood, images of flat links of the thickened surface, on whose classes the
two twists act by matrices `Ma` and `Mb`.  If the brackets of the `N i` with as many links
outside the neighbourhood form an invertible matrix, and no positive power of `Ma * Mb⁻¹`, or
no positive power of `Ma * Mb`, is the identity matrix, then the corresponding product of the
Dehn twists has no positive power acting trivially on the skeins of the thickened surface
modulo the radical.

## Main results

* `QuantumRep.exists_actsWithInfiniteOrder_of_twistMatrices`: the criterion.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

variable {g : ℕ} {ε : ℝ}

/-- **The block criterion for the two disc twists.**  Let the framed links `N i` of the
neighbourhood of the standard handlebody be the images of flat links of the thickened surface,
and let the neck twist and the bridge twist act on their classes by the matrices `Ma` and `Mb`,
the second invertible.  If the Kauffman brackets of the links `N i` with as many links outside
the neighbourhood form an invertible matrix, and no positive power of `Ma * Mb⁻¹`, or no
positive power of `Ma * Mb`, is the identity, then some diffeomorphism of the standard surface
has no positive power acting trivially on the skeins modulo the radical. -/
theorem exists_actsWithInfiniteOrder_of_twistMatrices (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) {A : ℂˣ}
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (ho : ((Surface.standardOrientation g).prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) j)
    (hrange : range j ⊆ (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))))
    (hj0 : ∀ p : Surface.standard g, j (p, 0) = p) {n : ℕ}
    (K : Fin n → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Surface.standard g)) × ℝ))
    (hK : ∀ i, shadow (K i) ⊆ univ ×ˢ {0})
    (N : Fin n → FramedLink (𝓡 3) (handleNbhd hg ε))
    (hN : ∀ i, Subtype.val '' (N i : Set (handleNbhd hg ε)) = j '' shadow (K i))
    {Ma Mb : Matrix (Fin n) (Fin n) ℂ} (hMb : IsUnit Mb.det)
    (hFa : ∀ i, SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (N i)) =
      ∑ k, Ma k i • SkeinModule.mk
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A (N k))
    (hFb : ∀ i, SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (N i)) =
      ∑ k, Mb k i • SkeinModule.mk
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A (N k))
    (L' : Fin n → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hL' : ∀ k, Disjoint (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))))
    (hdet : (Matrix.of fun k i => SkeinModule.bracket A
      (SkeinModule.unionRight ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (N i)))).det ≠ 0)
    (hpow : (∀ m : ℕ, 0 < m → (Ma * Mb⁻¹) ^ m ≠ 1) ∨ ∀ m : ℕ, 0 < m → (Ma * Mb) ^ m ≠ 1) :
    ∃ f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g)),
      ActsWithInfiniteOrder (Surface.standardOrientation g) A f := by
  obtain ⟨⟨F, f, hFo, hFf, hmap⟩, ⟨F', f', hFo', hFf', hmap'⟩⟩ := exists_twistProduct hg hε hε' A
  rcases hpow with h | h
  · refine ⟨f', actsWithInfiniteOrder_of_block hj hinj ho (handleNbhd hg ε) hrange F' hFo' f'
      (fun p q hq => ?_) K hK N hN (Ma * Mb⁻¹) (fun i => ?_) L' hL' hdet h⟩
    · rw [hj0] at hq ⊢
      exact hFf' p q hq
    · rw [hmap', LinearMap.comp_apply]
      refine comp_apply_eq_sum_mul_smul hFa (fun l => ?_) i
      exact apply_eq_sum_inv_smul_of_comp_eq_id hMb
        (SkeinModule.map_comp_map_of_leftInverse (bridgeTwist hg hε hε').symm.contMDiff
          (bridgeTwist hg hε hε').symm.injective
          (preserves_bridgeTwist hg hε hε').diffeomorph_symm
          (bridgeTwist hg hε hε').contMDiff (bridgeTwist hg hε hε').injective
          (preserves_bridgeTwist hg hε hε') (bridgeTwist hg hε hε').symm_apply_apply) hFb l
  · refine ⟨f, actsWithInfiniteOrder_of_block hj hinj ho (handleNbhd hg ε) hrange F hFo f
      (fun p q hq => ?_) K hK N hN (Ma * Mb) (fun i => ?_) L' hL' hdet h⟩
    · rw [hj0] at hq ⊢
      exact hFf p q hq
    · rw [hmap, LinearMap.comp_apply]
      exact comp_apply_eq_sum_mul_smul hFa hFb i

end QuantumRep
