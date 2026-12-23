/-
The block criterion at the level ten: the three-dimensional block of the two disc twists.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistBlock
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistAlgebraTen

/-!
# The three-dimensional block at the level ten

At the level `10` the two disc twists of the standard handlebody generate a finite group on the
two-dimensional block of the links `u` and `v₁ ∪ v₂`.  On the three links `u ∪ v₁`,
`v₁ ∪ v₁' ∪ v₂`, `v₂` the neck twist acts as a full twist of two strands and the bridge twist as
a full twist of three strands, and a product of the two has infinite order
(`QuantumRep.exists_mul_pow_ne_of_twistMatricesThree`).

## Main results

* `QuantumRep.exists_actsWithInfiniteOrder_of_blockIdentities`: if the two twists act on three
  framed links by the matrices of the full twists of two and of three strands, of either
  handedness, and the brackets of the links with three links outside form an invertible matrix,
  then some diffeomorphism of the standard surface acts with infinite order at the level `10`.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

variable {g : ℕ} {ε : ℝ}

/-- **The block criterion at the level ten, from the block identities.**  Let the three framed
links `N i` of the neighbourhood of the standard handlebody be the images of flat links of the
thickened surface, and let the neck twist and the bridge twist act on their classes by the
matrices of the full twists of two and of three strands, each of either handedness, the second
with any entry `s`.  If the Kauffman brackets of the links `N i` with three links outside the
neighbourhood form an invertible matrix and `A⁴` is a primitive tenth root of unity, some
diffeomorphism of the standard surface has no positive power acting trivially on the skeins
modulo the radical. -/
theorem exists_actsWithInfiniteOrder_of_blockIdentities (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) {A : ℂˣ} (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) 10)
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (ho : ((Surface.standardOrientation g).prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) j)
    (hrange : range j ⊆ (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))))
    (hj0 : ∀ p : Surface.standard g, j (p, 0) = p)
    (K : Fin 3 → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Surface.standard g)) × ℝ))
    (hK : ∀ i, shadow (K i) ⊆ univ ×ˢ {0})
    (N : Fin 3 → FramedLink (𝓡 3) (handleNbhd hg ε))
    (hN : ∀ i, Subtype.val '' (N i : Set (handleNbhd hg ε)) = j '' shadow (K i))
    {Ma Mb : Matrix (Fin 3) (Fin 3) ℂ}
    (hMa : Ma = !![(A : ℂ) ^ 8, 0, 0; (A : ℂ) ^ 6 - (A : ℂ) ^ 2, 1, 0; 0, 0, 1] ∨
      Ma = !![(A : ℂ)⁻¹ ^ 8, 0, 0; (A : ℂ)⁻¹ ^ 6 - (A : ℂ)⁻¹ ^ 2, 1, 0; 0, 0, 1])
    (hMb : (∃ s : ℂ, Mb = !![-(A : ℂ) ^ 3, (A : ℂ) ^ 5 - (A : ℂ) ^ 13, 0;
        0, -(A : ℂ) ^ 15, 0; 0, s, -(A : ℂ) ^ 3]) ∨
      ∃ s : ℂ, Mb = !![-(A : ℂ)⁻¹ ^ 3, (A : ℂ)⁻¹ ^ 5 - (A : ℂ)⁻¹ ^ 13, 0;
        0, -(A : ℂ)⁻¹ ^ 15, 0; 0, s, -(A : ℂ)⁻¹ ^ 3])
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
    (L' : Fin 3 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hL' : ∀ k, Disjoint (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))))
    (hdet : (Matrix.of fun k i => SkeinModule.bracket A
      (SkeinModule.unionRight ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) ℂ A
          (N i)))).det ≠ 0) :
    ∃ f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g)),
      ActsWithInfiniteOrder (Surface.standardOrientation g) A f := by
  have ha : (A : ℂ) ≠ 0 := A.ne_zero
  have hUb : IsUnit Mb.det := by
    rcases hMb with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact Matrix.isUnit_det_of_right_inverse (bridgeMatrixThree_mul_inv ha s)
    · exact Matrix.isUnit_det_of_right_inverse (bridgeMatrixThree_mul_inv (inv_ne_zero ha) s)
  refine exists_actsWithInfiniteOrder_of_twistMatrices hg hε hε' hj hinj ho hrange hj0 K hK N hN
    hUb hFa hFb L' hL' hdet ?_
  rcases exists_mul_pow_ne_of_twistMatricesThree hA hMa hMb with h | h
  · exact Or.inl fun m hm => by simpa using h m hm 1
  · exact Or.inr fun m hm => by simpa using h m hm 1

end QuantumRep
