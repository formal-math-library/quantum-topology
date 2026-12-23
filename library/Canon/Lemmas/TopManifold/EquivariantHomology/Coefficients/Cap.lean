/-
Cap products of cochains with values in a ring over the group algebra.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.ClosedDuality
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.NerveCycles

/-!
# Cap products with coefficients

Let `S` be a ring with involution and `ι : ℂ[Γ] → S` a map that respects the involutions.  The cap
product of a twisted cochain with values in `S` is conjugate linear for scalars on the right, so on
combinations of cochains with values in the group algebra it is known from these.

## Main definitions

* `TopManifold.EquivariantHomology.extendCap`: the cap product.

## Main results

* `TopManifold.EquivariantHomology.extendCap_sum`: the cap product of a combination.
* `TopManifold.EquivariantHomology.extendCap_singularChainBoundary`: the formula of Stokes.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank

noncomputable section

namespace TopManifold.EquivariantHomology

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- The formula of Stokes for the cap product with values in the group algebra. -/
theorem capChain_singularChainBoundary (ha : IsGroupCocycle a) {p q : ℕ}
    (w : singularChain X (p + q + 1)) (φ : singularCochain X (MonoidAlgebra ℂ Γ) p) :
    capChain a p q (p + q) (singularChainBoundary X (p + q + 1) w) φ =
      capChain a (p + 1) q (p + q + 1) w (equivariantCoboundary a φ) +
        (-1 : ℤ) ^ p • coverBoundary ℂ a q (capChain a p (q + 1) (p + q + 1) w φ) :=
  coverChain_ext fun ψ => by
    rw [linearCombination_capChain, cupValue_singularChainBoundary ha, map_add, map_zsmul,
      linearCombination_coverBoundary, linearCombination_capChain, linearCombination_capChain]

variable {S : Type} [Ring S] [StarRing S] (ι : MonoidAlgebra ℂ Γ →+* S) {p q n : ℕ}

/-- The cap product of a twisted cochain with values in the ring `S` with a chain. -/
def extendCap (a : singularCochain X Γ 1) (p q n : ℕ) (z : singularChain X n)
    (φ : singularCochain X S p) : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ →₀ S :=
  Finsupp.linearCombination ℤ (fun σ =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op σ)
      (star (φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ)) *
        ι (edgeFromZero a ((backFace q n).toOrderHom 0) σ))) z

variable {ι} (hι : ∀ r, ι (adjointElement r) = star (ι r)) {T : Type} [Fintype T]
  {f : T → singularCochain X (MonoidAlgebra ℂ Γ) p} {u : T → S}
include hι

/-- The cap product of a combination of cochains with values in the group algebra. -/
theorem extendCap_sum (z : singularChain X n) :
    extendCap ι a p q n z (fun σ => ∑ t, ι (f t σ) * u t) =
      ∑ t, star (u t) • extendChain ι (capChain a p q n z (f t)) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [extendCap, capChain]
  | add z z' h h' =>
    simp only [extendCap, capChain, map_add, smul_add, Finset.sum_add_distrib] at h h' ⊢
    rw [h, h']
  | single σ m =>
    simp only [extendCap, capChain, Finsupp.linearCombination_single, map_zsmul, star_sum,
      Finset.sum_mul, Finsupp.single_finsetSum, Finset.smul_sum, extendChain_single, star_mul,
      map_mul, hι, mul_assoc, Finsupp.smul_single, smul_eq_mul, mul_smul_comm]

/-- The formula of Stokes for a combination of cochains with values in the group algebra that is a
cocycle. -/
theorem extendCap_singularChainBoundary (ha : IsGroupCocycle a)
    (h : ∀ c, Finsupp.linearCombination S (fun σ => ∑ t, ι (f t σ) * u t)
      (extendBoundary ι a p c) = 0) (w : singularChain X (p + q + 1)) :
    extendCap ι a p q (p + q) (singularChainBoundary X (p + q + 1) w)
        (fun σ => ∑ t, ι (f t σ) * u t) =
      (-1 : ℤ) ^ p • extendBoundary ι a q
        (extendCap ι a p (q + 1) (p + q + 1) w fun σ => ∑ t, ι (f t σ) * u t) := by
  have h0 : (fun σ => ∑ t, ι (equivariantCoboundary a (f t) σ) * u t) = 0 := funext fun σ => by
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) ((linearCombination_sum_mul
      (fun t σ => ι (f t σ)) u _).symm.trans (h (extendChain ι (Finsupp.single σ 1))))
    rw [extendBoundary_extendChain, linearCombination_extendChain, linearCombination_coverBoundary,
      Finsupp.linearCombination_single, one_smul]
  have h1 := extendCap_sum hι (a := a) (q := q) (f := fun t => equivariantCoboundary a (f t))
    (u := u) w
  rw [h0] at h1
  have h2 : extendCap ι a (p + 1) q (p + q + 1) w (0 : singularCochain X S (p + 1)) = 0 := by
    simp [extendCap, Finsupp.linearCombination_apply]
  simp only [extendCap_sum hι, capChain_singularChainBoundary ha, map_add, smul_add,
    Finset.sum_add_distrib, ← h1, h2, zero_add, map_sum, map_smul, Finset.smul_sum, map_zsmul,
    extendBoundary_extendChain, smul_comm ((-1 : ℤ) ^ p)]

end TopManifold.EquivariantHomology

end
