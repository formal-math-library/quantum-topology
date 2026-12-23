import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary

/-!
# The rank weight of a surface

The rank weight of a compact surface is the sum over its components of the squares of the ranks of
their first homology with coefficients mod two. It does not see the boundary circles, so it is
what decreases when a surface is cut along an essential arc.

## Main definitions

* `Canon.surfaceRankWeight`

## Main results

* `Canon.surfaceRankWeight_eq_add_of_isClopen`, `Canon.surfaceRankWeight_of_connectedSpace`
* `Canon.IsTopologicalManifoldWithBoundary.two_le_homTwoCard`: a piece with boundary and nontrivial
  group has positive rank.
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The sum over the components of the squares of the logarithms to base two of their
`homTwoCard`. -/
def surfaceRankWeight (X : Type*) [TopologicalSpace X] : ℕ :=
  ∑ᶠ c : ConnectedComponents X, Nat.log 2 (homTwoCard (ConnectedComponents.mk ⁻¹' {c} : Set X)) ^ 2

/-- Homeomorphic surfaces have the same rank weight. -/
theorem surfaceRankWeight_congr (e : X ≃ₜ Y) : surfaceRankWeight X = surfaceRankWeight Y :=
  finsum_connectedComponents_congr (fun Z _ => Nat.log 2 (homTwoCard Z) ^ 2)
    (fun Z _ => Nat.log 2 (homTwoCard Z) ^ 2) (fun _ _ _ _ e => by rw [homTwoCard_congr e]) e

/-- The rank weight is additive over a clopen set and its complement. -/
theorem surfaceRankWeight_eq_add_of_isClopen [CompactSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) {A : Set X} (hA : IsClopen A) :
    surfaceRankWeight X = surfaceRankWeight A + surfaceRankWeight (Aᶜ : Set X) := by
  have := h.finite_connectedComponents
  exact finsum_connectedComponents_eq_add (fun Z _ => Nat.log 2 (homTwoCard Z) ^ 2)
    (fun _ _ _ _ e => by rw [homTwoCard_congr e]) hA

/-- The rank weight of a connected surface is the square of its rank. -/
theorem surfaceRankWeight_of_connectedSpace [ConnectedSpace X] :
    surfaceRankWeight X = Nat.log 2 (homTwoCard X) ^ 2 := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have : Subsingleton (ConnectedComponents X) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    rw [ConnectedComponents.coe_eq_coe']
    simp
  rw [surfaceRankWeight, finsum_eq_single _ (x : ConnectedComponents X)
    (fun c hc => absurd (Subsingleton.elim _ _) hc)]
  congr 2
  exact homTwoCard_congr ((Homeomorph.setCongr (Set.eq_univ_of_forall fun y =>
    (Subsingleton.elim _ _ : ConnectedComponents.mk y = (x : ConnectedComponents X)))).trans
      (Homeomorph.Set.univ X))

/-- A connected compact surface with boundary and nontrivial group has a nontrivial homomorphism
of its group to `ℤ/2`, as the group is free. -/
theorem IsTopologicalManifoldWithBoundary.two_le_homTwoCard {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ConnectedSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (hb : (manifoldBoundary 2 S).Nonempty) (x : S) [Nontrivial (FundamentalGroup S x)] :
    2 ≤ homTwoCard S := by
  have := h.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := h.isFreeGroup_of_manifoldBoundary_nonempty hb x
  have := h.finite_hom x
  obtain ⟨i⟩ : Nonempty (IsFreeGroup.Generators (FundamentalGroup S x)) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact not_subsingleton (FundamentalGroup S x)
      (IsFreeGroup.toFreeGroup (FundamentalGroup S x)).toEquiv.subsingleton
  rw [homTwoCard_eq x]
  refine Finite.one_lt_card_iff_nontrivial.2
    ⟨1, IsFreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 2)), fun he => ?_⟩
  have := DFunLike.congr_fun he (IsFreeGroup.of i)
  rw [IsFreeGroup.lift_of] at this
  rw [MonoidHom.one_apply] at this
  exact absurd this.symm (by decide)

end Canon

end
