import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootOfUnityOrder
import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineAlternatingSum
import Canon.Published3.RootSystem.AffineAlternatingSum

/-!
# Alternating sums over the affine Weyl group

The affine Weyl group of a Cartan datum at a root of unity of order `l`, and the alternating sums
over it that give the fusion multiplicities, are the official ones of the Cartan datum whose
symmetrizers have been divided by their greatest common divisor.

## Main results

* `Published3.Links.RootOfUnity.affineWeylGroup_eq`
* `Published3.Links.RootOfUnity.affineAlternatingSum_eq`
-/

namespace Published3.Links.RootOfUnity

variable {I : Type*} [Fintype I] (D : Canon.CartanDatum I) (l : ℕ)

/-- **The affine Weyl groups agree.** -/
theorem affineWeylGroup_eq :
    D.affineWeylGroup l = Published3.RootOfUnity.affineWeylGroup (normalised D) l := by
  refine congrArg Subgroup.closure (Set.ext fun s => ?_)
  constructor
  · rintro ⟨⟨i, k⟩, rfl⟩
    refine ⟨i, k, fun x => ?_⟩
    rw [Canon.CartanDatum.affineSimpleReflection_apply, translationMultiple_eq]
    rfl
  · rintro ⟨i, k, h⟩
    refine ⟨⟨i, k⟩, AffineEquiv.ext fun x => ?_⟩
    rw [h, Canon.CartanDatum.affineSimpleReflection_apply, translationMultiple_eq]
    rfl

/-- **The alternating sums agree**: if `n` gives the multiplicities in a tensor product, their
alternating sum over the orbit of `c` is the official one. -/
theorem affineAlternatingSum_eq {x y : I → ℤ} {n : (I → ℤ) →₀ ℤ}
    (hn : ∀ κ, n κ = (normalised D).tensorMultiplicity x y κ) (c : I → ℤ) :
    D.affineAlternatingSum l c n = Published3.affineAlternatingSum (normalised D) l x y c := by
  rw [Canon.CartanDatum.affineAlternatingSum, Published3.affineAlternatingSum, affineWeylGroup_eq]
  exact finsum_congr fun w => congrArg _ (hn _)

end Published3.Links.RootOfUnity
