import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CellFamily
import Canon.Published3.Convex.FaceChain

/-!
# Points with weights on faces

The proofs name the faces of polytopes by labels and by their sets of corners, and place the weights
on labels at the mean of the centres of the faces. This is the official point with these weights.

## Main results

* `Published3.Links.ChainPoint.centreOf_eq_polytopeCentre`
* `Published3.Links.ChainPoint.chainPoint_eq`
-/

open NormalSurfaces

namespace Published3.Links.ChainPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The centre of the corners of a polytope is the centre of the polytope. -/
theorem centreOf_eq_polytopeCentre {F : Set E} {C : Finset E} (h : F.extremePoints ℝ = C) :
    Retriangulate.centreOf C = polytopeCentre F := by
  rw [polytopeCentre, h, Set.ncard_coe_finset, finsum_mem_coe_finset, Finset.smul_sum]
  rfl

/-- **The point with given weights on faces.**  Let the polytopes of the set `𝒜` be numbered by
`e`, and let `f` give their sets of corners. Then the weights `w` have the same point. -/
theorem chainPoint_eq {A : Type*} [Fintype A] {𝒜 : Set (Set E)} (e : A ≃ 𝒜) {f : A → Finset E}
    (h : ∀ a, (e a : Set E).extremePoints ℝ = f a) (w : 𝒜 → ℝ) :
    Retriangulate.chainPoint f (w ∘ e) = chainPoint w := by
  rw [chainPoint, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Retriangulate.chainPoint]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (centreOf_eq_polytopeCentre (h a))

end Published3.Links.ChainPoint
