import Canon.Lemmas.Manifold.ProductFundamentalCycle
import Canon.Lemmas.Manifold.SignatureDeform

/-!
# The signature of the product with a segment

The product of a segment with a compact oriented manifold with boundary can be deformed into its
boundary, so its signature is zero.

## Main results

* `Manifold.isSignature_icc_prod`: the signature of the product with a segment.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology

noncomputable section

namespace Manifold

/-- **The product of a segment with a compact oriented manifold has signature zero.** -/
theorem isSignature_icc_prod {c d : ℝ} [hcd : Fact (c < d)] {n : ℕ} [NeZero n] {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (𝓡∂ n) ∞ N] (o : Orientation (𝓡∂ 1) (Icc c d)) (o' : Orientation (𝓡∂ n) N) {k : ℕ}
    (hk : 1 + n = 2 * k + 2 * k) : IsSignature k (o.prod o') 0 := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_prod o o' hk
  obtain ⟨s, hs⟩ := exists_isSignature_of_isFundamentalCycle hz
  let r : C(Icc c d × N, Icc c d × N) :=
    ⟨fun p => (⟨c, left_mem_Icc.2 hcd.out.le⟩, p.2), by fun_prop⟩
  have hr : ∀ p, r p ∈ ((𝓡∂ 1).prod (𝓡∂ n)).boundary (Icc c d × N) := fun p => by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    exact Or.inr ⟨Or.inl rfl, mem_univ _⟩
  let F : (ContinuousMap.id (Icc c d × N)).Homotopy r :=
    { toFun := fun q => (⟨(1 - q.1) * q.2.1 + q.1 * c, by
        obtain ⟨⟨s, h0, h1⟩, ⟨t, ht, ht'⟩, x⟩ := q
        constructor <;> nlinarith⟩, q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Prod.ext (Subtype.ext (by simp)) rfl
      map_one_left := fun p => Prod.ext (Subtype.ext (by simp [r])) rfl }
  exact hs.eq_zero_of_homotopy r hr F ▸ hs

end Manifold
