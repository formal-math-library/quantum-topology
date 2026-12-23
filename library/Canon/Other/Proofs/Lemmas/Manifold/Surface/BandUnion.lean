import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Manifold.Surface.AnnularBand

/-!
# A band of one surface as a band of a disjoint union

## Main results

* `Canon.IsAnnularBand.comp_inl`
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Canon

/-- A band of the first surface is a band of the union. -/
lemma IsAnnularBand.comp_inl {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [IsManifold (𝓡 2) ∞ M'] {e : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) : IsAnnularBand (𝓡 2) (Sum.inl ∘ e : ℝ × ℝ → M ⊕ M') where
  contMDiff := ContMDiff.inl.comp he.contMDiff
  periodic x s := congrArg Sum.inl (he.periodic x s)
  injective_mod p q h := he.injective_mod p q (Sum.inl_injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (mdifferentiableAt_inl (I := 𝓡 2) _)
      (he.contMDiff.mdifferentiableAt (by simp))]
    have h := differential_inl (I := 𝓡 2) (M' := M') (e q)
    rw [show mfderiv (𝓡 2) (𝓡 2) (Sum.inl : M → M ⊕ M') (e q) = _ from h]
    exact he.bijective_mfderiv q

end Canon

end
