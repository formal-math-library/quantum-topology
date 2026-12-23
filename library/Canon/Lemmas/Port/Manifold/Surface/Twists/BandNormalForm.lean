import Canon.Lemmas.Port.Manifold.Surface.Twists.BandDisplacements
import Canon.Lemmas.Port.Manifold.Surface.Twists.LineDisplacement

/-!
# Bands with the same core

Two bands with the same core are carried to one another near it, up to signs of the two
parameters, by a map isotopic to the identity inside any neighbourhood of the core. In particular
a diffeomorphism carrying curves to themselves is isotopic to one which is linear in given bands
about them.

The change of parameters is undone in four steps: a motion along the core, a shear, a stretching
normal to the core, and a displacement which vanishes with its derivative on the core.

## Main results

* `IsAnnularBand.exists_isIsotopicToIdIn_linear`: one pair of bands;
* `exists_isIsotopicToIdIn_linear`: finitely many pairs with disjoint cores;
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : ℝ × ℝ → M} {V : Set M}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The image of a band under a diffeomorphism of manifolds is a band. -/
theorem IsAnnularBand.diffeomorph_comp {f : ℝ × ℝ → N} (hf : IsAnnularBand I f)
    (ψ : N ≃ₘ⟮I, I⟯ M) : IsAnnularBand I (ψ ∘ f) where
  contMDiff := ψ.contMDiff.comp hf.contMDiff
  periodic x s := congrArg ψ (hf.periodic x s)
  injective_mod p q h := hf.injective_mod p q (ψ.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (ψ.contMDiff.mdifferentiable (by simp) _)
      ((hf.contMDiff.mdifferentiable (by simp)) q)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (f q)).bijective.comp (hf.bijective_mfderiv q)

end Port
