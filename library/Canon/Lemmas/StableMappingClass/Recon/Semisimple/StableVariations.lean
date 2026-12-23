/-
The stable part of the reconstruction.
-/
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Induction
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StablePart

/-!
# The stable part of the reconstruction

Divisibility at the separating nodes and free generation in large genus give the stable part of
every tangent family.

## Main results

* `StableMappingClass.Recon.hasStableVariations_of_facts`: the stable part.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- **The stable part of every tangent family.** -/
theorem hasStableVariations_of_facts (hM : M.IsDeligneMumford) (H : IntersectionFacts M)
    (hF : PsiGluingFacts M) (hG : ForgetFacts M) (K : KappaFacts M)
    (hfree : ∀ j, ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → IsFreeUpTo M G m j)
    (hdiv : IsNodeDivisible M) (f : Frame F) : HasStableVariations f where
  odd _ _ hΔ hq := tangentVanishesStably_of_odd hfree hΔ hq
  even _ _ hΔ hforget := exists_delta_of_isTangentFamily hM H hF hG K hfree hdiv f hΔ hforget

end StableMappingClass.Recon
