/-
Goldman's bracket on a closed surface of genus at least two comes from his symplectic form.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.AbsolutelyIrreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Density
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.FirstVariation
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Irreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.PoissonStructure

/-!
# The crossing formula and the symplectic form on closed surfaces

On a closed oriented surface of genus at least two a Poisson structure on the ring of `SL₂(ℂ)`
characters has the values of the crossing formula exactly when, at every irreducible representation,
it is the Poisson bracket of the symplectic form that Goldman defines by the cup product.

## Main results

* `Supplements.isGoldmanBracket_iff_isBracketAt`.
-/

open ComparisonTheorems.GoldmanBracket CharacterVariety Goldman Matrix
open scoped Manifold ContDiff

namespace Supplements

/-- **The crossing formula and the symplectic form.**  On a closed oriented surface of genus at
least two a Poisson structure on the invariant functions satisfies the crossing formula exactly when
at every irreducible representation its value is that of the Poisson bracket of Goldman's symplectic
form. -/
theorem isGoldmanBracket_iff_isBracketAt {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) (x : S) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) {c : ℂ} (hc : c ≠ 0)
    (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup S x))) :
    IsGoldmanBracket o x c P ↔ ∀ a b ρ,
      IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) →
        IsBracketAt o x c ρ a b ((P.bracket a b).1 ρ) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  replace e := (MulEquiv.inv' (FundamentalGroup S x)).trans e
  have hI := fun ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ =>
    isAbsolutelyIrreducible_toGL_iff ρ
  exact isGoldmanBracket_iff_of_isBracketAt o hS (one_le_two.trans hg) hc
    (I := {ρ | IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)})
    (fun f hf h => eq_zero_of_forall_irreducible_fundamentalGroup hS hg x hf fun ρ hρ =>
      h ρ ((hI ρ).2 hρ)) (fun _ => id)
    (fun ρ hρ => ⟨firstVariation_injective ρ, firstVariation_surjective e fun X hX =>
      exists_smul_one_of_commute ((hI ρ).1 hρ) hX⟩) P

end Supplements
