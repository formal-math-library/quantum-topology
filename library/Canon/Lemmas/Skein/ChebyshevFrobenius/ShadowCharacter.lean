/-
Homomorphisms from the skein algebra of a surface at `A = -1` to `ℂ` are characters.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein

/-!
# The points of the skein algebra of a surface at `A = -1`

For a connected oriented surface `S`, every homomorphism of algebras from the Kauffman bracket
skein algebra of `S` over `ℂ` at `A = -1` to `ℂ` is given by a character of a representation of
`π₁(S, x₀)` in `SL₂(ℂ)`: on the class of a simple closed curve it is minus the value of the
character on the elements represented by the curve.

The skein algebra at `A = -1` is the skein algebra of the fundamental group
(`Skein.KCF.exists_algEquiv_groupSkeinAlgebra`), and the homomorphisms from the skein algebra of a
group to `ℂ` are the evaluations at its characters, by Helling's theorem
(`CharacterVariety.GroupSkeinAlgebra.exists_eq_evalCharacter`).

## Main results

* `Skein.KCF.exists_character_of_algHom`: the character of a homomorphism to `ℂ`.
-/

open scoped Manifold ContDiff
open CharacterVariety

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The points of the skein algebra at `A = -1` are characters.**  Let `S` be a connected
oriented surface.  For every homomorphism of algebras `χ` from the skein algebra of `S` over `ℂ`
at `A = -1` to `ℂ` there is a character `r` of a representation of `π₁(S, x₀)` in `SL₂(ℂ)` such
that `χ` sends the class of every simple closed curve to `-r g`, for every element `g` of the
fundamental group represented by the curve. -/
theorem exists_character_of_algHom [T2Space S] [ConnectedSpace S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (x₀ : S)
    (χ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ) :
    ∃ r ∈ characterSet (FundamentalGroup S x₀),
      ∀ γ : C(Circle, S), Function.Injective γ →
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ →
          χ (curveClass o ℂ (-1) (Set.range γ)) = -(r g) := by
  obtain ⟨e, he⟩ := exists_algEquiv_groupSkeinAlgebra hE o x₀
  obtain ⟨r, hr⟩ := GroupSkeinAlgebra.exists_eq_evalCharacter (χ.comp e.symm.toAlgHom)
  refine ⟨r.1, r.2, fun γ hinj hsm himm hint g hg => ?_⟩
  have h1 : χ (curveClass o ℂ (-1) (Set.range γ)) =
      (χ.comp e.symm.toAlgHom) (e (curveClass o ℂ (-1) (Set.range γ))) := by
    rw [AlgHom.comp_apply]
    exact congrArg χ (e.symm_apply_apply _).symm
  rw [h1, hr, he γ hinj hsm himm hint g hg, map_neg, GroupSkeinAlgebra.evalCharacter_of]

end Skein.KCF
