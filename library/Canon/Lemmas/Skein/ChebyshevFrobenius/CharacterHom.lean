/-
Every character of the fundamental group of a surface is a point of its skein algebra at `A = -1`.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein

/-!
# Characters as points of the skein algebra of a surface at `A = -1`

For a connected oriented surface `S`, every character `r` of a representation of `π₁(S, x₀)` in
`SL₂(ℂ)` gives a homomorphism of algebras from the Kauffman bracket skein algebra of `S` over `ℂ`
at `A = -1` to `ℂ`: on the class of a simple closed curve it is minus the value of `r` on the
elements of the fundamental group represented by the curve.  This is the converse of
`Skein.KCF.exists_character_of_algHom`.

The skein algebra at `A = -1` is the skein algebra of the fundamental group
(`Skein.KCF.exists_algEquiv_groupSkeinAlgebra`), on which a character is evaluated by
`CharacterVariety.GroupSkeinAlgebra.evalCharacter`.  In particular the skein algebra at `A = -1`
is commutative.

## Main results

* `Skein.KCF.exists_algHom_of_mem_characterSet`: the homomorphism to `ℂ` of a character.
* `Skein.KCF.mul_comm_of_neg_one`: the skein algebra of a surface at `A = -1` is commutative.
-/

open scoped Manifold ContDiff
open CharacterVariety

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Characters are points of the skein algebra at `A = -1`.**  Let `S` be a connected oriented
surface.  For every character `r` of a representation of `π₁(S, x₀)` in `SL₂(ℂ)` there is a
homomorphism of algebras `χ` from the skein algebra of `S` over `ℂ` at `A = -1` to `ℂ` which
sends the class of every simple closed curve to `-r g`, for every element `g` of the fundamental
group represented by the curve. -/
theorem exists_algHom_of_mem_characterSet [T2Space S] [ConnectedSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (x₀ : S)
    (r : characterSet (FundamentalGroup S x₀)) :
    ∃ χ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ,
      ∀ γ : C(Circle, S), Function.Injective γ →
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ →
          χ (curveClass o ℂ (-1) (Set.range γ)) = -(r.1 g) := by
  obtain ⟨e, he⟩ := exists_algEquiv_groupSkeinAlgebra hE o x₀
  refine ⟨(GroupSkeinAlgebra.evalCharacter r).comp e.toAlgHom,
    fun γ hinj hsm himm hint g hg => ?_⟩
  rw [AlgHom.comp_apply]
  change GroupSkeinAlgebra.evalCharacter r (e (curveClass o ℂ (-1) (Set.range γ))) = _
  rw [he γ hinj hsm himm hint g hg, map_neg, GroupSkeinAlgebra.evalCharacter_of]

/-- The Kauffman bracket skein algebra of a connected oriented surface over `ℂ` at `A = -1`, with
the stacking product, is commutative: it is isomorphic to the skein algebra of the fundamental
group, which is commutative. -/
theorem mul_comm_of_neg_one [T2Space S] [ConnectedSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (x y : SkeinModule (thickenedOrientation o) ℂ (-1)) : x * y = y * x := by
  obtain ⟨e, -⟩ := exists_algEquiv_groupSkeinAlgebra hE o (Classical.arbitrary S)
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

end Skein.KCF
