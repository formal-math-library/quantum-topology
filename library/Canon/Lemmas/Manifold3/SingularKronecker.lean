import Canon.Lemmas.SingularCohomology.LoopClassKronecker
import Canon.Manifold3.RealClass

/-!
# The pairing of real first cohomology and homology is the singular one

For a path-connected space the spaces `H¹(X; ℝ)` and `H₁(X; ℝ)` defined through the fundamental
group are singular cohomology and homology.  These isomorphisms respect the Kronecker pairings.

## Main result

* `Manifold3.kroneckerPairing_eq_singular`.
-/

open scoped TensorProduct

namespace Manifold3

open AlgebraicTopology

universe u

/-- `Manifold3.kroneckerPairing` is the Kronecker pairing of singular cohomology and singular
homology.  For a path-connected space, a singular class of degree one is identified with a
homomorphism on the fundamental group by its values on loops, and `r ⊗ γ`, for a loop `γ` and a real
number `r`, with `r` times the singular homology class of `γ`. -/
theorem kroneckerPairing_eq_singular {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (x₀ : X) (a : singularCohomologyB ℝ X ℝ 1) (β : RealFirstHomology X x₀) :
    kroneckerPairing (singularCohomologyOneEquivHom ℝ X ℝ x₀ a) β =
      singularCohomologyB.kronecker ℝ X ℝ 1 a
        (@Hurewicz.hurewiczLinearEquiv ℝ _ X _ (ModuleCat.of ℝ (ULift.{u} ℝ)) ULift.moduleEquiv _ x₀
          β) := by
  induction β using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add b c hb hc => simp only [map_add, hb, hc]
  | tmul r c =>
    obtain ⟨γ, rfl⟩ : ∃ γ, Additive.ofMul (Abelianization.of γ) = c :=
      QuotientGroup.mk_surjective c.toMul
    rw [Hurewicz.hurewiczLinearEquiv_tmul, map_smul, singularCohomologyB.kronecker_loopClass]
    rfl

end Manifold3
