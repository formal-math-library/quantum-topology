import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing
import Canon.StatementNotions.PLHomeoGluing

/-!
# The gluing map on families of homeomorphisms

A piecewise-linear family of homeomorphisms from `X` to `Y` is a simplex of the space of all
homeomorphisms.  We describe the gluing map of the chains on this space by its values on the
simplices.

## Main results

* `PLBlob.Gluing.IsCompatible.homeoChainsMap_eq_iff`
-/

open CategoryTheory Opposite Simplicial
open StatementNotions.ChainPairing

universe w

namespace PLBlob.Gluing.IsCompatible

variable {k : ℕ} {X X' Y Y' : Manifold (k + 1)} {g : Gluing X X'} {g' : Gluing Y Y'}
  {φ : PLHomeo X.boundary.carrier Y.boundary.carrier}
  {φ' : PLHomeo X'.boundary.carrier Y'.boundary.carrier}

open homeoSimplices in
/-- The gluing map is the only chain map that sends each family `σ` of homeomorphisms from `X` to
`Y` to the family `σ'` of homeomorphisms between the glued manifolds with `σ' ∘ g = g' ∘ σ`. -/
theorem homeoChainsMap_eq_iff (K : Type w) [CommRing K] (h : g.IsCompatible g' φ φ')
    (F : homeoChains K X Y φ ⟶ homeoChains K X' Y' φ') :
    h.homeoChainsMap K = F ↔
      ∀ (n : ℕ) (σ : SSet.uliftFunctor.{w}.obj (homeoSimplices X Y φ) _⦋n⦌)
        (σ' : SSet.uliftFunctor.{w}.obj (homeoSimplices X' Y' φ') _⦋n⦌),
        (∀ t x, eval σ'.down t (g.proj x) = g'.proj (eval σ.down t x)) →
          F.f n (simplexChain K σ) = simplexChain K σ' := by
  have key (n : ℕ) (σ : SSet.uliftFunctor.{w}.obj (homeoSimplices X Y φ) _⦋n⦌) :
      ∃ τ, (∀ t x, eval τ.down t (g.proj x) = g'.proj (eval σ.down t x)) ∧
        (h.homeoChainsMap K).f n (simplexChain K σ) = simplexChain K τ := by
    refine ⟨_, fun t => ?_, chainComplexMap_simplexChain K _ σ⟩
    exact h.descend_proj (bijective_eval σ.down t) (eval_incl σ.down t)
  constructor
  · rintro rfl n σ σ' hσ
    obtain ⟨τ, hτ, e⟩ := key n σ
    have : eval τ.down = eval σ'.down := funext fun t => g.proj_surjective.injective_comp_right <|
      funext fun x => (hτ t x).trans (hσ t x).symm
    rw [e, ULift.ext _ _ (ext this)]
  · intro hF
    ext n : 1
    refine ModuleCat.hom_ext (chain_ext K fun σ => ?_)
    obtain ⟨τ, hτ, e⟩ := key n σ
    exact e.trans (hF n σ τ hτ).symm

end PLBlob.Gluing.IsCompatible
