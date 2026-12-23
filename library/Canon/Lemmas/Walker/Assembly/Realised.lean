/-
The invariants of the rational homology spheres that have a Heegaard splitting with given words.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Manifold3.Heegaard
import Canon.Manifold3.RationalHomologySphere

/-!
# Invariants of the manifolds with given words

## Main definition

* `ComparisonTheorems.Walker.WordPair.IsRealised lam W v`: some rational homology sphere with a splitting
  with the words `W` has the invariant `v`.
-/

open scoped Manifold

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- Some oriented rational homology sphere that has a Heegaard splitting with the words `W` has the
invariant `v`. -/
def WordPair.IsRealised (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ) (W : WordPair g) (v : ℚ) : Prop :=
  ∃ (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (W₁ W₂ : Set M.carrier),
    Manifold3.IsHeegaardSplitting g W₁ W₂ ∧ HasWords M.orientation W₁ W₂ W.u W.v ∧ lam M hM = v

end ComparisonTheorems.Walker
