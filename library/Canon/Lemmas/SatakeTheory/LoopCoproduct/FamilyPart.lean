/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.TwistedSlice
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseImage

/-!
# The closed subsets of the family of pairs

The products of loops and lattices of a level `L` are the fibre at the origin of a closed subset of
the family of pairs over the line. Its fibre at a point where the roots are apart is the product of
the lattices of level `L` with the jets and the lattices of level `L` again.

## Main definitions

* `SatakeTheory.windowPart`: the products of loops and lattices, on the windows.
* `SatakeTheory.familyPart`: the closed subset of the family.
* `SatakeTheory.splitPart`: its fibre at a point where the roots are apart.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LanglandsStatement LanglandsSatake
  TopologicalSpace
open scoped Polynomial
open Polynomial (X)

noncomputable section

namespace SatakeTheory

attribute [local instance] MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (L N a : ℕ)

/-- The products of loops and lattices of level `L`, on the windows of graphs. -/
def windowPart : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left :=
  (loopProduct ρ L a (N + a)).preimage
    (prod.map (𝟙 _) (graphLattice ρ 0 a) : _ ⟶ torsorProduct ρ a (N + a)).left.continuous

/-- The lattices of level `L` in the windows of the family, where the root of the loops of level `N`
is at the origin and that of the window of level `a` moves. -/
def familyLevel : Closeds (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]).left :=
  let i := familyInclusion ρ (rfl : N + a = N + a) (X ^ N : (k[X])[X])
    (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N)
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _)
  have : IsClosedImmersion i.left := isClosedImmersion_familyInclusion ρ rfl _ _ _ _ _ _
  ⟨i.left '' ((levelLocus ρ L N).preimage
    (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _).left.continuous),
    i.left.isClosedEmbedding.isClosedMap _ (Closeds.isClosed _)⟩

/-- The closed subset of the family of pairs: the loops of the family whose lattice has level `L`,
times the lattices of level `L`. -/
def familyPart :
    Closeds ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left :=
  (familyTorsor ρ a (N + a) N (X : k[X]) ⊓ (familyLevel ρ L N a).preimage
      (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _)).left.continuous).preimage
    (prod.fst :
      (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶ _).left.continuous
    ⊓ (levelLocus ρ L a).preimage (prod.snd ≫ graphLattice ρ 0 a : (graphAmbient ρ a (N + a) ⨯
        baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶ _).left.continuous

/-- The fibre where the roots are apart: the lattices of level `L` with a jet, times those of level
`L`. -/
def splitPart : Closeds
    ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a).left :=
  (levelLocus ρ L N).preimage (prod.fst ≫ prod.fst : (ρ.latticeAmbient N k ⨯
      affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶ _).left.continuous ⊓
    (levelLocus ρ L a).preimage (prod.snd ≫ graphLattice ρ 0 a : (ρ.latticeAmbient N k ⨯
      affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶ _).left.continuous

end SatakeTheory

end
