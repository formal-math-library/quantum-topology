/-
The isomorphism between plus Heegaard Floer homology and monopole Floer homology: statement.
-/
import Canon.HeegaardFloer.PlusHomology
import Canon.MonopoleFloer.IntegralHomology

/-!
# Heegaard Floer homology and monopole Floer homology

Both theories attach to a closed connected oriented three-manifold and a spin-c structure a module
over the polynomial ring `ℤ[U]`: the plus flavour of Heegaard Floer homology and the “to” flavour
of monopole Floer homology.  Both are given here as relations between the manifold and a module.

## Main statement

* `MonopoleFloer.exists_linearEquiv_isPlusHomology_isCheckHomology`: the two modules are
  isomorphic.
-/

open scoped Manifold ContDiff Polynomial

namespace MonopoleFloer

/-- **The theorem of Kutluhan, Lee and Taubes.**  A closed connected oriented smooth
three-manifold `(Y, o)` with a spin-c structure `s` has a plus Heegaard Floer homology and a “to”
monopole Floer homology with integer coefficients in the summand of `s`, and any two such modules
are isomorphic over `ℤ[U]`.

The spin-c structures enter as classes of vector fields without zeros.  These are the isomorphism
classes of Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.

Catalogue: qt-thm-w-kutluhanleetaubes-isomorphism-between-hf-and-hm
Convention: both groups are relations between the manifold and a module, so their existence is part of the statement; a spin-c structure is a class of nowhere vanishing vector fields, in both theories alike; a plus group needs a diagram strongly admissible for `s` with generators of `s`.
First proved or stated (we believe): Kutluhan, Lee, Taubes (2010–2012), HF=HM I–V. -/
theorem exists_linearEquiv_isPlusHomology_isCheckHomology
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    (∃ A : ModuleCat.{0} ℤ[X], HeegaardFloer.IsPlusHomology o s A) ∧
      (∃ B : ModuleCat.{0} ℤ[X], IsCheckHomology o s B) ∧
      ∀ A B : ModuleCat.{0} ℤ[X], HeegaardFloer.IsPlusHomology o s A → IsCheckHomology o s B →
        Nonempty (A ≃ₗ[ℤ[X]] B) :=
  sorry

end MonopoleFloer
