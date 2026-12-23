/-
The test of the pairs of the four kinds of vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Dispatcher
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.DistinctVertical
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalPairs
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticePair
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceRefuterValue
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallPair
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalPair

/-!
# Pairs of the four kinds of vertices

Two of the lattice, vertical, horizontal and small kinds are distinct, and each has a test of its
pairs.  These give a test of the pairs of all the kinds.  As the closed pieces have codes of these
kinds, codes of the bordered split pieces give the refuter of the piece problem.

## Main definitions and results

* `LowDimensionalTopology.Refuter.allKindsPair`, `LowDimensionalTopology.Refuter.exists_pieceRefuter_of_split`.
-/

open LowDimensionalTopology.GraphSystems
open LowDimensionalTopology.ListedGroup (sideList treeTest)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- The certificates of the pairs of the sum of two distinct kinds. -/
abbrev SumPairCert (μ μ' : Type) : Type := (μ ⊕ Unit) ⊕ (Unit ⊕ μ')

/-- The certificates of the pairs of the four kinds. -/
abbrev AllPairCert : Type :=
  SumPairCert (SumPairCert (SumPairCert Exact.LatticePairCert Unit) Unit) Unit

/-- **The test of the pairs of all kinds.** -/
def allKindsPair : KindPairTest allKinds allKinds AllPairCert :=
  ((latticePair.sumDistinct verticalPair areDistinct_lattice_vertical).sumDistinct horizontalPairs
    (areDistinct_lattice_horizontal.sum areDistinct_vertical_horizontal)).sumDistinct smallPair
    ((areDistinct_small_lattice.symm.sum areDistinct_small_vertical.symm).sum
      areDistinct_small_horizontal.symm)

/-- **The refuter of the piece problem** from codes of the bordered split pieces. -/
theorem exists_pieceRefuter_of_split
    (hsplit : ∀ x, IsPiece x → sideList x.1 ≠ [] → ¬ IBundle.HasFiniteIndexBoundary x.space →
      ∃ (a : ℕ) (L : List (List ℕ)) (C : PieceCode)
        (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
        (e : pieceGroup x L ≃* listedGroup C.1.toGraphCode.presentation) (κ : List AllCert),
        treeTest x.1 a L = true ∧ C.isStandard = true ∧ IsCodeParity C χ ∧
        IsMirrorParity x L (χ.comp e.toMonoidHom) ∧ allKinds.vertexTest C κ = true) :
    ∃ (κ : Type) (_ : Primcodable κ) (refute : SignQuestion → κ → Bool), Primrec₂ refute ∧
      (∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true → ¬ SignedHomeo x y e) ∧
      ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
        ∃ a, refute ((x, y), e) a = true :=
  exists_pieceRefuter_of_kinds allKindsPair
    (fun _ hx hs z => ClosedSplit.exists_closed_dispatch hx hs z) hsplit

end LowDimensionalTopology.Refuter
