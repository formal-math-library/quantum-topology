/-
The refuter of the piece problem from the kinds of vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.KindTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.BundlePairs
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Cover
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossTests
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceRefuter
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitWitness

/-!
# The refuter of the piece problem from tests of vertices

Two kinds of vertices that are distinct give, with their tests of pairs, a test of the pairs of
their sum.  Tests of the kinds of vertices and of their pairs and codes for the closed and the
bordered split pieces give the refuter of the piece problem: closed pieces without sides are
compared by their groups, interval bundles by their codes, and the kinds are told apart by the
involutions of their mirror groups.

## Main definitions and results

* `LowDimensionalTopology.Refuter.KindPairTest.sumDistinct`.
* `LowDimensionalTopology.Refuter.exists_pieceRefuter_of_kinds`.
-/

open LowDimensionalTopology.GraphSystems
open LowDimensionalTopology.ListedGroup (sideList treeTest)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {τ τ' μ μ' : Type} [Primcodable τ] [Primcodable τ'] [Primcodable μ] [Primcodable μ']

/-- **Tests of the pairs of two distinct kinds give one of the pairs of their sum.** -/
def KindPairTest.sumDistinct {T : KindTest τ} {U : KindTest τ'} (P : KindPairTest T T μ)
    (Q : KindPairTest U U μ') (h : AreDistinct T U) :
    KindPairTest (T.sum U) (T.sum U) ((μ ⊕ Unit) ⊕ (Unit ⊕ μ')) :=
  (P.sumRight (KindPairTest.ofDistinct h)).sumLeft
    ((KindPairTest.ofDistinct h.symm).sumRight Q)

/-- **The refuter of the piece problem** from the tests of the kinds of vertices and the codes
of split pieces. -/
theorem exists_pieceRefuter_of_kinds {T : KindTest τ} (P : KindPairTest T T μ)
    (hclosed : ∀ x, IsPiece x → sideList x.1 = [] → ∀ z : x.space,
      (∃ c, isClosedCode c = true ∧
        Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup x.space z)) ∨
      ∃ (C : PieceCode) (κ : List τ), C.isStandard = true ∧ IsCodeParity C 1 ∧
        Nonempty (listedGroup C.1.toGraphCode.presentation ≃* FundamentalGroup x.space z) ∧
        T.vertexTest C κ = true)
    (hsplit : ∀ x, IsPiece x → sideList x.1 ≠ [] → ¬ IBundle.HasFiniteIndexBoundary x.space →
      ∃ (a : ℕ) (P : List (List ℕ)) (C : PieceCode)
        (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
        (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation) (κ : List τ),
        treeTest x.1 a P = true ∧ C.isStandard = true ∧ IsCodeParity C χ ∧
        IsMirrorParity x P (χ.comp e.toMonoidHom) ∧ T.vertexTest C κ = true) :
    ∃ (κ : Type) (_ : Primcodable κ) (refute : SignQuestion → κ → Bool), Primrec₂ refute ∧
      (∀ x y e a, IsPiece x → IsPiece y → refute ((x, y), e) a = true → ¬ SignedHomeo x y e) ∧
      ∀ x y e, IsPiece x → IsPiece y → ¬ SignedHomeo x y e →
        ∃ a, refute ((x, y), e) a = true := by
  refine exists_pieceRefuter P.splitInterface
    (fun p s t hx hy hs ht => P.exists_table hx hy hs ht) ?_
    IBundle.primrec_bundleTest IBundle.primrec_bundleSame ?_ ?_ ?_ ?_ ?_
  · intro x y e a b P Q hx hy hxs hys hP hQ
    exact signedHomeo_iff_nonempty_mulEquiv hx hy hP hQ hxs hys
  · intro p a b hx hy ha hb
    exact IBundle.bundleSame_iff_signedHomeo p.2 hx hy ha hb
  · exact exists_cover (fun x hx hfin => IBundle.exists_bundleTest hx hfin) hclosed hsplit
  · intro x y e s b hx hy hs hb
    exact not_signedHomeo_closed_bundle hx hy hs hb
  · intro x y e s t hx hy hs ht
    exact not_signedHomeo_closed_split T hx hy hs ht
  · intro x y e b t hx hy hb ht
    exact not_signedHomeo_bundle_split T hx hy hb ht

end LowDimensionalTopology.Refuter
