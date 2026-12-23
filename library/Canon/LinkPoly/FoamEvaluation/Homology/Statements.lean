/-
The theorems on foam link homology: statements.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Diagram.Reidemeister
import Canon.LinkPoly.FoamEvaluation.Coded
import Canon.Diagram.Presents
import Canon.KhovanovRozansky.LinkHomology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Foam link homology: invariance, Euler characteristic, comparison

* The complexes of two uncoloured diagrams that differ by a Reidemeister move are homotopy
  equivalent keeping the degrees, so their homology is an invariant of the link.
* The chains are free of finite graded rank, and the alternating sum of the ranks is the `gl_N`
  invariant computed by the calculus of Murakami, Ohtsuki and Yamada.
* At `x₁ = … = x_N = 0`, over `ℚ`, the homology is that of Khovanov and Rozansky.
-/

open scoped Manifold ContDiff

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- **Foam state spaces give a link homology.**  Let `N ≥ 2`.  The chains of an uncoloured drawn
diagram form a complex of graded modules over `ℤ[x₁, …, x_N]^{S_N}`.  The complex is bounded
(`GlFoam.DrawnDiagram.finite_setOf_nontrivial_chain`), and a symmetric polynomial of degree `e`
moves the degrees of its chains by `2e` (`GlFoam.DrawnDiagram.smul_mem_chainPart`).  Two such
diagrams that differ by a Reidemeister move, the move being read on their oriented codes, have
complexes that are chain homotopy equivalent keeping the degrees, and so are the complexes obtained
by setting every `xᵢ` to `0`.  Every drawn diagram has an oriented code
(`GlFoam.DrawnDiagram.exists_isCodedBy`).
Hence any two uncoloured drawn diagrams of one oriented link have complexes that are homotopy
equivalent in this sense, so that their homology is the same as bigraded modules over
`ℤ[x₁, …, x_N]^{S_N}`, and in particular the groups in every bidegree are isomorphic, before and
after setting the variables to `0`.

Catalogue: qt-thm-w-robertwagner-foam-state-spaces-give-a-gl-n-link

First proved or stated (we believe): Khovanov (2004), sl(3) link homology [N = 3, other foam evaluation]; Queffelec, Rose (2016), The sl_n foam 2-category [all N ≥ 2, over Z]; Robert, Wagner (2020), A closed formula for the evaluation of foams [the evaluation used here, equivariant].
See more: khovanov-sl3-link-homology p.6 -/
theorem homotopyEquivalent_of_reidemeisterMove (N : ℕ) (hN : 2 ≤ N) :
    (∀ D : DrawnDiagram, (∀ e, D.colour e = 1) →
      IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
        (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ)) ∧
    (∀ (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation)
      (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      Diagram.PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩ →
      DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' ∧
        DrawnDiagram.SpecialHomotopyEquivalent N ℤ ℤ D D') ∧
    ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      P.IsDiagramOf o L → P'.IsDiagramOf o' L →
      DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' ∧
        DrawnDiagram.SpecialHomotopyEquivalent N ℤ ℤ D D' ∧
        ∀ i j : ℤ, Nonempty (D.foamHomology N ℤ i j ≃ₗ[ℤ] D'.foamHomology N ℤ i j) ∧
          Nonempty (D.specialHomology N ℤ ℤ i j ≃ₗ[ℤ] D'.specialHomology N ℤ ℤ i j) :=
  sorry

/-- **Foam link homology categorifies the `gl_N` invariant.**  Let `N ≥ 2` and let `D` be a drawn
diagram of a link coloured by exterior powers `Λᵏ` with `1 ≤ k ≤ N - 1`.  Over
`ℚ[x₁, …, x_N]^{S_N}` its chains form a complex of graded modules, each free of finite rank, and
the alternating sum of their graded ranks is the invariant of Murakami, Ohtsuki and Yamada, the
quantum `sl_N` invariant of the link with these exterior powers on its components, up to a power of
the parameter in the linking numbers (`GlFoam.DrawnDiagram.isLinkValue_iff_colouredMOYInvariant`).
After setting every `xᵢ` to `0` the bigraded homology is finite dimensional, and its graded Euler
characteristic is that invariant as well.

Catalogue: qt-thm-w-robertwagner-gl-n-foam-link-homology-categorifie

First proved or stated (we believe): Khovanov (2004), sl(3) link homology [N = 3, without colours]; Queffelec, Rose (2016), The sl_n foam 2-category [colours]; Robert, Wagner (2020), A closed formula for the evaluation of foams [the evaluation used here].
See more: khovanov-sl3-link-homology p.6 -/
theorem gradedEulerChar_eq_colouredMOYInvariant (N : ℕ) (hN : 2 ≤ N) (D : DrawnDiagram)
    (hD : ∀ e, D.colour e ≤ N - 1) :
    IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℚ)
        (C := D.Chain N ℚ) (D.differential N ℚ) (D.chainPart N ℚ) ∧
    (∃ p : ℤ → LaurentPolynomial ℤ, (Function.support p).Finite ∧
      (∀ i, D.HasChainRank N ℚ i (p i)) ∧
      ∑ᶠ i : ℤ, LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) * p i =
        D.colouredMOYInvariant N) ∧
    (∀ i j : ℤ, FiniteDimensional ℚ (D.specialHomology N ℚ ℚ i j)) ∧
    {x : ℤ × ℤ | Nontrivial (D.specialHomology N ℚ ℚ x.1 x.2)}.Finite ∧
    ∑ᶠ x : ℤ × ℤ, LaurentPolynomial.C
        (((x.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ (D.specialHomology N ℚ ℚ x.1 x.2) : ℤ)) *
      LaurentPolynomial.T x.2 = D.colouredMOYInvariant N :=
  sorry

/-- **Foam homology agrees with Khovanov–Rozansky homology.**  For every `N ≥ 1` there is a
regrading, possibly with passage to the mirror image, that is fixed for all links, under which the
bigraded homology over `ℚ` of the foam complex of a diagram of an oriented link, at
`x₁ = … = x_N = 0`, is the Khovanov–Rozansky homology of the link with potential `x^(N + 1)`.
The homotopy type of the foam complex depends on the link only
(`GlFoam.gradedHomotopyEquivalent_of_one_le`).

Catalogue: qt-thm-w-robertwagner-foam-gl-n-homology-agrees-with-khov

First proved or stated (we believe): Queffelec, Rose (2016), The sl_n foam 2-category; Robert, Wagner (2020), A closed formula for the evaluation of foams.
See more: khovanov-rozansky-matrix-factorizations-i p.12
See more: khovanov-sl3-link-homology p.6
Convention: the regrading is by signs of the two degrees; the coefficients of the complex are integers, extended to the rationals after setting the variables to zero. -/
theorem specialHomology_equiv_linkHomology (N : ℕ) (hN : 1 ≤ N) :
    ∃ a b : ℤˣ,
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram),
        P.IsDiagramOf o L → (∀ e, D.colour e = 1) → D.IsCodedBy P o →
        IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
          (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ) ∧
        ∀ i j : ℤ, Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
          KhovanovRozansky.linkHomology N P o (a * i) (b * j))) ∨
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram),
        P.IsDiagramOf o L → (∀ e, D.colour e = 1) → D.IsCodedBy P o →
        IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
          (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ) ∧
        ∀ o' : P.mirror.Orientation,
          (∀ x : Fin P.numCrossings × ZMod 4, o'.out x = o.out x) → ∀ i j : ℤ,
          Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
            KhovanovRozansky.linkHomology N P.mirror o' (a * i) (b * j))) :=
  sorry

end GlFoam
