/-
The gl_N foam homology agrees with Khovanov–Rozansky homology.
-/
import Canon.LinkPoly.FoamEvaluation.Homology.Statements
import Canon.LinkPoly.FoamEvaluation.Homology.Proofs.Invariance
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonPieces

/-!
# Comparison with Khovanov–Rozansky homology

On the closure of a braid the complex at zero over `ℚ` is the cube of trace quotients that computes
Khovanov–Rozansky homology; invariance carries the comparison to every diagram.

* `GlFoam.specialHomology_equiv_linkHomology_proved`.
-/

open Diagram
open scoped Manifold ContDiff

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

-- With these imports `EuclideanSpace` would otherwise find another chart than the statements do.
attribute [local instance 2000] chartedSpaceSelf

/-- **Foam homology agrees with Khovanov–Rozansky homology**, proved: in the same degrees, without
mirror.

Route: Khovanov and Rozansky give only the other side (`KhovanovRozansky.linkHomology`), and the
invariance of the foam complex is `homotopyEquivalent_of_reidemeisterMove_proved`; the
comparison itself is proved here.  By Alexander's theorem and both invariances it suffices to treat
the drawn closure of a braid word (`nonempty_specialHomology_equiv_linkHomology_of_closures`).
There the Khovanov–Rozansky homology is the homology of a cube of trace quotients of Bott–Samelson
bimodules (`Vinyl.nonempty_linkHomology_linearEquiv_traceCube`), the state space of a resolution at
zero is the same quotient (`Vinyl.HasPieces.exists_traceEquiv` with
`BraidDrawing.hasPieces_resolutionFrames`), and the membrane of a step is the map of the changed
letter (`BraidDrawing.row_invariantsMap_step`).
Departures: the published comparison, by Queffelec and Rose and for this evaluation by Robert and
Wagner, rests on local relations of foams and on the uniqueness of the link homology of a
categorical skew Howe duality, which are not used; no matrix factorisation of a web is compared with
a foam state space; for `N = 1` the chains are computed directly
(`DrawnDiagram.nonempty_specialHomology_one_equiv_linkHomology`); integral coefficients are made
rational by `DrawnDiagram.nonempty_specialHomology_rat`. -/
theorem specialHomology_equiv_linkHomology_proved (N : ℕ) (hN : 1 ≤ N) :
    ∃ a b : ℤˣ,
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram),
        P.IsDiagramOf o L → (∀ e, D.colour e = 1) → D.IsCodedBy P o →
        IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
          (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ) ∧
        ∀ i j : ℤ, Nonempty
          (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
          KhovanovRozansky.linkHomology N P o (a * i) (b * j))) ∨
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram),
        P.IsDiagramOf o L → (∀ e, D.colour e = 1) → D.IsCodedBy P o →
        IsGradedComplex (R := MvPolynomial.symmetricSubalgebra (Fin N) ℤ)
          (C := D.Chain N ℤ) (D.differential N ℤ) (D.chainPart N ℤ) ∧
        ∀ o' : P.mirror.Orientation,
          (∀ x : Fin P.numCrossings × ZMod 4, o'.out x = o.out x) → ∀ i j : ℤ,
          Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
            KhovanovRozansky.linkHomology N P.mirror o' (a * i) (b * j))) := by
  refine ⟨1, 1, Or.inl fun {_} L P o D hP hD hc => ?_⟩
  have h := nonempty_specialHomology_equiv_linkHomology_of_invariance N hN
    (fun h2 {_} L D D' P P' o o' hD hD' hP hP' hL hL' =>
      ((homotopyEquivalent_of_reidemeisterMove_proved N h2).2.2
        L D D' P P' o o' hD hD' hP hP' hL hL').1)
    L P o D hP hD hc
  refine ⟨h.1, fun i j => ?_⟩
  rw [Units.val_one, one_mul, one_mul]
  exact h.2 i j

end GlFoam
