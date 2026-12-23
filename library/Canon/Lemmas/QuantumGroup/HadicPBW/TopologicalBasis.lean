/-
The topological PBW basis of the h-adic quantized enveloping algebra.
-/
import Mathlib.Algebra.CharP.Algebra
import Canon.Lemmas.Hadic.TopologicalBasis
import Canon.Lemmas.Hadic.UniqueCoordinates
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit
import Canon.Lemmas.QuantumGroup.HadicPBW.Tests

/-!
# The topological PBW basis of `U_h(𝔤)`
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The family `F^(m) K_m H^κ E^(n)` of a longest reduced word is a topological basis of
`U_h(𝔤)`, given the PBW theorem over the field of fractions of `k⟦X⟧`. -/
theorem isTopologicalBasis_pbwFamily [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → qFrac k t ^ n ≠ 1) (w : List I) (hw : C.IsLongestWord w)
    (hE : LinearIndependent (FractionRing k⟦X⟧) (fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range fun n : Fin w.length → ℕ =>
        (List.ofFn fun r => rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ^ n r).reverse.prod) =
        Subalgebra.toSubmodule
          (Uq.posPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hF : LinearIndependent (FractionRing k⟦X⟧)
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w) ∧
      Submodule.span (FractionRing k⟦X⟧) (Set.range
        (pbwMonomialF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w)) =
        Subalgebra.toSubmodule
          (Uq.negPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
    (hdeg : ∀ r : Fin w.length,
      rootVectorE (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (C.wordRoot w r) ∧
      rootVectorF (qFrac k t) C
          (Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i 1))
          (fun i => Uq.K (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
            (Finsupp.single i (-1))) w r ∈
        Uq.gradedPart (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
          (-C.wordRoot w r))
 :
    Hadic.IsTopologicalBasis k (pbwFamily k C t w) :=
  haveI : CharZero k := algebraRat.charZero k
  Hadic.isTopologicalBasis_of_span_of_eq_zero _ inferInstance
    (exists_eq_sum_pbwFamily_add_X_smul k C t w hw)
    (fun a ha hsum => Hadic.eq_zero_of_hasSum_zero_of_tests (pbwFamily k C t w) (pbwDeg C w) C.d
      (fun j => (C.d_pos j).ne') (exists_tests k C t hC hq w hw hE hF hdeg) a ha hsum)

end UhB

end QuantumGroup
