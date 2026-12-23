/-
The connected sum with a diagram on a strand and with the diagram on a circle that closes it.
-/
import Canon.Jacobi.MixedConnSum
import Canon.Lemmas.Jacobi.OneComponent

/-!
# Connected sums with strands and with circles

Jacobi diagrams on one strand act on the diagrams with a component of the skeleton by insertion,
over every ring.  If `2` is invertible, closed diagrams act as well.  A diagram on a strand acts as
the closed diagram that results if the strand is closed to a circle.

## Main results

* `SharedLemmasB.StrandSum.strandSum_eq_connSum`: the comparison for any skeleton.
* `SharedLemmasB.StrandSum.smul_eq_connSum`: the comparison for the modules of mixed diagrams.
-/

open Jacobi TangleSpace

namespace SharedLemmasB.StrandSum

variable {k : Type*} [CommRing k] [Invertible (2 : k)]

/-- **Closing the strand changes no connected sum.**  A combination of diagrams on one strand acts
along a component of the skeleton as the combination of closed diagrams obtained by closing the
strand. -/
theorem strandSum_eq_connSum {S : Type} [DecidableEq S] (κ : S → SiteKind) {s : S}
    (hs : κ s = .interval ∨ κ s = .circle) (a : TangleSpace k (stringLinkKinds 1))
    (v : TangleSpace k κ) :
    strandSum k κ s hs a v =
      connSum k κ s hs (closeUp k (stringLinkKinds 1) (Or.inl rfl) a) v := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction v using induction_on with
    | h0 => simp
    | hof E =>
      rw [strandSum_of_of, closeUp_of, connSum_of_of]
      rfl
    | hadd v w hv hw => simp only [map_add, hv, hw]
    | hsmul r v hv => simp only [map_smul, hv]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- In the module of mixed diagrams over the diagrams on a strand, an element acts along a component
as its closure does. -/
theorem smul_eq_connSum {X Y : Type} [DecidableEq X] [DecidableEq Y] (closed : X → Bool) (x : X)
    (a : stringLinkAlgebra k 1) (v : MixedSpace k closed Y) :
    letI := MixedSpace.connSumModule k closed Y x
    a • v = connSum k (mixedKinds closed Y) (Sum.inl x) (MixedSpace.mixedKinds_component closed Y x)
      (closeUp k (stringLinkKinds 1) (Or.inl rfl) a) v :=
  strandSum_eq_connSum _ _ a v

end SharedLemmasB.StrandSum
