import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Frame

/-!
# The pinned group of a based root datum

The group of a based root datum is connected reductive and has a pinning whose based root datum
is the given one.

## Main results

* `RootPairing.Base.exists_pinning`: every based root datum is that of a pinned group.
-/

noncomputable section

open HopfAlgebra

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

namespace RootPairing.Base

universe u

variable {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : RootDatum ι X Y} [P.IsReduced]

/-- **Every based root datum is that of a pinned connected reductive group.** -/
theorem exists_pinning (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (b : P.Base) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
      IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H) ∧
        ∃ Q : Pinning k H X, Q.HasBasedRootDatum P b := by
  have := Fintype.ofFinite ι
  have hconn : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) :=
    FunctionRing.connectedSpace
  let T := FunctionRing.triangularFrame k b
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  exact ⟨b.FunctionRing k, _, _, T.isReductive, hconn,
    F.toPinning F.minimal_isTorus_ker b, F.hasBasedRootDatum_toPinning _ b⟩

end RootPairing.Base
