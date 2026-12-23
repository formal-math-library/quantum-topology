import Canon.Lemmas.Bordism.Higher.FramedCompletionCount
import Canon.Lemmas.CobordismSingularities.SignedCountTheory

/-!
# The counting theory at the two signed points

The theory that counts framed points with signs takes the positive point to `1` and the negative
point to `-1`, as elements of the integers.  So it separates the zero-sphere, two points of
opposite signs, from two points of the same sign.

## Main results

* `ShortProofs.HigherFusion.signedCount_signedPoint`: the count of a signed point is its sign.
* `ShortProofs.HigherFusion.signedCountGamma_signedPoint`: the value of the counting theory there.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace ShortProofs.HigherFusion

/-- The signed count of the point with the sign `ε` is `ε`. -/
theorem signedCount_signedPoint (ε : ℤˣ) :
    PBordFrGamma.signedCount (k := fun _ => 0) (PBordFrGamma.signedPoint 1 ε) = ε :=
  (congrArg (PBordFrGamma.signedCount (k := fun _ => 0))
    (StableStrTuple.toTuple_entry (k := fun _ : Fin 1 => 0) (l := 0)
      (PBordFrGamma.signedPoint 1 ε)).symm).trans (PBordFr.vertexCount_signedVertex ε)

/-- The counting theory takes the point with the sign `ε` to the integer `ε`. -/
theorem signedCountGamma_signedPoint (ε : ℤˣ) :
    ((CobordismSingularities.SignedCount.signedCountGamma.app (1 : ℕ)).app
        (op (zeroIndex 1))).app (op ⦋0⦌) (PBordFrGamma.signedPoint 1 ε) =
      gammaConst.ofElement 1 (op (zeroIndex 1)) (ε : ℤ) :=
  (CobordismSingularities.SignedCount.signedCountGamma_app_vertex _).trans
    (funext fun _ => signedCount_signedPoint ε)

end ShortProofs.HigherFusion

end
