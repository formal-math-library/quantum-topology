import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step0
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step1
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step2
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step3
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step4
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step5
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step6
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Step7

/-!
# The chain of waypoints of a block

The eight certified steps compose to an isotopy from the first waypoint, on the edges of the
triangles of the stereographic picture, to the last, at the ends of the fingers.

## Main results

* `Canon.CraneYetter.blockChain_carried`: the first waypoint is carried to the last.
-/

namespace Canon.CraneYetter

/-- The first waypoint of the chain is carried to the last by an isotopy. -/
theorem blockChain_carried :
    (chainTable0.waypoint chainTable0_valid).stage.Carried
      (chainTable8.waypoint chainTable8_valid).stage :=
  chainStep0_carried.trans <| chainStep1_carried.trans <| chainStep2_carried.trans <|
    chainStep3_carried.trans <| chainStep4_carried.trans <| chainStep5_carried.trans <|
      chainStep6_carried.trans chainStep7_carried

end Canon.CraneYetter
