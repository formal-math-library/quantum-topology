import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# The root of a letter with a sign

A letter of a sequence in `±I` is a pair in `I × ℤˣ` for the diagrams of Khovanov and Lauda
(`Matrix.RootDatum.signedRoot`) and a signed index in the lemmas on crystals and categorified
quantum groups (`Canon.RootDatum.signedRoot`). Both give it the same root `± α_i`.
-/

namespace SharedLemmasB

open QuantumGroup

/-- The root of a letter with a sign is the same in both descriptions, for every root datum of the
type of a Cartan datum. -/
theorem signedRoot_signedLetter_swap {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (C : CartanDatum I) (D : C.cartan.RootDatum X Y) (s : I × ℤˣ) :
    (C.rootDatum D.simpleRoot (fun i => (D.pairing (D.simpleCoroot i)).toAddMonoidHom)
      D.pairing_simpleCoroot_simpleRoot).signedRoot (signedLetter s.swap) = D.signedRoot s :=
  C.signedRoot_signedLetter _ _ _ s.swap

end SharedLemmasB
