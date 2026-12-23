import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalRootVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TraceVanishing
import Canon.Published3.QuantumGroup.PBWGenerator

/-!
# The generators of Poincaré–Birkhoff–Witt type

The vanishing of traces on the quantum group over formal power series is proved with the root
vectors and Cartan generators of a word and with their multiples by `ℏ`.  In finite type the
isomorphism with the official quantum group takes them to the official ones.

## Main results

* `Published3.Links.PBWGenerator.equiv_letterVector`: the generators.
* `Published3.Links.PBWGenerator.equiv_letterLift`: their multiples by `ℏ`.
-/

noncomputable section

namespace Published3.Links.PBWGenerator

open PowerSeries QuantumGroup Canon.FormalQuantumGroup Published3.Links.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- **The generators of Poincaré–Birkhoff–Witt type** of a word are the official ones. -/
theorem equiv_letterVector (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (x : PBWLetter w) : equiv C d hd (letterVector C.toOther d w x) =
      DrinfeldJimbo.pbwGenerator k C (halfParameter k) w x := by
  rcases x with r | i | r
  · exact equiv_rootVectorF hd hC w r
  · exact equiv_H hd i
  · exact equiv_rootVectorE hd hC w r

/-- **The rescaled generators** of a word are the official ones. -/
theorem equiv_letterLift (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (x : PBWLetter w) : equiv C d hd (letterLift C.toOther d w x) =
      DrinfeldJimbo.rescaledGenerator k C (halfParameter k) w x := by
  rw [letterLift, map_smul, equiv_letterVector hd hC, DrinfeldJimbo.rescaledGenerator]

end Published3.Links.PBWGenerator
