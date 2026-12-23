import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Published3.QuantumGroup.DeConciniKacToSmall
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.SmallQuotient

/-!
# The De Concini–Kac quantum group and the small quantum group

The proofs about the small quantum group as a quotient use two homomorphisms out of the
De Concini–Kac quantum group: one to Lusztig's quantum group with `K_i ^ l = 1` and one to the small
quantum group inside it.  The second one is the official projection, and the first one is the
official projection followed by the inclusion.
-/

open QuantumGroup QuantumGroup.Uq

namespace Published3.Links.DeConciniKacToSmall

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) (ζ : ℂˣ) (l : ℕ)

/-- **The homomorphism to Lusztig's quantum group** is the official projection onto the small
quantum group, followed by the inclusion. -/
theorem specToLusztig_eq :
    specToLusztig C ζ l hC =
      (C.reducedSmallQuantumGroup ℂ ζ l).val.comp (deConciniKacToSmall hC ζ l) := by
  obtain ⟨hE, hF, hK, -⟩ := (DeConciniKacReduction.exists_reduction hC ζ).choose_spec
  have h {x y} (h : (DeConciniKacReduction.exists_reduction hC ζ).choose x = y) :
      (C.reducedSmallQuantumGroup ℂ ζ l).val.comp (deConciniKacToSmall hC ζ l) x =
        C.toReduced ζ l y :=
    congrArg (C.toReduced ζ l) h
  exact deConciniKacSpecialization.algHom_ext_generators
    (fun i => (specToLusztig_E hC i).trans (h (hE i)).symm)
    (fun i => (specToLusztig_F hC i).trans (h (hF i)).symm)
    fun i => (specToLusztig_K hC _).trans (h (hK i)).symm

variable {l}

/-- **The homomorphism to the small quantum group** is the official projection. -/
theorem specToSmall_eq (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hζ : IsPrimitiveRoot (ζ : ℂ) l) :
    specToSmall C ζ l hC hl hodd hd hζ = deConciniKacToSmall hC ζ l :=
  AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun (specToLusztig_eq hC ζ l) x)

end Published3.Links.DeConciniKacToSmall
