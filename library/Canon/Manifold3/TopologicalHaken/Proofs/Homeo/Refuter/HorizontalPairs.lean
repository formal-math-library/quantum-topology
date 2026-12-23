/-
The test of pairs of horizontal vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Members
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeWitness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairValues

/-!
# Pairs of horizontal vertices

A certificate of a horizontal vertex with the numbers of its ends and mirrors is a horizontal code.
The list of members of two such vertices is that of their codes, every isomorphism lying at its
place, and as all ends are glued none has to be filled.

## Main definitions

* `LowDimensionalTopology.Refuter.horizontalCodeAt`, `LowDimensionalTopology.Refuter.horizontalPairs`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred

noncomputable section

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- The horizontal code of a certified vertex. -/
def horizontalCodeAt (a : (PieceCode × ℕ) × HorizontalCert) : HorizontalCode :=
  (a.2.1.1, (List.range (a.1.1.1.numEnds a.1.2)).map fun i => a.1.1.1.endNumber (a.1.2, i),
    (List.range (a.1.1.kind a.1.2).1.length).map fun i => a.1.1.mirrorOffset a.1.2 + i)

/-- The code of a certified vertex is primitive recursive. -/
theorem primrec_horizontalCodeAt : Primrec horizontalCodeAt := by
  let α := (PieceCode × ℕ) × HorizontalCert
  have hC : Primrec fun a : α => a.1.1 := Primrec.fst.comp Primrec.fst
  have hV : Primrec fun a : α => a.1.2 := Primrec.snd.comp Primrec.fst
  have he : Primrec fun a : α =>
      (List.range (a.1.1.1.numEnds a.1.2)).map fun i => a.1.1.1.endNumber (a.1.2, i) :=
    Primrec.list_map (Primrec.list_range.comp (MarkedCode.primrec_numEnds.comp
      (Primrec.fst.comp hC) hV)) (MarkedCode.primrec_endNumber.comp
        ((Primrec.fst.comp hC).comp Primrec.fst) ((hV.comp Primrec.fst).pair Primrec.snd)).to₂
  have hm : Primrec fun a : α =>
      (List.range (a.1.1.kind a.1.2).1.length).map fun i => a.1.1.mirrorOffset a.1.2 + i :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
      (Primrec.fst.comp (PieceCode.primrec_kind.comp hC hV))))
      (Primrec.nat_add.comp ((PieceCode.primrec_mirrorOffset.comp hC hV).comp Primrec.fst)
        Primrec.snd).to₂
  exact (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair (he.pair hm)

/-- **The test of pairs of horizontal vertices**: the list of members of the two codes. -/
def horizontalPairs : KindPairTest horizontalKind horizontalKind Unit :=
  KindPairTest.ofComputed
    (fun a => horizontalMembers (horizontalCodeAt a.1) (horizontalCodeAt a.2))
    (primrec_horizontalMembers.comp (primrec_horizontalCodeAt.comp Primrec.fst)
      (primrec_horizontalCodeAt.comp Primrec.snd))
    fun c c' χ χ' m m' v w κ κ' hT hU => by
      obtain ⟨-, hglued, -, e, he⟩ :=
        isHorizontalVertex_of_test hT.isCodeParity hT.hasMarks hT.passes
      obtain ⟨-, -, -, e', he'⟩ :=
        isHorizontalVertex_of_test hU.isCodeParity hU.hasMarks hU.passes
      exact ⟨he.isMemberList he', fillsEnds_horizontal he _ hglued⟩

end LowDimensionalTopology.Refuter
