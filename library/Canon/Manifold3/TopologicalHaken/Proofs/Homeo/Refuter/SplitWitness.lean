/-
The witness test of codes as the test of witnesses of the refuter of split pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Complete
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Primrec
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Sound
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeWitness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitValues

/-!
# Witnesses of split pieces

A witness of two codes is a witness of the data that present their marked graphs.  A passing one
is an isomorphism in the choice with its word map, and every isomorphism in a choice has one.  So
tests of pairs of kinds alone give the interface of the refuter of split pieces.

## Main definitions and results

* `LowDimensionalTopology.Refuter.codeWitnessTest`, `LowDimensionalTopology.Refuter.isChoiceWitnessTest_code`.
* `LowDimensionalTopology.Refuter.KindPairTest.splitInterface`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- **The witness test of two codes.** -/
def codeWitnessTest : WitnessTestFn GraphWitness := fun z k w =>
  GraphData.witnessTest z.1.1.witnessData z.1.2.witnessData (PieceCode.endsCode z.1.1) z.2.1 z.2.2
    k w

/-- The words of a witness are primitive recursive. -/
theorem primrec_witnessWords : Primrec GraphWitness.words :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))

/-- A test of seven computed arguments is primitive recursive. -/
theorem primrec_sevenArgs {δ α α' β γ ε κ ω : Type} [Primcodable δ] [Primcodable α]
    [Primcodable α'] [Primcodable β] [Primcodable γ] [Primcodable ε] [Primcodable κ]
    [Primcodable ω] {F : α → α' → β → γ → ε → κ → ω → Bool}
    (hF : Primrec fun z : ((α × α') × (β × γ × ε) × κ) × ω =>
      F z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.1.2.1 z.1.2.1.2.2 z.1.2.2 z.2)
    {a : δ → α} {a' : δ → α'} {b : δ → β} {c : δ → γ} {e : δ → ε} {k : δ → κ} {w : δ → ω}
    (ha : Primrec a) (ha' : Primrec a') (hb : Primrec b) (hc : Primrec c) (he : Primrec e)
    (hk : Primrec k) (hw : Primrec w) :
    Primrec fun d => F (a d) (a' d) (b d) (c d) (e d) (k d) (w d) :=
  hF.comp (((ha.pair ha').pair ((hb.pair (hc.pair he)).pair hk)).pair hw)

/-- The witness test of two codes is primitive recursive. -/
theorem primrec_codeWitnessTest :
    Primrec fun z : ((PieceCode × PieceCode) × MemberTable × LiesTable) × Choice × GraphWitness =>
      codeWitnessTest z.1 z.2.1 z.2.2 := by
  let α := ((PieceCode × PieceCode) × MemberTable × LiesTable) × Choice × GraphWitness
  have hC : Primrec fun z : α => z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hC' : Primrec fun z : α => z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  exact primrec_sevenArgs (δ := α) (F := GraphData.witnessTest)
    GraphData.primrec_witnessTest (PieceCode.primrec_witnessData.comp hC)
    (PieceCode.primrec_witnessData.comp hC') (PieceCode.primrec_endsCode.comp hC)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

/-- A passing witness is an isomorphism of the groups of the codes. -/
theorem isIsoWitnessTest_code : IsIsoWitnessTest codeWitnessTest GraphWitness.words :=
  fun _ _ _ _ _ _ h => exists_mulEquiv_of_isoTest (GraphData.witnessTest_iff.1 h).1

/-- **The witnesses of codes are those of the choices of their marked graphs.** -/
theorem isChoiceWitnessTest_code : IsChoiceWitnessTest codeWitnessTest GraphWitness.words := by
  intro C C' χ χ' K K' _ _ E E' Γ Γ' M M' m m' Φ Φ' A A' table L htable k hk
  obtain ⟨_, h⟩ := PieceCode.exists_isPresented M A.vertexEquiv_eq A.isWellFormed A.hasMarks
    A.isCodeParity Φ A.equiv_incl A.equiv_edgeVal
  obtain ⟨_, h'⟩ := PieceCode.exists_isPresented M' A'.vertexEquiv_eq A'.isWellFormed A'.hasMarks
    A'.isCodeParity Φ' A'.equiv_incl A'.equiv_edgeVal
  have hX := PieceCode.hasNumbers M A.vertexEquiv_eq A.isWellFormed A.hasMarks A.isStandard
    (χ := χ) fun u => (A.tested u).standard
  have hX' := PieceCode.hasNumbers M' A'.vertexEquiv_eq A'.isWellFormed A'.hasMarks A'.isStandard
    (χ := χ') fun u => (A'.tested u).standard
  refine ⟨fun w hw => ?_, fun I hI => ?_⟩
  · obtain ⟨I, F, y, h1, h2, h3, h4⟩ :=
      GraphData.exists_inChoice_of_witnessTest h h' hX hX' hk hw
    exact ⟨I, F, y, h1, h2, h3, h4⟩
  · exact GraphData.exists_witnessTest (L := L) h h' hX htable hk hI

/-- **The interface of the refuter of split pieces** of tests of kinds and of their pairs. -/
def KindPairTest.splitInterface {τ μ : Type} [Primcodable τ] [Primcodable μ] {T : KindTest τ}
    (P : KindPairTest T T μ) :
    SplitInterface (List τ) (LiesTable × List (List μ)) GraphWitness :=
  Refuter.splitInterface P codeWitnessTest GraphWitness.words primrec_codeWitnessTest
    primrec_witnessWords isIsoWitnessTest_code isChoiceWitnessTest_code

end LowDimensionalTopology.Refuter
