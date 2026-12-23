/-
The interface of the refuter of split pieces from tests of kinds and witnesses.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Bridge
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeGood
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitSetting

/-!
# The interface of the refuter of split pieces

Tests of the kinds of vertices and of their pairs, and a test of witnesses that is sound and
complete for choices of marked graphs of tested codes, give all that the refuter of split pieces
takes: the space gives good isomorphisms, the choices give obstructions and witnesses.

## Main definitions

* `LowDimensionalTopology.Refuter.splitInterface`.
-/

open Computability.IntegerSystem LowDimensionalTopology.GraphSystems
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {τ μ ω : Type} [Primcodable τ] [Primcodable μ] [Primcodable ω]

/-- A witness test, on two codes, a table with its word maps and a choice. -/
abbrev WitnessTestFn (ω : Type) : Type :=
  (PieceCode × PieceCode) × MemberTable × LiesTable → Choice → ω → Bool

/-- A passing witness is a word map isomorphism of the groups of the codes. -/
def IsIsoWitnessTest (W : WitnessTestFn ω) (words : ω → List GenWord) : Prop :=
  ∀ C C' table L k w, W ((C, C'), table, L) k w = true →
    ∃ Φ : listedGroup C.1.toGraphCode.presentation ≃* listedGroup C'.1.toGraphCode.presentation,
      ∀ u, Φ (listedVal _ u) = listedVal _ (substitute (words w) u)

/-- In models of tested codes with their table a passing witness is an isomorphism in the choice
with its word map, and an isomorphism in a choice has a passing witness. -/
def IsChoiceWitnessTest (W : WitnessTestFn ω) (words : ω → List GenWord) : Prop :=
  ∀ (C C' : PieceCode) χ χ' {K K' : Type} [Group K] [Group K'] {E E' : Type}
    {Γ : GraphGroup K (Fin C.1.toGraphCode.numVertices) E}
    {Γ' : GraphGroup K' (Fin C'.1.toGraphCode.numVertices) E'}
    {M : C.1.toGraphCode.Marking Γ} {M' : C'.1.toGraphCode.Marking Γ'} {m m' Φ Φ'}
    (A : IsCodeModel C χ m M Φ) (A' : IsCodeModel C' χ' m' M' Φ') (table : MemberTable)
    (L : LiesTable),
    MarkedGraph.IsTable A.markedGraph A'.markedGraph (PieceCode.endsCode C)
      (PieceCode.endsCode C') table (fun v w => wordsLie L v w) →
    ∀ k ∈ choices (PieceCode.endsCode C) (PieceCode.endsCode C') table,
      (∀ w, W ((C, C'), table, L) k w = true →
        ∃ (I : GraphGroup.Iso Γ Γ') (F : Γ.Group ≃* Γ'.Group) (y : _ → Γ'.Group),
          MarkedGraph.InChoice A.markedGraph A'.markedGraph (PieceCode.endsCode C) table
            (fun v w => wordsLie L v w) k I ∧
          (∀ v a, F (Γ.vert v a) = y v * Γ'.vert _ (I.grpEquiv v a) * (y v)⁻¹) ∧
          (∀ d, F (Γ.dart d) = y (Γ.src d) * I.dartValue d * (y (Γ.tgt d))⁻¹) ∧
          ∀ u, Φ'.symm (F (Φ (listedVal _ u))) = listedVal _ (substitute (words w) u)) ∧
      ∀ I, MarkedGraph.InChoice A.markedGraph A'.markedGraph (PieceCode.endsCode C) table
        (fun v w => wordsLie L v w) k I → ∃ w, W ((C, C'), table, L) k w = true

/-- The trees of a tested description. -/
theorem treeTest_of_splitTest {σ ν : Type} {vertexTest : PieceCode → σ → Bool}
    {tableTest : SplitSide σ × SplitSide σ → MemberTable × ν → Bool} {p : SignQuestion}
    {D : SplitDescr σ ν} (hD : splitTest vertexTest tableTest p D = true) :
    ListedGroup.treeTest p.1.1.1 D.1.1.1.2.1.1 D.1.1.1.2.1.2 = true ∧
      ListedGroup.treeTest p.1.2.1 D.1.2.1.2.1.1 D.1.2.1.2.1.2 = true := by
  simp only [splitTest, sideTest, presentedTest, Bool.and_eq_true] at hD
  exact ⟨hD.1.1.1.2.1.1, hD.1.2.1.2.1.1⟩

/-- The parities of a tested description. -/
theorem exists_isCodeParity_of_splitTest {σ ν : Type} {vertexTest : PieceCode → σ → Bool}
    {tableTest : SplitSide σ × SplitSide σ → MemberTable × ν → Bool} {p : SignQuestion}
    {D : SplitDescr σ ν} (hD : splitTest vertexTest tableTest p D = true) :
    ∃ χ χ', IsCodeParity D.1.1.1.1 χ ∧ IsCodeParity D.1.2.1.1 χ' := by
  simp only [splitTest, sideTest, Bool.and_eq_true] at hD
  obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hD.1.1.1.1).2.1
  obtain ⟨χ', hχ'⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hD.1.2.1.1).2.1
  exact ⟨χ, χ', hχ, hχ'⟩

/-- The test of a witness on a description. -/
def descrWitness (W : WitnessTestFn ω) (D : SplitDescr (List τ) (LiesTable × List (List μ)))
    (k : Choice) (w : ω) : Bool :=
  W ((D.1.1.1.1, D.1.2.1.1), D.2.1, D.2.2.1) k w

/-- A test of computed arguments with a further argument is primitive recursive. -/
theorem primrec_testComp {α β δ : Type} [Primcodable α] [Primcodable β] [Primcodable δ]
    {g : α → β → Bool} {f : δ → α} (hg : Primrec₂ g) (hf : Primrec f) :
    Primrec₂ fun d b => g (f d) b :=
  (hg.comp (hf.comp Primrec.fst) Primrec.snd).to₂

/-- The arguments of a witness in a computed description are primitive recursive. -/
theorem primrec_witnessArgs {δ A B C E : Type} [Primcodable δ] [Primcodable A] [Primcodable B]
    [Primcodable C] [Primcodable E] {a : δ → A} {b : δ → B} {c : δ → C} {e : δ → E}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (he : Primrec e) :
    Primrec fun d => ((a d, b d), c d, e d) :=
  (ha.pair hb).pair (hc.pair he)

/-- The test of a witness on a description is primitive recursive. -/
theorem primrec_descrWitness {W : WitnessTestFn ω}
    (hW : Primrec fun z : ((PieceCode × PieceCode) × MemberTable × LiesTable) × Choice × ω =>
      W z.1 z.2.1 z.2.2) :
    Primrec fun z : SplitDescr (List τ) (LiesTable × List (List μ)) × Choice × ω =>
      descrWitness W z.1 z.2.1 z.2.2 := by
  let δ := SplitDescr (List τ) (LiesTable × List (List μ))
  have hs : Primrec fun D : δ => D.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hs' : Primrec fun D : δ => D.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have htab : Primrec fun D : δ => D.2.1 := Primrec.fst.comp Primrec.snd
  have hlies : Primrec fun D : δ => D.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_testComp (g := fun x (kw : Choice × ω) => W x kw.1 kw.2)
    (f := fun D : δ => ((D.1.1.1.1, D.1.2.1.1), D.2.1, D.2.2.1)) hW
    (primrec_witnessArgs hs hs' htab hlies)

/-- **The interface of the refuter of split pieces** from tests of kinds and of witnesses. -/
def splitInterface {T : KindTest τ} (P : KindPairTest T T μ) (W : WitnessTestFn ω)
    (words : ω → List GenWord)
    (hWp : Primrec fun z : ((PieceCode × PieceCode) × MemberTable × LiesTable) × Choice × ω =>
      W z.1 z.2.1 z.2.2)
    (hwords : Primrec words) (hiso : IsIsoWitnessTest W words)
    (hchoice : IsChoiceWitnessTest W words) :
    SplitInterface (List τ) (LiesTable × List (List μ)) ω where
  vertexTest := T.vertexTest
  tableTest := P.splitTableTest
  ends := PieceCode.endsCode
  witness := descrWitness W
  words := words
  primrec_vertexTest := T.primrec_vertexTest
  primrec_tableTest := P.primrec_splitTableTest
  primrec_ends := PieceCode.primrec_endsCode
  primrec_witness := primrec_descrWitness hWp
  primrec_words := hwords
  exists_good p a b Q R π π' hx hy hQ hR hπ hπ' h := by
    obtain ⟨Ψ, hgood, hΨ⟩ := exists_isGoodMap_of_signedHomeo hx hy hQ hR hπ hπ' h
    exact ⟨Ψ, hgood, DFunLike.congr_fun hΨ⟩
  signedHomeo_of_good p a b Q R hx hy hQ hR Ψ hgood :=
    signedHomeo_of_isGoodMap hx hy hQ hR hgood
  exists_mulEquiv p D c w _ _ _ hw := hiso _ _ _ _ c w hw
  exists_choice p D χ χ' Ψ hx hy hD hχ hχ' hΨ := by
    refine of_splitTest P hx hy hD hχ hχ' ?_
    intro K K' _ _ E E' Γ Γ' M M' m m' Φ Φ' A A' htable
    obtain ⟨k, hk, hsol, hgood⟩ := PieceCode.exists_choice_good M A.vertexEquiv_eq M'
      A'.vertexEquiv_eq A.isWellFormed A.hasMarks A'.isWellFormed A'.hasMarks A.isStandard
      A'.isStandard A.tested A'.tested htable Φ A.equiv_incl Φ' A'.equiv_incl Ψ hΨ
    refine ⟨k, hk, hsol, fun w Φw e e' hw hΦw he he' hg => ?_⟩
    obtain ⟨I, F, y, hI, hFv, hFd, hFw⟩ :=
      (hchoice _ _ χ χ' A A' _ _ htable k hk).1 w hw
    have heq : Φw = (Φ.trans F).trans Φ'.symm := MulEquiv.ext fun g => by
      obtain ⟨u, rfl⟩ := exists_listedVal_eq g
      rw [hΦw, MulEquiv.trans_apply, MulEquiv.trans_apply, hFw]
    obtain ⟨hQ, hR⟩ := treeTest_of_splitTest hD
    rw [heq]
    exact hgood I F y hI hFv hFd p _ _ _ _ hx hy hQ hR e e' he he' hg
  exists_witness p D hx hy hD c hc hsol := by
    obtain ⟨χ, χ', hχ, hχ'⟩ := exists_isCodeParity_of_splitTest hD
    refine of_splitTest P hx hy hD hχ hχ' ?_
    intro K K' _ _ E E' Γ Γ' M M' m m' Φ Φ' A A' htable
    obtain ⟨I, hI⟩ := MarkedGraph.exists_inChoice
      (PieceCode.hasNumbers M A.vertexEquiv_eq A.isWellFormed A.hasMarks A.isStandard
        fun u => (A.tested u).standard)
      (PieceCode.hasNumbers M' A'.vertexEquiv_eq A'.isWellFormed A'.hasMarks A'.isStandard
        fun u => (A'.tested u).standard) htable hc hsol
    exact (hchoice _ _ χ χ' A A' _ _ htable c hc).2 I hI

end LowDimensionalTopology.Refuter
