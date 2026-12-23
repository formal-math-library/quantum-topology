/-
The graphs and the table of a tested description of a question.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeGraph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairKinds

/-!
# The setting of a tested description

A tested description of a question on two pieces gives graphs of groups that the two codes mark,
tested marked vertices, isomorphisms of the groups and the table of the two marked graphs.

## Main definitions

* `LowDimensionalTopology.Refuter.IsCodeModel`: a graph that a tested code marks.
* `LowDimensionalTopology.Refuter.KindPairTest.splitTableTest`.

## Main results

* `LowDimensionalTopology.Refuter.of_splitTest`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- **A graph that a tested code marks**, with the isomorphism of the groups. -/
structure IsCodeModel (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    {K : Type} [Group K] {D : Type} {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
    (M : c.1.toGraphCode.Marking Γ)
    (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group) : Prop where
  /-- The code is standard. -/
  isStandard : c.isStandard = true
  /-- The homomorphism is its parity. -/
  isCodeParity : IsCodeParity c χ
  /-- The marks are those of the words. -/
  hasMarks : c.1.HasMarks m
  /-- The vertices are tested. -/
  tested : ∀ v, IsTestedVertex c χ m v
  /-- The vertices keep their numbers. -/
  vertexEquiv_eq : ∀ v, M.vertexEquiv v = v
  /-- The isomorphism on the vertices. -/
  equiv_incl : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x)
  /-- The isomorphism on the edges. -/
  equiv_edgeVal : ∀ k : Fin c.1.toGraphCode.numEdges,
    Φ (c.1.toGraphCode.edgeVal k) = Γ.dart (M.dartEquiv (k, true))

/-- The code of a model is well formed. -/
theorem IsCodeModel.isWellFormed {c : PieceCode} {χ m} {K : Type} [Group K] {D : Type}
    {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D} {M : c.1.toGraphCode.Marking Γ} {Φ}
    (h : IsCodeModel c χ m M Φ) : c.1.isWellFormed = true :=
  (PieceCode.isStandard_iff.1 h.isStandard).1

/-- The marked graph of a model. -/
abbrev IsCodeModel.markedGraph {c : PieceCode} {χ m} {K : Type} [Group K] {D : Type}
    {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D} {M : c.1.toGraphCode.Marking Γ} {Φ}
    (h : IsCodeModel c χ m M Φ) :
    MarkedGraph Γ fun v => listedGroup (c.1.toGraphCode.vertex v) :=
  PieceCode.markedGraph M h.vertexEquiv_eq h.isWellFormed h.hasMarks χ

variable {τ μ : Type} [Primcodable τ]

/-- A tested side has models for its parity. -/
theorem exists_isCodeModel (T : KindTest τ) {x : PieceInput} (hx : IsPiece x)
    {s : SplitSide (List τ)} (hs : sideTest T.vertexTest x s = true)
    {χ : listedGroup s.1.1.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity s.1.1 χ) :
    ∃ (m : _) (Γ : GraphGroup (∀ v : Fin s.1.1.1.toGraphCode.numVertices,
        listedGroup (s.1.1.1.toGraphCode.vertex v)) (Fin s.1.1.1.toGraphCode.numVertices)
        (Fin s.1.1.1.toGraphCode.numEdges × Bool))
      (M : s.1.1.1.toGraphCode.Marking Γ)
      (Φ : listedGroup s.1.1.1.toGraphCode.presentation ≃* Γ.Group),
      IsCodeModel s.1.1 χ m M Φ := by
  simp only [sideTest, Bool.and_eq_true] at hs
  obtain ⟨⟨hc, hpres⟩, hv⟩ := hs
  obtain ⟨m, hm, h⟩ := T.exists_marks hx hc hpres hχ hv
  obtain ⟨Γ, M, Φ, hΦ, hΦe, hV, -⟩ :=
    PieceCode.exists_isStandardGraph hc hm (fun u => (h u).standard) fun u => (h u).kindData
  exact ⟨m, Γ, M, Φ, hc, hχ, hm, h, hV, hΦ, hΦe⟩

variable [Primcodable μ] {T : KindTest τ} (P : KindPairTest T T μ)

/-- The test of a table with its word maps and certificates. -/
def KindPairTest.splitTableTest (S : SplitSide (List τ) × SplitSide (List τ))
    (x : MemberTable × LiesTable × List (List μ)) : Bool :=
  tableTest P.pairTest S x

/-- The test of a table is primitive recursive. -/
theorem KindPairTest.primrec_splitTableTest : Primrec₂ P.splitTableTest :=
  primrec_tableTest P.primrec_pairTest

/-- **A tested description gives models of the two codes with the table of their graphs.** -/
theorem of_splitTest {p : SignQuestion} {D : SplitDescr (List τ) (LiesTable × List (List μ))}
    (hx : IsPiece p.1.1) (hy : IsPiece p.1.2)
    (hD : splitTest T.vertexTest P.splitTableTest p D = true)
    {χ : listedGroup D.1.1.presentation →* Multiplicative (ZMod 2)}
    {χ' : listedGroup D.1.2.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity D.1.1.1.1 χ) (hχ' : IsCodeParity D.1.2.1.1 χ') {C : Prop}
    (hC : ∀ {K K' : Type} [Group K] [Group K'] {E E' : Type}
      {Γ : GraphGroup K (Fin D.1.1.1.1.1.toGraphCode.numVertices) E}
      {Γ' : GraphGroup K' (Fin D.1.2.1.1.1.toGraphCode.numVertices) E'}
      {M : D.1.1.1.1.1.toGraphCode.Marking Γ} {M' : D.1.2.1.1.1.toGraphCode.Marking Γ'}
      {m m' Φ Φ'} (A : IsCodeModel D.1.1.1.1 χ m M Φ) (A' : IsCodeModel D.1.2.1.1 χ' m' M' Φ'),
      MarkedGraph.IsTable A.markedGraph A'.markedGraph (PieceCode.endsCode D.1.1.1.1)
        (PieceCode.endsCode D.1.2.1.1) D.2.1 (fun v w => wordsLie D.2.2.1 v w) → C) : C := by
  simp only [splitTest, sideTest, Bool.and_eq_true] at hD
  obtain ⟨⟨hs, hs'⟩, htab⟩ := hD
  obtain ⟨m, Γ, M, Φ, A⟩ := exists_isCodeModel T hx (s := D.1.1) (by simp [sideTest, hs]) hχ
  obtain ⟨m', Γ', M', Φ', A'⟩ :=
    exists_isCodeModel T hy (s := D.1.2) (by simp [sideTest, hs']) hχ'
  exact hC A A' (isTable_of_tableTest P.isSoundPairTest htab hs.2 hs'.2 A.isStandard A'.isStandard
    hχ hχ' A.hasMarks A'.hasMarks A.tested A'.tested M A.vertexEquiv_eq M'
    A'.vertexEquiv_eq A.isWellFormed A'.isWellFormed)

end LowDimensionalTopology.Refuter
