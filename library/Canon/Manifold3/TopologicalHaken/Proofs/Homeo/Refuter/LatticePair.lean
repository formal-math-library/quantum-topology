/-
The test of the pairs of lattice vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticePairVertexTest
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeTable
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeWitness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeKind

/-!
# Pairs of lattice vertices

The exact test of the words of two lattice vertices proves their list of members, each with its
word map, and two lattice vertices fill their ends.  Certified lattice vertices have a passing
certificate, as their mirrors are their odd involutions up to conjugation.

## Main definitions

* `LowDimensionalTopology.Refuter.latticeMembers`, `LowDimensionalTopology.Refuter.latticeWordMaps`,
  `LowDimensionalTopology.Refuter.latticePairCheck`, `LowDimensionalTopology.Refuter.latticePair`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- The exact test at the words of two vertices. -/
def latticeExactTest (p : (PieceCode × ℕ) × PieceCode × ℕ) (C : Exact.LatticePairCert) : Bool :=
  Exact.latticePairTest (p.1.1.1.toGraphCode.vertex p.1.2) (p.2.1.1.toGraphCode.vertex p.2.2)
    (vertexBits p.1.1 p.1.2) (vertexBits p.2.1 p.2.2) (vertexEnds p.1.1 p.1.2)
    (vertexEnds p.2.1 p.2.2) (p.1.1.kind p.1.2).1 (p.2.1.kind p.2.2).1 C

/-- The word maps of two vertices. -/
def latticeWordMaps (p : (PieceCode × ℕ) × PieceCode × ℕ) (C : Exact.LatticePairCert) :
    LiesList :=
  (Exact.pairWordMaps (p.1.1.1.toGraphCode.vertex p.1.2) (p.2.1.1.toGraphCode.vertex p.2.2)
    C).map some

/-- The members of two vertices at their numbers. -/
def latticeMembers (p : (PieceCode × ℕ) × PieceCode × ℕ) (C : Exact.LatticePairCert) :
    List Member :=
  Exact.memberList (p.1.1.1.endNumber (p.1.2, 0)) (p.2.1.1.endNumber (p.2.2, 0))
    (p.1.1.mirrorOffset p.1.2) (p.2.1.mirrorOffset p.2.2) C.2.2

/-- The test of a list of members with word maps and a certificate. -/
def latticePairCheck (p : (PieceCode × ℕ) × PieceCode × ℕ)
    (y : (List Member × LiesList) × Exact.LatticePairCert) : Bool :=
  latticeExactTest p y.2 && decide (y.1.1 = latticeMembers p y.2) &&
    decide (y.1.2 = latticeWordMaps p y.2)

section Computability

open Primrec

/-- The exact test at the words of two vertices is primitive recursive. -/
theorem primrec_latticeExactTest : Primrec₂ latticeExactTest := by
  let α := ((PieceCode × ℕ) × PieceCode × ℕ) × Exact.LatticePairCert
  have hP : Primrec₂ fun (c : PieceCode) (v : ℕ) => c.1.toGraphCode.vertex v :=
    (GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp fst)) snd).to₂
  have hv : Primrec fun z : α => z.1.1 := fst.comp fst
  have hw : Primrec fun z : α => z.1.2 := snd.comp fst
  exact (Exact.primrec_latticePairTest.comp
    (((((hP.comp (fst.comp hv) (snd.comp hv)).pair (hP.comp (fst.comp hw) (snd.comp hw))).pair
      ((primrec_vertexBits.comp (fst.comp hv) (snd.comp hv)).pair
        (primrec_vertexBits.comp (fst.comp hw) (snd.comp hw)))).pair
      (((primrec_vertexEnds.comp (fst.comp hv) (snd.comp hv)).pair
        (primrec_vertexEnds.comp (fst.comp hw) (snd.comp hw))).pair
        ((fst.comp (PieceCode.primrec_kind.comp (fst.comp hv) (snd.comp hv))).pair
          (fst.comp (PieceCode.primrec_kind.comp (fst.comp hw) (snd.comp hw)))))).pair snd)).to₂

/-- The word maps of two vertices are primitive recursive. -/
theorem primrec_latticeWordMaps : Primrec₂ latticeWordMaps := by
  let α := ((PieceCode × ℕ) × PieceCode × ℕ) × Exact.LatticePairCert
  have hP : Primrec₂ fun (c : PieceCode) (v : ℕ) => c.1.toGraphCode.vertex v :=
    (GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp fst)) snd).to₂
  have hv : Primrec fun z : α => z.1.1 := fst.comp fst
  have hw : Primrec fun z : α => z.1.2 := snd.comp fst
  exact (list_map (Exact.primrec_pairWordMaps.comp
    (((hP.comp (fst.comp hv) (snd.comp hv)).pair (hP.comp (fst.comp hw) (snd.comp hw))).pair snd))
    (option_some.comp snd).to₂).to₂

/-- The members of two vertices are primitive recursive. -/
theorem primrec_latticeMembers : Primrec₂ latticeMembers := by
  let α := ((PieceCode × ℕ) × PieceCode × ℕ) × Exact.LatticePairCert
  have hnum : Primrec₂ fun (c : PieceCode) (v : ℕ) => c.1.endNumber (v, 0) :=
    (MarkedCode.primrec_endNumber.comp (fst.comp fst) (snd.pair (const 0))).to₂
  have hv : Primrec fun z : α => z.1.1 := fst.comp fst
  have hw : Primrec fun z : α => z.1.2 := snd.comp fst
  exact (Exact.primrec_memberList.comp
    ((((hnum.comp (fst.comp hv) (snd.comp hv)).pair (hnum.comp (fst.comp hw) (snd.comp hw))).pair
      ((PieceCode.primrec_mirrorOffset.comp (fst.comp hv) (snd.comp hv)).pair
        (PieceCode.primrec_mirrorOffset.comp (fst.comp hw) (snd.comp hw)))).pair
      (snd.comp (snd.comp snd)))).to₂

/-- The test of a pair of lattice vertices is primitive recursive. -/
theorem primrec_latticePairCheck : Primrec₂ latticePairCheck :=
  (Primrec.and.comp (Primrec.and.comp (primrec_latticeExactTest.comp fst (snd.comp snd))
    (Primrec.eq.comp (fst.comp (fst.comp snd))
      (primrec_latticeMembers.comp fst (snd.comp snd))).decide)
    (Primrec.eq.comp (snd.comp (fst.comp snd))
      (primrec_latticeWordMaps.comp fst (snd.comp snd))).decide).to₂

end Computability

variable {c : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {v : Fin c.1.toGraphCode.numVertices} {κ : Exact.LatticeVertexCert}

/-- The even part of a certified lattice vertex has no torsion. -/
theorem torsionFree_of_certifies_latticeKind (h : latticeKind.Certifies c χ m v κ) :
    ∀ g ∈ (c.markedVertex χ m v).parity.ker, IsOfFinOrder g → g = 1 :=
  fun g hg => (h.tested v).standard.torsionFree g hg

/-- The mirrors of a certified lattice vertex are odd involutions. -/
theorem mirror_odd_of_certifies_latticeKind (h : latticeKind.Certifies c χ m v κ) :
    ∀ j ∈ (c.markedVertex χ m v).mirrors,
      (c.markedVertex χ m v).mirror j * (c.markedVertex χ m v).mirror j = 1 ∧
        (c.markedVertex χ m v).parity ((c.markedVertex χ m v).mirror j) ≠ 1 :=
  fun _ hj => Exact.mirror_odd_of_latticeVertexTest (isCodedVertex_markedVertex h.hasMarks v)
    (parity_eq_one_iff h.isCodeParity v) (latticeKindTest_iff.1 h.passes).2.2 hj

/-- The parities of a vertex are no more than its generators. -/
theorem length_vertexBits_le (c : PieceCode) (v : ℕ) :
    (vertexBits c v).length ≤ (c.1.toGraphCode.vertex v).1 := by
  simp [vertexBits]

/-- **The test of the pairs of lattice vertices.** -/
def latticePair : KindPairTest latticeKind latticeKind Exact.LatticePairCert where
  test a y := latticePairCheck (a.1.1, a.2.1) y
  primrec_test := primrec_latticePairCheck.comp
    ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  sound c c' χ χ' m m' v w κ κ' L o q h h' hq := by
    simp only [latticePairCheck, Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨⟨htest, rfl⟩, rfl⟩ := hq
    obtain ⟨θ, ρ, hD, hm, -⟩ :=
      exists_certificate_of_latticeKindTest h.isCodeParity h.hasMarks h.passes
    obtain ⟨θ', ρ', hD', hm', -⟩ :=
      exists_certificate_of_latticeKindTest h'.isCodeParity h'.hasMarks h'.passes
    exact ⟨Exact.isMemberList_of_latticePairTest (isCodedVertex_markedVertex h.hasMarks v)
      (isCodedVertex_markedVertex h'.hasMarks w) (length_vertexBits_le c v)
      (parity_eq_one_iff h.isCodeParity v) (parity_eq_one_iff h'.isCodeParity w)
      (torsionFree_of_certifies_latticeKind h) (torsionFree_of_certifies_latticeKind h') hD' hm'
      htest, hD.fillsEnds hD' (torsionFree_of_certifies_latticeKind h)
      (torsionFree_of_certifies_latticeKind h') hm hm' _⟩
  exists_test c c' χ χ' m m' v w κ κ' h h' := by
    obtain ⟨θ, ρ, hD, hm, hev, -⟩ :=
      exists_certificate_of_latticeKindTest h.isCodeParity h.hasMarks h.passes
    obtain ⟨θ', ρ', hD', hm', hev', hall'⟩ :=
      exists_certificate_of_latticeKindTest h'.isCodeParity h'.hasMarks h'.passes
    obtain ⟨C, hC⟩ := Exact.exists_latticePairTest (isCodedVertex_markedVertex h.hasMarks v)
      (isCodedVertex_markedVertex h'.hasMarks w) (length_vertexBits_le c v)
      (parity_eq_one_iff h.isCodeParity v) (parity_eq_one_iff h'.isCodeParity w)
      (torsionFree_of_certifies_latticeKind h) (torsionFree_of_certifies_latticeKind h') hD hD'
      hm hm'
      (fun e he => by
        have h1 := hev e he
        rcases hf : (c.markedVertex χ m v).mark e with f | f <;> rw [hf] at h1 <;> exact h1)
      (fun e he => by
        have h1 := hev' e he
        rcases hf : (c'.markedVertex χ' m' w).mark e with f | f <;> rw [hf] at h1 <;> exact h1)
      (mirror_odd_of_certifies_latticeKind h) hall'
    exact ⟨((latticeMembers ((c, v), c', w) C, latticeWordMaps ((c, v), c', w) C), C),
      by simp [latticePairCheck, latticeExactTest, hC]⟩

end LowDimensionalTopology.Refuter
