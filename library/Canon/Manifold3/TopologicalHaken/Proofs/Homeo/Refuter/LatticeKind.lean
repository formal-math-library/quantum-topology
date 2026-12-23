/-
The test of the lattice vertices of a code.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeVertexTest
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMirrorPlaces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossBundle
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindTest

/-!
# The test of lattice vertices

A lattice vertex has no fibre and is not small, and a certificate of a lattice over the parities
of its generators, the words of its ends and the words of its mirrors passes.  Then the vertex has
a certified lattice marked by its ends and listing its odd involutions, so it is a tested vertex.

## Main definitions

* `LowDimensionalTopology.Refuter.vertexBits`, `LowDimensionalTopology.Refuter.vertexEnds`,
  `LowDimensionalTopology.Refuter.latticeKindTest`, `LowDimensionalTopology.Refuter.latticeKind`.

## Main results

* `LowDimensionalTopology.Refuter.isCodedVertex_markedVertex`,
  `LowDimensionalTopology.Refuter.exists_certificate_of_latticeKindTest`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- The parities of the generators of a vertex. -/
def vertexBits (c : PieceCode) (v : ℕ) : List Bool :=
  (List.range (c.1.toGraphCode.vertex v).1).map fun k => vertexBit c v [(k, true)]

/-- The words of the ends of a vertex. -/
def vertexEnds (c : PieceCode) (v : ℕ) : List EndWords :=
  (List.range (c.1.numEnds v)).map fun i => c.1.endWords (v, i)

/-- **The test of a lattice vertex.** -/
def latticeKindTest (c : PieceCode) (v : ℕ) (κ : Exact.LatticeVertexCert) : Bool :=
  !c.isSmall v && (c.kind v).2.1.isNone &&
    Exact.latticeVertexTest (c.1.toGraphCode.vertex v) (vertexBits c v) (vertexEnds c v)
      (c.kind v).1 κ

variable {c : PieceCode} {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}

/-- The parity at a vertex is that of the parities of its generators. -/
theorem parity_vertexBits (hχ : IsCodeParity c χ) (v : Fin c.1.toGraphCode.numVertices)
    (w : GenWord) : χ (c.1.toGraphCode.incl v (listedVal _ w)) =
      parityVal (Exact.wordParity (vertexBits c v) w) := by
  have hletter : ∀ k, χ (c.1.toGraphCode.incl v (listedVal _ [(k, true)])) =
      parityVal ((vertexBits c v).getD k false) := fun k => by
    by_cases hk : k < (c.1.toGraphCode.vertex v).1
    · rw [parity_listedVal hχ, vertexBits, List.getD_eq_getElem _ _ (by simpa using hk)]
      simp
    · rw [listedVal_of_le (not_lt.1 hk), map_one, map_one,
        List.getD_eq_default _ _ (by simpa [vertexBits] using hk)]
      rfl
  induction w with
  | nil => rw [listedVal_nil, map_one, map_one]; rfl
  | cons p t ih =>
    obtain ⟨k, b⟩ := p
    rw [show ((k, b) :: t : GenWord) = [(k, b)] ++ t from rfl, listedVal_append, map_mul, map_mul,
      ih, Exact.wordParity_append]
    have hone : Exact.wordParity (vertexBits c v) [(k, b)] = (vertexBits c v).getD k false := by
      simp [Exact.wordParity]
    have hval : χ (c.1.toGraphCode.incl v (listedVal _ [(k, b)])) =
        parityVal ((vertexBits c v).getD k false) := by
      cases b
      · rw [show [(k, false)] = FreeGroup.invRev [(k, true)] from rfl, listedVal_invRev, map_inv,
          map_inv, hletter]
        cases (vertexBits c v).getD k false <;> decide
      · exact hletter k
    rw [hval, hone]
    cases (vertexBits c v).getD k false <;> cases Exact.wordParity (vertexBits c v) t <;> decide

/-- The parity at a vertex is trivial exactly at the words of even parity. -/
theorem parity_eq_one_iff (hχ : IsCodeParity c χ) (v : Fin c.1.toGraphCode.numVertices)
    (w : GenWord) : (χ.comp (c.1.toGraphCode.incl v)) (listedVal _ w) = 1 ↔
      Exact.wordParity (vertexBits c v) w = false := by
  rw [MonoidHom.comp_apply, parity_vertexBits hχ]
  cases Exact.wordParity (vertexBits c v) w <;> decide

/-- The marked vertex is coded by the words of its ends and mirrors. -/
theorem isCodedVertex_markedVertex
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))} (hm : c.1.HasMarks m)
    (v : Fin c.1.toGraphCode.numVertices) :
    Exact.IsCodedVertex (c.1.toGraphCode.vertex v) (c.markedVertex χ m v) (vertexEnds c v)
      (c.kind v).1 (c.1.endNumber (v, 0)) (c.mirrorOffset v) where
  ends := by
    simp [PieceCode.markedVertex, vertexEnds, MarkedCode.endNumber]
  mark i hi := by
    rw [vertexEnds, List.length_map, List.length_range] at hi
    rw [show c.1.endNumber ((v : ℕ), 0) + i = c.1.endNumber ((v : ℕ), i) by
      simp [MarkedCode.endNumber], PieceCode.mark_endNumber]
    simpa [vertexEnds, hi] using (hm ((v : ℕ), i) hi).1
  mirrors := rfl
  mirror i hi := by simp [PieceCode.markedVertex]

/-- The conditions of a passing test. -/
theorem latticeKindTest_iff {v : ℕ} {κ : Exact.LatticeVertexCert} :
    latticeKindTest c v κ = true ↔ c.isSmall v = false ∧ (c.kind v).2.1 = none ∧
      Exact.latticeVertexTest (c.1.toGraphCode.vertex v) (vertexBits c v) (vertexEnds c v)
        (c.kind v).1 κ = true := by
  simp [latticeKindTest, and_assoc]

/-- **A passing vertex has a certified lattice** with its ends as marks and all odd involutions
listed. -/
theorem exists_certificate_of_latticeKindTest (hχ : IsCodeParity c χ)
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))} (hm : c.1.HasMarks m)
    {v : Fin c.1.toGraphCode.numVertices} {κ : Exact.LatticeVertexCert}
    (h : latticeKindTest c v κ = true) :
    ∃ (θ : ℝ) (ρ : listedGroup (c.1.toGraphCode.vertex v) →*
        (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      (κ.1.2.data θ _).IsCertificate ρ (c.markedVertex χ m v).parity.ker ∧
      (κ.1.2.data θ _).Marks (c.markedVertex χ m v).ends (c.markedVertex χ m v).mark ∧
      (∀ e ∈ (c.markedVertex χ m v).ends,
        IsEvenEnd (c.markedVertex χ m v).parity ((c.markedVertex χ m v).mark e)) ∧
      ∀ g, g * g = 1 → (c.markedVertex χ m v).parity g ≠ 1 →
        ∃ j ∈ (c.markedVertex χ m v).mirrors, IsConj g ((c.markedVertex χ m v).mirror j) := by
  obtain ⟨θ, ρ, hD, hmarks, hev, hmir⟩ := Exact.exists_certificate_of_latticeVertexTest
    (isCodedVertex_markedVertex hm v) (parity_eq_one_iff hχ v) (latticeKindTest_iff.1 h).2.2
  refine ⟨θ, ρ, hD, hmarks, fun e he => ?_, hmir⟩
  have h1 := hev e he
  rcases hf : (c.markedVertex χ m v).mark e with f | f <;> rw [hf] at h1 <;> exact h1

section Computability

open Primrec

/-- The parities of the generators of a vertex are primitive recursive. -/
theorem primrec_vertexBits : Primrec₂ vertexBits :=
  (list_map (list_range.comp (fst.comp (GraphCode.primrec_vertex.comp
    (MarkedCode.primrec_toGraphCode.comp (fst.comp fst)) snd)))
    ((primrec_vertexBit.comp (g := fun z : (PieceCode × ℕ) × ℕ => (z.1, [(z.2, true)]))
      (fst.pair (list_cons.comp (snd.pair (const true)) (const [])))).to₂)).to₂

/-- The words of the ends of a vertex are primitive recursive. -/
theorem primrec_vertexEnds : Primrec₂ vertexEnds :=
  (list_map (list_range.comp (MarkedCode.primrec_numEnds.comp (fst.comp fst) snd))
    ((MarkedCode.primrec_endWords.comp (fst.comp (fst.comp fst))
      ((snd.comp fst).pair snd)).to₂)).to₂

/-- The test of a lattice vertex is primitive recursive. -/
theorem primrec_latticeKindTest :
    Primrec fun q : (PieceCode × ℕ) × Exact.LatticeVertexCert =>
      latticeKindTest q.1.1 q.1.2 q.2 := by
  let α := (PieceCode × ℕ) × Exact.LatticeVertexCert
  have hc : Primrec fun q : α => q.1.1 := fst.comp fst
  have hv : Primrec fun q : α => q.1.2 := snd.comp fst
  have hk : Primrec fun q : α => q.1.1.kind q.1.2 := PieceCode.primrec_kind.comp hc hv
  have hP : Primrec fun q : α => q.1.1.1.toGraphCode.vertex q.1.2 :=
    GraphCode.primrec_vertex.comp (MarkedCode.primrec_toGraphCode.comp (fst.comp hc)) hv
  have hbits : Primrec fun q : α => vertexBits q.1.1 q.1.2 := primrec_vertexBits.comp hc hv
  have hends : Primrec fun q : α => vertexEnds q.1.1 q.1.2 := primrec_vertexEnds.comp hc hv
  have hsmall : Primrec fun q : α => q.1.1.isSmall q.1.2 :=
    option_isSome.comp (snd.comp (snd.comp hk))
  have hnone : Primrec fun q : α => (q.1.1.kind q.1.2).2.1.isNone :=
    (Primrec.not.comp (option_isSome.comp (fst.comp (snd.comp hk)))).of_eq
      fun _ => Option.not_isSome _
  have hlat : Primrec fun q : α => Exact.latticeVertexTest (q.1.1.1.toGraphCode.vertex q.1.2)
      (vertexBits q.1.1 q.1.2) (vertexEnds q.1.1 q.1.2) (q.1.1.kind q.1.2).1 q.2 :=
    (Exact.primrec_latticeVertexTest.comp
      (((hP.pair hbits).pair (hends.pair (fst.comp hk))).pair snd) :)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.not.comp hsmall) hnone) hlat

end Computability

/-- **The kind of lattice vertices.** -/
def latticeKind : KindTest Exact.LatticeVertexCert where
  test := latticeKindTest
  primrec_test := primrec_latticeKindTest
  exists_mark c v κ hc h i hi := by
    obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
    obtain ⟨θ, ρ, mk, -, hmk, hmarks, -⟩ := Exact.exists_of_latticeVertexTest
      (parity_eq_one_iff hχ v) (latticeKindTest_iff.1 h).2.2
    have hi' : i < (vertexEnds c v).length := by simpa [vertexEnds] using hi
    refine ⟨mk i, ?_, hmarks.injective i (List.mem_range.2 hi')⟩
    simpa [Exact.endAt, vertexEnds, hi] using (hmk i hi').1
  sound c χ m v κ hc hχ hm htor h := by
    obtain ⟨hs, hf, -⟩ := latticeKindTest_iff.1 h
    obtain ⟨θ, ρ, hD, hmarks, hev, hmir⟩ := exists_certificate_of_latticeKindTest hχ hm h
    have htf : ∀ g ∈ (c.markedVertex χ m v).parity.ker, IsOfFinOrder g → g = 1 :=
      fun g hg => htor g hg
    have hfib : (c.gluedVertex χ m v).fibre = 1 := by
      simp [PieceCode.gluedVertex, PieceCode.markedVertex, hf]
    have hcusp : c.isCusp v = true → False := fun hcu => by
      simp [PieceCode.isSmall_of_isCusp hcu] at hs
    refine ⟨isStandardVertex_lattice (X := c.gluedVertex χ m v) (by simp [hs]) hD hmarks
      (fun e he => List.mem_of_mem_filter he) hfib
      (fun e he => hev e (List.mem_of_mem_filter he))
      htor, ⟨by simp [hf], fun hb => ?_⟩, fun hcu => (hcusp hcu).elim,
      fun _ x hx hodd => Or.inl (hmir x hx hodd),
      fun _ => hD.hasMirrorPlaces htf hmarks (fun e he => ?_) hmir, fun _ hpar A hA hcomm => ?_,
      fun _ a b ha hodd hb hodd' hn => eq_of_normalized_pair_lattice hD htf hodd hb hodd' hn⟩
    · simp [PieceCode.isSmall, hb] at hs
    · have h1 := hev e he
      rcases hf' : (c.markedVertex χ m v).mark e with f | f <;> rw [hf'] at h1 <;> exact h1
    · refine Splitting.eq_bot_of_lattice le_rfl hD.injective ?_ A hA hcomm
      have := hD.isTorsionFreeLattice htf
      rwa [hpar, MonoidHom.ker_one, ← MonoidHom.range_eq_map] at this

end LowDimensionalTopology.Refuter
