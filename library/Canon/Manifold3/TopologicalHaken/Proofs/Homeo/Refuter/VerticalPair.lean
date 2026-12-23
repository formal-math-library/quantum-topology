/-
The test of the pairs of vertical vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Computable
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.ModelEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairValues
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalKindTest

/-!
# Pairs of vertical vertices

The members of two certified vertical vertices are the moves between their codes.  Their ends
are all glued but the tori at mirrors, which every isomorphism carries to such tori.

## Main definitions

* `LowDimensionalTopology.Refuter.verticalPair`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {c : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {v : Fin c.1.toGraphCode.numVertices} {κ : VerticalCert}

/-- An unglued end of a certified vertical vertex is the torus at a mirror. -/
theorem exists_full_of_unglued (h : verticalKind.Certifies c χ m v κ) {k : ℕ}
    (hk : k ∈ (c.markedVertex χ m v).ends) (hne : k ∉ c.1.gluedEnds) :
    ∃ j, κ.1.1.full j = true ∧ κ.1.1.endNum j 0 = k := by
  obtain ⟨e, hX, -, hglue⟩ :=
    isVerticalModel_of_verticalKindTest h.isCodeParity h.hasMarks h.passes
  obtain ⟨x, hx, hkx⟩ := List.mem_flatMap.1 ((hX.mem_ends k).1 hk)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨p, hp, he⟩ := List.getElem_of_mem hkx
  have hcj : κ.1.1.circle j = κ.1.1.2.2[j] := List.getD_eq_getElem _ _ hj
  have hk' : κ.1.1.endNum j p = k := by
    rw [VerticalCode.endNum, hcj, List.getD_eq_getElem _ _ hp, he]
  rw [← hcj] at hp
  cases hleft : (κ.1.1.circle j).isLeft
  · exact absurd (hk' ▸ mem_gluedEnds_of_verticalKindTest h.passes ⟨j, hj⟩ hleft hp) hne
  · obtain rfl : p = 0 := by
      rcases hc : κ.1.1.circle j with ⟨a, o⟩ | l <;> simp [hc, circleEnds] at hleft hp
      exact hp
    refine ⟨⟨j, hj⟩, ?_, hk'⟩
    by_contra hfull
    refine hne (hk' ▸ (hglue ⟨j, hj⟩ hleft).2 ?_)
    simpa [VerticalCode.full] using hfull

/-- **The test of the pairs of vertical vertices.** -/
def verticalPair : KindPairTest verticalKind verticalKind Unit :=
  KindPairTest.ofComputed (fun a => verticalMembers a.1.2.1.1 a.2.2.1.1)
    (primrec_verticalMembers.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    fun c c' χ χ' m m' v w κ κ' h h' => by
      obtain ⟨e, hX, -⟩ :=
        isVerticalModel_of_verticalKindTest h.isCodeParity h.hasMarks h.passes
      obtain ⟨e', hX', -⟩ :=
        isVerticalModel_of_verticalKindTest h'.isCodeParity h'.hasMarks h'.passes
      exact ⟨hX.isMemberList hX', hX.fillsEnds hX' fun k => exists_full_of_unglued h⟩

end LowDimensionalTopology.Refuter
