/-
Tests of pairs of kinds whose lists of members are computed from the certificates.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairKinds

/-!
# Pairs of kinds with computed members

When the list of members of two certified vertices is computed from their certificates and asks
nothing of the word maps, the test of the pair is the comparison with the computed list.

## Main definitions

* `LowDimensionalTopology.Refuter.KindPairTest.ofComputed`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter.KindPairTest

variable {τ τ' : Type} [Primcodable τ] [Primcodable τ']

/-- A comparison of a list of members with a computed one is primitive recursive. -/
theorem primrec_computedTest {α : Type} [Primcodable α] {f : α → List Member} (hf : Primrec f) :
    Primrec₂ fun (a : α) (y : (List Member × LiesList) × Unit) =>
      decide (y.1.1 = f a) && decide (y.1.2.length = 0) :=
  (Primrec.and.comp
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (hf.comp Primrec.fst)).decide
    (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.const 0)).decide).to₂

/-- **Computed lists of members without word maps give a test of a pair of kinds.** -/
def ofComputed {T : KindTest τ} {U : KindTest τ'} (f : PairArgs τ τ' → List Member)
    (hf : Primrec f)
    (h : ∀ c c' χ χ' m m' v w κ κ', T.Certifies c χ m v κ → U.Certifies c' χ' m' w κ' →
      IsMemberList (c.markedVertex χ m v) (c'.markedVertex χ' m' w)
          (f (((c, (v : ℕ)), κ), (c', (w : ℕ)), κ')) (fun _ _ => True) ∧
        FillsEnds (c.markedVertex χ m v) (c'.markedVertex χ' m' w) c.1.gluedEnds) :
    KindPairTest T U Unit where
  test a y := decide (y.1.1 = f a) && decide (y.1.2.length = 0)
  primrec_test := primrec_computedTest hf
  sound c c' χ χ' m m' v w κ κ' L o q hT hU hL := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff] at hL
    obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨hmem, hfill⟩ := h c c' χ χ' m m' v w κ κ' hT hU
    refine ⟨?_, hfill⟩
    have hlies : (fun i => wordLies (P := c.1.toGraphCode.vertex v)
        (Q := c'.1.toGraphCode.vertex w) (([] : LiesList).getD i none)) =
        fun _ _ => True := by
      funext i ψ
      simp [wordLies]
    rw [hlies]
    exact hmem
  exists_test c c' χ χ' m m' v w κ κ' _ _ :=
    ⟨((f (((c, (v : ℕ)), κ), (c', (w : ℕ)), κ'), []), ()), by simp⟩

end LowDimensionalTopology.Refuter.KindPairTest
