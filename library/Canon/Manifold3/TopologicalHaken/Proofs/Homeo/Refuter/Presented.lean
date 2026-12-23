/-
Certificates that a code presents the mirror group of a piece.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Presented
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# Codes that present a piece

A certificate that a code presents a piece consists of walks to all labels and an isomorphism of
the mirror presentation of the piece with the presentation of the code, with derivations, that
takes the mirrors and no other generator to words of odd parity.

## Main definitions

* `LowDimensionalTopology.Refuter.PresentedCert`, `LowDimensionalTopology.Refuter.piecePresentation`,
  `LowDimensionalTopology.Refuter.presentedTest`.

## Main results

* `LowDimensionalTopology.Refuter.exists_of_presentedTest`, `LowDimensionalTopology.Refuter.exists_presentedTest`,
  `LowDimensionalTopology.Refuter.primrec_presentedTest`.
-/

open LowDimensionalTopology.ListedGroup
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- A base label with walks to all labels, and an isomorphism with derivations. -/
abbrev PresentedCert : Type := (ℕ × List (List ℕ)) × IsoCert

/-- The parities of the generators of the mirror presentation. -/
def mirrorBits (c : ℕ × List (List ℕ)) (L : List (List ℕ)) : List Bool :=
  (List.range (pairBound c + (c.1 + 1))).map fun k =>
    decide (pairBound c ≤ k) && decide (SameMember (c.1, L) (k - pairBound c) (k - pairBound c))

/-- The mirror presentation of a piece along walks. -/
def piecePresentation (x : PieceInput) (P : List (List ℕ)) : Presentation :=
  mirrorPresentation x.1 P (sideList x.1)

/-- **The test that a code presents a piece.** -/
def presentedTest (x : PieceInput) (C : PieceCode) (t : PresentedCert) : Bool :=
  treeTest x.1 t.1.1 t.1.2 &&
    isoTest (piecePresentation x t.1.2) C.1.toGraphCode.presentation t.2 &&
    (List.range (piecePresentation x t.1.2).1).all fun k =>
      decide (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 (t.2.1.1.1.getD k []) =
        (mirrorBits x.1 (sideList x.1)).getD k false)

/-- The parity of a generator of the mirror presentation. -/
theorem getD_mirrorBits {c : ℕ × List (List ℕ)} {L : List (List ℕ)} {k : ℕ}
    (hk : k < pairBound c + (c.1 + 1)) : (mirrorBits c L).getD k false =
      (decide (pairBound c ≤ k) &&
        decide (SameMember (c.1, L) (k - pairBound c) (k - pairBound c))) := by
  simp [mirrorBits, hk]

/-- Parities are told apart. -/
theorem parityVal_injective : Function.Injective parityVal := by
  decide

variable {x : PieceInput} {C : PieceCode}
  {χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}

/-- **A passing test gives an isomorphism with the mirrors odd.** -/
theorem exists_of_presentedTest {t : PresentedCert}
    (h : presentedTest x C t = true)
    (hχ : ∀ w, χ (listedVal _ w) =
      parityVal (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 w)) :
    treeTest x.1 t.1.1 t.1.2 = true ∧
      ∃ e : listedGroup (piecePresentation x t.1.2) ≃* listedGroup C.1.toGraphCode.presentation,
        (∀ w, e (listedVal _ w) = listedVal _ (substitute t.2.1.1.1 w)) ∧
          ∀ k < (piecePresentation x t.1.2).1, χ (e (listedVal _ [(k, true)])) =
            parityVal ((mirrorBits x.1 (sideList x.1)).getD k false) := by
  simp only [presentedTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨ht, hi⟩, hpar⟩ := h
  obtain ⟨e, he⟩ := exists_mulEquiv_of_isoTest hi
  refine ⟨ht, e, he, fun k hk => ?_⟩
  rw [he, listedVal_substitute_single, hχ, hpar k hk]

/-- **An isomorphism with the mirrors odd has a passing test.** -/
theorem exists_presentedTest {a : ℕ} {P : List (List ℕ)} (ht : treeTest x.1 a P = true)
    (hχ : ∀ w, χ (listedVal _ w) =
      parityVal (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 w))
    (e : listedGroup (piecePresentation x P) ≃* listedGroup C.1.toGraphCode.presentation)
    (he : ∀ k < (piecePresentation x P).1, χ (e (listedVal _ [(k, true)])) =
      parityVal ((mirrorBits x.1 (sideList x.1)).getD k false)) :
    ∃ t, presentedTest x C t = true ∧ t.1 = (a, P) ∧
      ∀ w, e (listedVal _ w) = listedVal _ (substitute t.2.1.1.1 w) := by
  obtain ⟨i, hi, hsub⟩ := exists_isoTest e
  refine ⟨((a, P), i), ?_, rfl, hsub⟩
  simp only [presentedTest, ht, hi, Bool.true_and, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  intro k hk
  refine parityVal_injective ?_
  rw [← hχ, ← listedVal_substitute_single, ← hsub, he k hk]

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The parities of the mirror presentation are primitive recursive. -/
theorem primrec_mirrorBits : Primrec₂ mirrorBits := by
  have hbound : Primrec fun q : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ => pairBound q.1.1 :=
    primrec_pairBound.comp (fst.comp fst)
  have hv : Primrec fun q : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ =>
      q.2 - pairBound q.1.1 := Primrec.nat_sub.comp snd hbound
  have hsub : Primrec fun q : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ => (q.1.1.1, q.1.2) :=
    (fst.comp (fst.comp fst)).pair (snd.comp fst)
  exact (list_map
    (list_range.comp (Primrec.nat_add.comp (primrec_pairBound.comp fst)
      (Primrec.succ.comp (fst.comp fst))))
    (Primrec.and.comp (Primrec.nat_le.comp hbound snd).decide
      (primrecPred_sameMember hsub hv hv).decide).to₂).to₂

/-- The presentation of a piece is primitive recursive. -/
theorem primrec_piecePresentation : Primrec₂ piecePresentation :=
  (primrec_mirrorPresentation.comp
    ((fst.comp fst).pair (snd.pair (primrec_sideList.comp (fst.comp fst))))).to₂

/-- The check of one parity is primitive recursive. -/
theorem primrec_parityCheck :
    Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ =>
      decide (LowDimensionalTopology.wordParity z.1.1.2.1.toGraphCode.presentation.1 z.1.1.2.2.1
        (z.1.2.2.1.1.1.getD z.2 []) =
        (mirrorBits z.1.1.1.1 (sideList z.1.1.1.1)).getD z.2 false) := by
  have hC : Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ => z.1.1.2 :=
    snd.comp (fst.comp fst)
  have hw : Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ =>
      z.1.2.2.1.1.1.getD z.2 [] :=
    (list_getD []).comp (fst.comp (fst.comp (fst.comp (snd.comp (snd.comp fst))))) snd
  have hn : Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ =>
      z.1.1.2.1.toGraphCode.presentation.1 :=
    fst.comp (GraphCode.primrec_presentation.comp
      (MarkedCode.primrec_toGraphCode.comp (fst.comp hC)))
  have hp : Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ =>
      LowDimensionalTopology.wordParity z.1.1.2.1.toGraphCode.presentation.1 z.1.1.2.2.1
        (z.1.2.2.1.1.1.getD z.2 []) :=
    (PieceCode.primrec_wordParity.comp (hn.pair ((fst.comp (snd.comp hC)).pair hw))).of_eq
      fun _ => rfl
  have hx : Primrec fun z : ((PieceInput × PieceCode) × PresentedCert) × ℕ => z.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  exact (Primrec.eq.comp hp ((list_getD false).comp
    (primrec_mirrorBits.comp hx (primrec_sideList.comp hx)) snd)).decide

/-- **The test that a code presents a piece is primitive recursive.** -/
theorem primrec_presentedTest :
    Primrec fun q : (PieceInput × PieceCode) × PresentedCert =>
      presentedTest q.1.1 q.1.2 q.2 := by
  have htree : Primrec fun q : (PieceInput × PieceCode) × PresentedCert =>
      treeTest q.1.1.1 q.2.1.1 q.2.1.2 :=
    (primrec_treeTest.comp ((fst.comp (fst.comp fst)).pair (fst.comp snd))).of_eq fun _ => rfl
  have hP : Primrec fun q : (PieceInput × PieceCode) × PresentedCert =>
      piecePresentation q.1.1 q.2.1.2 :=
    primrec_piecePresentation.comp (fst.comp fst) (snd.comp (fst.comp snd))
  have hQ : Primrec fun q : (PieceInput × PieceCode) × PresentedCert =>
      q.1.2.1.toGraphCode.presentation :=
    GraphCode.primrec_presentation.comp
      (MarkedCode.primrec_toGraphCode.comp (fst.comp (snd.comp fst)))
  have hiso : Primrec fun q : (PieceInput × PieceCode) × PresentedCert =>
      isoTest (piecePresentation q.1.1 q.2.1.2) q.1.2.1.toGraphCode.presentation q.2.2 :=
    (primrec_isoTest.comp ((hP.pair hQ).pair (snd.comp snd))).of_eq fun _ => rfl
  exact Primrec.and.comp (Primrec.and.comp htree hiso)
    (NormalSurfaces.Conjugacy.primrec_all_range (fst.comp hP) primrec_parityCheck.to₂)

end Computability

end LowDimensionalTopology.Refuter
