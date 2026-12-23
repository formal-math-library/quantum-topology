/-
The kinds of closed pieces with a Seifert or Sol code and the refuter within them.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.LowDimensionalTopology.Computability.KindRefutation
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossKinds

/-!
# Closed special pieces

A closed special piece has no sides and its group is presented by a Seifert code or a Sol code.
No Seifert group is a Sol group, and within each sort isomorphism is decided on the codes.  So
questions between two closed special pieces are refutable, given that signed homeomorphisms of
closed pieces are the isomorphisms of their groups.

## Main definitions

* `LowDimensionalTopology.Refuter.ClosedCode`, `LowDimensionalTopology.Refuter.closedKindTest`.

## Main results

* `LowDimensionalTopology.Refuter.nonempty_closedCode_iso_iff`.
* `LowDimensionalTopology.Refuter.hasRefutation_closed`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.ClosedFibred LowDimensionalTopology.Sol

noncomputable section

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- A Seifert code or a Sol code. -/
abbrev ClosedCode : Type := SeifertCode ⊕ SolCode

/-- The code is valid. -/
def isClosedCode : ClosedCode → Bool :=
  Sum.elim isNormalCode isSolCode

/-- The presentation of a code. -/
def closedPresentation : ClosedCode → Presentation :=
  Sum.elim ClosedFibred.presentation solPresentation

/-- Whether two codes give isomorphic groups. -/
def closedTest : ClosedCode → ClosedCode → Bool
  | .inl c, .inl d => seifertTest (c, d)
  | .inr c, .inr d => solTest (c, d)
  | _, _ => false

/-- A certificate of a closed special piece: a code, a tree of walks and an isomorphism. -/
abbrev ClosedCert : Type := ClosedCode × (ℕ × List (List ℕ)) × IsoCert

/-- **The test of a closed special piece.** -/
def closedKindTest (x : PieceInput) (t : ClosedCert) : Bool :=
  decide (sideList x.1 = []) && isClosedCode t.1 && treeTest x.1 t.2.1.1 t.2.1.2 &&
    isoTest (piecePresentation x t.2.1.2) (closedPresentation t.1) t.2.2

/-- **The test decides isomorphism of the groups of closed codes.** -/
theorem nonempty_closedCode_iso_iff {c d : ClosedCode} (hc : isClosedCode c = true)
    (hd : isClosedCode d = true) :
    Nonempty (listedGroup (closedPresentation c) ≃* listedGroup (closedPresentation d)) ↔
      closedTest c d = true := by
  rcases c with c | c <;> rcases d with d | d
  · exact ClosedFibred.nonempty_code_iso_iff hc hd
  · exact iff_of_false (fun ⟨e⟩ => (isEmpty_seifert_sol hc hd).false e) Bool.false_ne_true
  · exact iff_of_false (fun ⟨e⟩ => (isEmpty_seifert_sol hd hc).false e.symm)
      Bool.false_ne_true
  · exact Sol.nonempty_code_iso_iff hc hd

section Computability

open Primrec

/-- The presentation of a closed code is primitive recursive. -/
theorem primrec_closedPresentation : Primrec closedPresentation :=
  (Primrec.sumCasesOn Primrec.id
    (ClosedFibred.primrec_presentation.comp snd).to₂
    (primrec_solPresentation.comp snd).to₂).of_eq fun c => by rcases c with c | c <;> rfl

/-- Validity of a closed code is primitive recursive. -/
theorem primrec_isClosedCode : Primrec isClosedCode :=
  (Primrec.sumCasesOn Primrec.id (primrec_isNormalCode.comp snd).to₂
    (primrec_isSolCode.comp snd).to₂).of_eq fun c => by rcases c with c | c <;> rfl

/-- The test of isomorphism is primitive recursive. -/
theorem primrec_closedTest : Primrec₂ closedTest := by
  refine (Primrec.sumCasesOn (fst (α := ClosedCode) (β := ClosedCode))
    (Primrec.sumCasesOn (snd.comp fst)
      (primrec_seifertTest.comp ((snd.comp fst).pair snd)).to₂ (Primrec.const false).to₂).to₂
    (Primrec.sumCasesOn (snd.comp fst) (Primrec.const false).to₂
      (primrec_solTest.comp ((snd.comp fst).pair snd)).to₂).to₂).of_eq fun z => ?_
  rcases z with ⟨c | c, d | d⟩ <;> rfl

/-- **The test of a closed special piece is primitive recursive.** -/
theorem primrec_closedKindTest : Primrec₂ closedKindTest := by
  have hx : Primrec fun z : PieceInput × ClosedCert => z.1.1 := fst.comp fst
  have hP : Primrec fun z : PieceInput × ClosedCert => piecePresentation z.1 z.2.2.1.2 :=
    primrec_piecePresentation.comp fst (snd.comp (fst.comp (snd.comp snd)))
  have hC : Primrec fun z : PieceInput × ClosedCert => closedPresentation z.2.1 :=
    primrec_closedPresentation.comp (fst.comp snd)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (primrec_sideList.comp hx) (Primrec.const [])).decide
    (primrec_isClosedCode.comp (fst.comp snd)))
    ((primrec_treeTest.comp (hx.pair (fst.comp (snd.comp snd)))).of_eq fun _ => rfl))
    ((primrec_isoTest.comp ((hP.pair hC).pair (snd.comp (snd.comp snd)))).of_eq fun _ => rfl)

end Computability

/-- **Questions between closed special pieces are refutable.** -/
theorem hasRefutation_closed
    (hclosed : ∀ (x y : PieceInput) (e : Bool) (a b : ℕ) (P Q : List (List ℕ)),
      IsPiece x → IsPiece y → sideList x.1 = [] → sideList y.1 = [] →
      treeTest x.1 a P = true → treeTest y.1 b Q = true →
      (SignedHomeo x y e ↔
        Nonempty (listedGroup (piecePresentation x P) ≃* listedGroup (piecePresentation y Q)))) :
    HasRefutation (fun p : (PieceInput × PieceInput) × Bool => IsPiece p.1.1 ∧ IsPiece p.1.2)
      (fun p => SignedHomeo p.1.1 p.1.2 p.2)
      fun p => (∃ s, closedKindTest p.1.1 s = true) ∧ ∃ t, closedKindTest p.1.2 t = true := by
  have key : ∀ (p : (PieceInput × PieceInput) × Bool) s t, IsPiece p.1.1 → IsPiece p.1.2 →
      closedKindTest p.1.1 s = true → closedKindTest p.1.2 t = true →
      (closedTest s.1 t.1 = true ↔ SignedHomeo p.1.1 p.1.2 p.2) := by
    intro p s t hx hy hs ht
    simp only [closedKindTest, Bool.and_eq_true, decide_eq_true_eq] at hs ht
    obtain ⟨⟨⟨hxs, hc⟩, htree⟩, hi⟩ := hs
    obtain ⟨⟨⟨hys, hd⟩, htree'⟩, hi'⟩ := ht
    obtain ⟨e, -⟩ := exists_mulEquiv_of_isoTest hi
    obtain ⟨e', -⟩ := exists_mulEquiv_of_isoTest hi'
    rw [hclosed _ _ p.2 _ _ _ _ hx hy hxs hys htree htree', ← nonempty_closedCode_iso_iff hc hd]
    exact ⟨fun ⟨f⟩ => ⟨e.trans (f.trans e'.symm)⟩, fun ⟨f⟩ => ⟨e.symm.trans (f.trans e')⟩⟩
  exact HasRefutation.within (same := fun s t : ClosedCert => closedTest s.1 t.1)
    primrec_closedKindTest
    (primrec_closedTest.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂
    fun p s t hH hs ht => key p s t hH.1 hH.2 hs ht

end LowDimensionalTopology.Refuter
