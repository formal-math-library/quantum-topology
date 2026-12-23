/-
A refuter for pieces presented by codes with choices and witnesses.
-/
import Canon.Lemmas.LowDimensionalTopology.Computability.ChoiceRefutation
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ChoiceCode
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceMaps

/-!
# The refuter of two split pieces

Two pieces are presented by tested codes with certificates of their vertices and a tested table of
members.  A parity keeping isomorphism of the code groups lies in a choice with a solvable system,
and all witnesses in that choice are as good as it.  Conversely every choice with a solvable
system has a witness.  So the absence of a signed homeomorphism has certificates: for each choice
an obstruction of its systems or a witness with a certificate against its map of the pieces.

## Main definitions

* `LowDimensionalTopology.Refuter.SplitSide`, `LowDimensionalTopology.Refuter.SplitDescr`,
  `LowDimensionalTopology.Refuter.splitTest`, `LowDimensionalTopology.Refuter.SplitInterface`.

## Main results

* `LowDimensionalTopology.Refuter.exists_splitRefuter`.
-/

open Computability.IntegerSystem LowDimensionalTopology.GraphSystems
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- A code that presents a piece, with a certificate of its vertices. -/
abbrev SplitSide (σ : Type) : Type := (PieceCode × PresentedCert) × σ

/-- The two sides and a certified table of members. -/
abbrev SplitDescr (σ ν : Type) : Type := (SplitSide σ × SplitSide σ) × MemberTable × ν

/-- A question of the piece problem. -/
abbrev SignQuestion : Type := (PieceInput × PieceInput) × Bool

/-- The parity of a code. -/
def IsCodeParity (C : PieceCode)
    (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2)) : Prop :=
  ∀ w, χ (listedVal _ w) =
    parityVal (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 w)

variable {σ ν ω : Type}

/-- The presentation of the code on a side. -/
abbrev SplitSide.presentation (s : SplitSide σ) : Presentation :=
  s.1.1.1.toGraphCode.presentation

/-- A side is tested. -/
def sideTest (vertexTest : PieceCode → σ → Bool) (x : PieceInput) (s : SplitSide σ) : Bool :=
  s.1.1.isStandard && presentedTest x s.1.1 s.1.2 && vertexTest s.1.1 s.2

/-- **The test of a description of a question.** -/
def splitTest (vertexTest : PieceCode → σ → Bool)
    (tableTest : SplitSide σ × SplitSide σ → MemberTable × ν → Bool) (p : SignQuestion)
    (D : SplitDescr σ ν) : Bool :=
  sideTest vertexTest p.1.1 D.1.1 && sideTest vertexTest p.1.2 D.1.2 && tableTest D.1 D.2

/-- The choices of a description. -/
def splitChoices (ends : PieceCode → EndsCode) (D : SplitDescr σ ν) : List Choice :=
  choices (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1

/-- The system of a choice of a description. -/
def splitSystem (ends : PieceCode → EndsCode) (D : SplitDescr σ ν) (c : Choice) :
    List (List ℤ × ℤ) :=
  choiceSystem (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1 c

/-- A witness against a choice: a map of the codes in the choice, and a certificate against its
map of the pieces. -/
def splitBad (witness : SplitDescr σ ν → Choice → ω → Bool) (words : ω → List GenWord)
    (p : SignQuestion) (D : SplitDescr σ ν) (c : Choice) (w : ω × BadMapCert) : Bool :=
  witness D c w.1 &&
    badMapTest p D.1.1.1.2.1.2 D.1.2.1.2.1.2 (pieceWords D.1.1.1.2 D.1.2.1.2 (words w.1)) w.2

/-- **What the refuter of split pieces takes from the vertices, the choices and the spaces.** -/
structure SplitInterface (σ ν ω : Type) [Primcodable σ] [Primcodable ν] [Primcodable ω] where
  /-- The test of the vertices of a code. -/
  vertexTest : PieceCode → σ → Bool
  /-- The test of a table of members. -/
  tableTest : SplitSide σ × SplitSide σ → MemberTable × ν → Bool
  /-- The numbering of a code. -/
  ends : PieceCode → EndsCode
  /-- The test that a witness lies in a choice. -/
  witness : SplitDescr σ ν → Choice → ω → Bool
  /-- The images of the generators under the map of a witness. -/
  words : ω → List GenWord
  /-- The test of the vertices is primitive recursive. -/
  primrec_vertexTest : Primrec₂ vertexTest
  /-- The test of a table is primitive recursive. -/
  primrec_tableTest : Primrec₂ tableTest
  /-- The numbering is primitive recursive. -/
  primrec_ends : Primrec ends
  /-- The test of a witness is primitive recursive. -/
  primrec_witness :
    Primrec fun z : SplitDescr σ ν × Choice × ω => witness z.1 z.2.1 z.2.2
  /-- The images are found primitive recursively. -/
  primrec_words : Primrec words
  /-- A signed homeomorphism gives a good isomorphism that keeps the parities. -/
  exists_good : ∀ (p : SignQuestion) (a b : ℕ) (P Q : List (List ℕ))
    (π : pieceGroup p.1.1 P →* Multiplicative (ZMod 2))
    (π' : pieceGroup p.1.2 Q →* Multiplicative (ZMod 2)),
    IsPiece p.1.1 → IsPiece p.1.2 →
    ListedGroup.treeTest p.1.1.1 a P = true → ListedGroup.treeTest p.1.2.1 b Q = true →
    IsMirrorParity p.1.1 P π → IsMirrorParity p.1.2 Q π' → SignedHomeo p.1.1 p.1.2 p.2 →
      ∃ Ψ : pieceGroup p.1.1 P ≃* pieceGroup p.1.2 Q,
        IsGoodMap p P Q Ψ.toMonoidHom ∧ ∀ g, π' (Ψ g) = π g
  /-- A good isomorphism gives a signed homeomorphism. -/
  signedHomeo_of_good : ∀ (p : SignQuestion) (a b : ℕ) (P Q : List (List ℕ)),
    IsPiece p.1.1 → IsPiece p.1.2 →
    ListedGroup.treeTest p.1.1.1 a P = true → ListedGroup.treeTest p.1.2.1 b Q = true →
    ∀ Ψ : pieceGroup p.1.1 P ≃* pieceGroup p.1.2 Q,
      IsGoodMap p P Q Ψ.toMonoidHom → SignedHomeo p.1.1 p.1.2 p.2
  /-- A witness is an isomorphism of the codes. -/
  exists_mulEquiv : ∀ (p : SignQuestion) (D : SplitDescr σ ν) (c : Choice) (w : ω),
    IsPiece p.1.1 → IsPiece p.1.2 → splitTest vertexTest tableTest p D = true →
      witness D c w = true →
      ∃ Φ : listedGroup D.1.1.presentation ≃* listedGroup D.1.2.presentation,
        ∀ v, Φ (listedVal _ v) = listedVal _ (substitute (words w) v)
  /-- An isomorphism that keeps the parities lies in a choice with a solvable system, whose
  witnesses are good wherever it is. -/
  exists_choice : ∀ (p : SignQuestion) (D : SplitDescr σ ν)
    (χ : listedGroup D.1.1.presentation →* Multiplicative (ZMod 2))
    (χ' : listedGroup D.1.2.presentation →* Multiplicative (ZMod 2))
    (Ψ : listedGroup D.1.1.presentation ≃* listedGroup D.1.2.presentation),
    IsPiece p.1.1 → IsPiece p.1.2 → splitTest vertexTest tableTest p D = true →
    IsCodeParity D.1.1.1.1 χ → IsCodeParity D.1.2.1.1 χ' → (∀ g, χ' (Ψ g) = χ g) →
      ∃ c ∈ choices (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1,
        IsSolvable (choiceSystem (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1 c) ∧
        ∀ (w : ω) (Φ : listedGroup D.1.1.presentation ≃* listedGroup D.1.2.presentation)
          (e : pieceGroup p.1.1 D.1.1.1.2.1.2 ≃* listedGroup D.1.1.presentation)
          (e' : pieceGroup p.1.2 D.1.2.1.2.1.2 ≃* listedGroup D.1.2.presentation),
          witness D c w = true →
          (∀ v, Φ (listedVal _ v) = listedVal _ (substitute (words w) v)) →
          IsMirrorParity p.1.1 D.1.1.1.2.1.2 (χ.comp e.toMonoidHom) →
          IsMirrorParity p.1.2 D.1.2.1.2.1.2 (χ'.comp e'.toMonoidHom) →
          IsGoodMap p D.1.1.1.2.1.2 D.1.2.1.2.1.2
            (e'.symm.toMonoidHom.comp (Ψ.toMonoidHom.comp e.toMonoidHom)) →
          IsGoodMap p D.1.1.1.2.1.2 D.1.2.1.2.1.2
            (e'.symm.toMonoidHom.comp (Φ.toMonoidHom.comp e.toMonoidHom))
  /-- A choice with a solvable system has a witness. -/
  exists_witness : ∀ (p : SignQuestion) (D : SplitDescr σ ν),
    IsPiece p.1.1 → IsPiece p.1.2 → splitTest vertexTest tableTest p D = true →
    ∀ c ∈ choices (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1,
      IsSolvable (choiceSystem (ends D.1.1.1.1) (ends D.1.2.1.1) D.2.1 c) →
        ∃ w, witness D c w = true

section Computability

open Primrec

variable [Primcodable σ] [Primcodable ν] [Primcodable ω] (I : SplitInterface σ ν ω)

/-- The test of a side is primitive recursive. -/
theorem primrec_sideTest : Primrec₂ (sideTest I.vertexTest) :=
  (Primrec.and.comp
    (Primrec.and.comp (PieceCode.primrec_isStandard.comp (fst.comp (fst.comp snd)))
      ((primrec_presentedTest.comp
        ((fst.pair (fst.comp (fst.comp snd))).pair (snd.comp (fst.comp snd)))).of_eq fun _ => rfl))
    (I.primrec_vertexTest.comp (fst.comp (fst.comp snd)) (snd.comp snd))).to₂

/-- The test of a description is primitive recursive. -/
theorem primrec_splitTest : Primrec₂ (splitTest I.vertexTest I.tableTest) :=
  (Primrec.and.comp
    (Primrec.and.comp
      ((primrec_sideTest I).comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd)))
      ((primrec_sideTest I).comp (snd.comp (fst.comp fst)) (snd.comp (fst.comp snd))))
    (I.primrec_tableTest.comp (fst.comp snd) (snd.comp snd))).to₂

/-- The choices of computed numberings are primitive recursive. -/
theorem primrec_placedChoices {δ : Type} [Primcodable δ] {T T' : δ → EndsCode}
    {tab : δ → MemberTable} (hT : Primrec T) (hT' : Primrec T') (htab : Primrec tab) :
    Primrec fun D => choices (T D) (T' D) (tab D) :=
  primrec_choices.comp ((hT.pair hT').pair htab)

/-- The systems of choices of computed numberings are primitive recursive. -/
theorem primrec_placedSystem {δ : Type} [Primcodable δ] {T T' : δ → EndsCode}
    {tab : δ → MemberTable} (hT : Primrec T) (hT' : Primrec T') (htab : Primrec tab) :
    Primrec₂ fun (D : δ) (c : Choice) => choiceSystem (T D) (T' D) (tab D) c :=
  (primrec_choiceSystem.comp (((hT.pair hT').comp fst).pair ((htab.comp fst).pair snd))).to₂

/-- The numbering of a side is primitive recursive. -/
theorem primrec_sideEnds : Primrec fun s : SplitSide σ => I.ends s.1.1 :=
  I.primrec_ends.comp (fst.comp fst)

/-- The choices of a description are primitive recursive. -/
theorem primrec_splitChoices : Primrec (splitChoices (σ := σ) (ν := ν) I.ends) :=
  primrec_placedChoices (δ := SplitDescr σ ν) ((primrec_sideEnds I).comp (fst.comp fst))
    ((primrec_sideEnds I).comp (snd.comp fst)) (fst.comp snd)

/-- The system at a place is primitive recursive. -/
theorem primrec_splitSystem : Primrec₂ (splitSystem (σ := σ) (ν := ν) I.ends) :=
  primrec_placedSystem (δ := SplitDescr σ ν) ((primrec_sideEnds I).comp (fst.comp fst))
    ((primrec_sideEnds I).comp (snd.comp fst)) (fst.comp snd)

/-- The test against a computed map of pieces is primitive recursive. -/
theorem primrec_placedBad {ξ : Type} [Primcodable ξ] {p : ξ → SignQuestion}
    {t t' : ξ → PresentedCert} {F : ξ → List GenWord} {q : ξ → BadMapCert} (hp : Primrec p)
    (ht : Primrec t) (ht' : Primrec t') (hF : Primrec F) (hq : Primrec q) :
    Primrec fun x => badMapTest (p x) (t x).1.2 (t' x).1.2
      (pieceWords (t x) (t' x) (F x)) (q x) := by
  have hP : Primrec fun x => (p x, (t x).1.2, (t' x).1.2) :=
    hp.pair ((snd.comp (fst.comp ht)).pair (snd.comp (fst.comp ht')))
  have hwords : Primrec fun x => pieceWords (t x) (t' x) (F x) :=
    primrec_pieceWords.comp ((ht.pair ht').pair hF)
  exact primrec_badMapTest.comp (hP.pair (hwords.pair hq))

/-- A computed witness test with the test against its map of pieces is primitive recursive. -/
theorem primrec_witnessBad {δ γ θ : Type} [Primcodable δ] [Primcodable γ] [Primcodable θ]
    {W : δ → γ → θ → Bool} {t t' : δ → PresentedCert} {F : θ → List GenWord}
    (hW : Primrec fun z : δ × γ × θ => W z.1 z.2.1 z.2.2) (ht : Primrec t) (ht' : Primrec t')
    (hF : Primrec F) :
    Primrec fun x : (SignQuestion × δ) × γ × θ × BadMapCert => W x.1.2 x.2.1 x.2.2.1 &&
      badMapTest x.1.1 (t x.1.2).1.2 (t' x.1.2).1.2 (pieceWords (t x.1.2) (t' x.1.2) (F x.2.2.1))
        x.2.2.2 := by
  let ξ := (SignQuestion × δ) × γ × θ × BadMapCert
  have hD : Primrec fun x : ξ => x.1.2 := snd.comp fst
  have hq : Primrec fun x : ξ => x.1.1 := fst.comp fst
  have hθ : Primrec fun x : ξ => x.2.2.1 := fst.comp (snd.comp snd)
  have hc : Primrec fun x : ξ => x.2.2.2 := snd.comp (snd.comp snd)
  have h1 : Primrec fun x : ξ => t x.1.2 := ht.comp hD
  have h2 : Primrec fun x : ξ => t' x.1.2 := ht'.comp hD
  have h3 : Primrec fun x : ξ => F x.2.2.1 := hF.comp hθ
  have hw : Primrec fun x : ξ => W x.1.2 x.2.1 x.2.2.1 :=
    (hW.comp (g := fun x : ξ => (x.1.2, x.2.1, x.2.2.1))
      (hD.pair ((fst.comp snd).pair hθ))).of_eq fun _ => rfl
  have hb := primrec_placedBad (ξ := ξ) (p := fun x => x.1.1) (t := fun x => t x.1.2)
    (t' := fun x => t' x.1.2) (F := fun x => F x.2.2.1) (q := fun x => x.2.2.2) hq h1 h2 h3 hc
  exact Primrec.and.comp hw hb

/-- The test of a witness against a choice is primitive recursive. -/
theorem primrec_splitBad :
    Primrec fun x : (SignQuestion × SplitDescr σ ν) × Choice × ω × BadMapCert =>
      splitBad I.witness I.words x.1.1 x.1.2 x.2.1 x.2.2 :=
  primrec_witnessBad (δ := SplitDescr σ ν) (γ := Choice)
    (W := fun D c w => I.witness D c w) (t := fun D => D.1.1.1.2) (t' := fun D => D.1.2.1.2)
    I.primrec_witness
    (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (snd.comp fst))) I.primrec_words

end Computability

/-- **Split pieces without a signed homeomorphism have certificates.** -/
theorem exists_splitRefuter [Primcodable σ] [Primcodable ν] [Primcodable ω]
    (I : SplitInterface σ ν ω) :
    ∃ refute : SignQuestion →
        SplitDescr σ ν × List ((ℕ × List ℤ) ⊕ (ω × BadMapCert)) → Bool,
      Primrec₂ refute ∧
      (∀ p a, IsPiece p.1.1 → IsPiece p.1.2 → refute p a = true →
        ¬ SignedHomeo p.1.1 p.1.2 p.2) ∧
      ∀ p, IsPiece p.1.1 → IsPiece p.1.2 →
        (∃ D, splitTest I.vertexTest I.tableTest p D = true) →
        ¬ SignedHomeo p.1.1 p.1.2 p.2 → ∃ a, refute p a = true := by
  have hparity : ∀ {p : SignQuestion} {D : SplitDescr σ ν},
      splitTest I.vertexTest I.tableTest p D = true →
      ∃ χ χ', IsCodeParity D.1.1.1.1 χ ∧ IsCodeParity D.1.2.1.1 χ' ∧
        presentedTest p.1.1 D.1.1.1.1 D.1.1.1.2 = true ∧
        presentedTest p.1.2 D.1.2.1.1 D.1.2.1.2 = true := by
    intro p D h
    simp only [splitTest, sideTest, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hs, ht⟩, -⟩, ⟨hs', ht'⟩, -⟩, -⟩ := h
    obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hs).2.1
    obtain ⟨χ', hχ'⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hs').2.1
    exact ⟨χ, χ', hχ, hχ', ht, ht'⟩
  refine (exists_refutation_of_choices (H := fun p => IsPiece p.1.1 ∧ IsPiece p.1.2)
    (P := fun p => SignedHomeo p.1.1 p.1.2 p.2) (primrec_splitTest I) (primrec_splitChoices I)
    (primrec_splitSystem I) (primrec_splitBad I) ?_ ?_).imp fun refute h => ⟨h.1,
      fun p a hx hy ha => h.2.1 p a ⟨hx, hy⟩ ha, fun p hx hy => h.2.2 p ⟨hx, hy⟩⟩
  · rintro p D ⟨hx, hy⟩ hD hP
    obtain ⟨χ, χ', hχ, hχ', ht, ht'⟩ := hparity hD
    obtain ⟨e, e', htree, htree', hpar, hpar', hcomp⟩ := exists_pieceEquiv ht ht'
    obtain ⟨Ψ, hgood, hΨ⟩ := I.exists_good p _ _ _ _ _ _ hx hy htree htree' (hpar χ hχ)
      (hpar' χ' hχ') hP
    let Ψ₀ := e.symm.trans (Ψ.trans e')
    have hΨ₀ : ∀ g, χ' (Ψ₀ g) = χ g := fun g => by simpa [Ψ₀] using hΨ (e.symm g)
    obtain ⟨c, hc, hs, hgoodw⟩ := I.exists_choice p D χ χ' Ψ₀ hx hy hD hχ hχ' hΨ₀
    refine ⟨c, hc, hs, fun w => Bool.eq_false_iff.2 fun hw => ?_⟩
    simp only [splitBad, Bool.and_eq_true] at hw
    obtain ⟨Φ, hΦ⟩ := I.exists_mulEquiv p D c w.1 hx hy hD hw.1
    refine (exists_badMapTest_iff (hcomp _ Φ.toMonoidHom hΦ)).1 ⟨w.2, hw.2⟩
      (hgoodw w.1 Φ e e' hw.1 hΦ (hpar χ hχ) (hpar' χ' hχ') ?_)
    convert hgood using 1
    simp [Ψ₀, MonoidHom.ext_iff]
  · rintro p D ⟨hx, hy⟩ hD hP c hc hsol
    obtain ⟨χ, χ', -, -, ht, ht'⟩ := hparity hD
    obtain ⟨e, e', htree, htree', -, -, hcomp⟩ := exists_pieceEquiv ht ht'
    obtain ⟨w, hw⟩ := I.exists_witness p D hx hy hD c hc hsol
    obtain ⟨Φ, hΦ⟩ := I.exists_mulEquiv p D c w hx hy hD hw
    have hbad : ¬ IsGoodMap p _ _
        (e'.symm.toMonoidHom.comp (Φ.toMonoidHom.comp e.toMonoidHom)) := fun hg =>
      hP (I.signedHomeo_of_good p _ _ _ _ hx hy htree htree' (e.trans (Φ.trans e'.symm)) hg)
    obtain ⟨q, hq⟩ := (exists_badMapTest_iff (hcomp _ Φ.toMonoidHom hΦ)).2 hbad
    exact ⟨(w, q), by simp [splitBad, hw, hq]⟩

end LowDimensionalTopology.Refuter
