/-
Certificates against maps of mirror groups of pieces given through maps of codes.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.IsoSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Presented

/-!
# Maps of pieces through maps of their codes

A map of the codes of two presented pieces gives a map of their mirror groups, with images of the
generators found from those of the three maps.  The map is good for the question when it keeps the
colours and has the sign, and the failure of this has searchable certificates.

## Main definitions

* `LowDimensionalTopology.Refuter.pieceList`, `LowDimensionalTopology.Refuter.IsGoodMap`.
* `LowDimensionalTopology.Refuter.pieceWords`, `LowDimensionalTopology.Refuter.badMapTest`.

## Main results

* `LowDimensionalTopology.Refuter.exists_pieceEquiv`, `LowDimensionalTopology.Refuter.exists_badMapTest_iff`.
* `LowDimensionalTopology.Refuter.primrec_pieceWords`, `LowDimensionalTopology.Refuter.primrec_badMapTest`.
-/

open LowDimensionalTopology.ListedGroup
open NormalSurfaces.Conjugacy (GenWord)
open NormalSurfaces (tetraList)

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- A piece with walks, as a signed list. -/
def pieceList (x : PieceInput) (P : List (List ℕ)) : SignedList :=
  ((x.1, P), sideList x.1, tetraList x.1, x.2.1)

/-- The mirror group of a piece along walks. -/
abbrev pieceGroup (x : PieceInput) (P : List (List ℕ)) : Type :=
  listedGroup (piecePresentation x P)

/-- A map of the mirror groups is good for the question: it keeps the colours and has the
sign. -/
def IsGoodMap (p : (PieceInput × PieceInput) × Bool) (P Q : List (List ℕ))
    (Ψ : pieceGroup p.1.1 P →* pieceGroup p.1.2 Q) : Prop :=
  MirrorKeepsColours (pieceList p.1.1 P) (pieceList p.1.2 Q) p.1.1.2.2 p.1.2.2.2 Ψ ∧
    MirrorHasSign (pieceList p.1.1 P) (pieceList p.1.2 Q) Ψ (signOf p.2)

/-- A parity that is odd exactly at the mirrors. -/
def IsMirrorParity (x : PieceInput) (P : List (List ℕ))
    (π : pieceGroup x P →* Multiplicative (ZMod 2)) : Prop :=
  ∀ k < (piecePresentation x P).1,
    π (listedVal _ [(k, true)]) = parityVal ((mirrorBits x.1 (sideList x.1)).getD k false)

/-- The images of a composite. -/
def composeWords (h₁ h₂ : List GenWord) : List GenWord :=
  h₁.map (substitute h₂)

/-- The images of a map of pieces through a map of their codes. -/
def pieceWords (t t' : PresentedCert) (F : List GenWord) : List GenWord :=
  composeWords (composeWords t.2.1.1.1 F) t'.2.2.1.1

/-- A certificate against a map: a colour or the sign fails. -/
abbrev BadMapCert : Type := ColourCert ⊕ SignCert

/-- **The test of a certificate against a map of pieces.** -/
def badMapTest (p : (PieceInput × PieceInput) × Bool) (P Q : List (List ℕ)) (h : List GenWord) :
    BadMapCert → Bool
  | .inl q => colourTest (pieceList p.1.1 P) (pieceList p.1.2 Q) p.1.1.2.2 p.1.2.2.2 h q
  | .inr q => signTest (pieceList p.1.1 P) (pieceList p.1.2 Q) (signOf p.2) h q

/-- **The images of a composite are found by substitution.** -/
theorem listedVal_composeWords {A B C : Presentation} {φ : listedGroup A →* listedGroup B}
    {ψ : listedGroup B →* listedGroup C} {h₁ h₂ : List GenWord}
    (h₁φ : ∀ w, φ (listedVal A w) = listedVal B (substitute h₁ w))
    (h₂ψ : ∀ w, ψ (listedVal B w) = listedVal C (substitute h₂ w)) (w : GenWord) :
    ψ (φ (listedVal A w)) = listedVal C (substitute (composeWords h₁ h₂) w) := by
  rw [h₁φ, listedVal_substitute, listedVal_substitute]
  refine DFunLike.congr_fun (FreeGroup.ext_hom (ψ.comp (FreeGroup.lift fun k =>
    listedVal B (h₁.getD k []))) (FreeGroup.lift fun k =>
      listedVal C ((composeWords h₁ h₂).getD k [])) fun k => ?_) (FreeGroup.mk w)
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, h₂ψ]
  rcases lt_or_ge k h₁.length with hk | hk
  · simp [composeWords, hk]
  · rw [List.getD_eq_default _ _ hk, List.getD_eq_default _ _ (by simpa [composeWords] using hk)]
    rfl

/-- A passing certificate of an isomorphism lists also the images under the inverse. -/
theorem exists_mulEquiv_symm_of_isoTest {A B : Presentation} {c : IsoCert}
    (h : isoTest A B c = true) :
    ∃ e : listedGroup A ≃* listedGroup B,
      (∀ w, e (listedVal A w) = listedVal B (substitute c.1.1.1 w)) ∧
        ∀ w, e.symm (listedVal B w) = listedVal A (substitute c.2.1.1 w) := by
  simp only [isoTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf, hg⟩, hfg⟩, hgf⟩ := h
  obtain ⟨φ, hφ⟩ := exists_hom_of_homTest hf
  obtain ⟨ψ, hψ⟩ := exists_hom_of_homTest hg
  exact ⟨φ.toMulEquiv ψ (comp_eq_id_of_inverseTest hφ hψ hfg)
    (comp_eq_id_of_inverseTest hψ hφ hgf), hφ, hψ⟩

/-- **A map of the codes of presented pieces is a map of the pieces**, with its images. -/
theorem exists_pieceEquiv {x y : PieceInput} {C C' : PieceCode} {t t' : PresentedCert}
    (ht : presentedTest x C t = true) (ht' : presentedTest y C' t' = true) :
    ∃ (e : pieceGroup x t.1.2 ≃* listedGroup C.1.toGraphCode.presentation)
      (e' : pieceGroup y t'.1.2 ≃* listedGroup C'.1.toGraphCode.presentation),
      treeTest x.1 t.1.1 t.1.2 = true ∧ treeTest y.1 t'.1.1 t'.1.2 = true ∧
      (∀ χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2),
        (∀ w, χ (listedVal _ w) =
          parityVal (LowDimensionalTopology.wordParity C.1.toGraphCode.presentation.1 C.2.1 w)) →
        IsMirrorParity x t.1.2 (χ.comp e.toMonoidHom)) ∧
      (∀ χ : listedGroup C'.1.toGraphCode.presentation →* Multiplicative (ZMod 2),
        (∀ w, χ (listedVal _ w) =
          parityVal (LowDimensionalTopology.wordParity C'.1.toGraphCode.presentation.1 C'.2.1 w)) →
        IsMirrorParity y t'.1.2 (χ.comp e'.toMonoidHom)) ∧
      ∀ (F : List GenWord) (Φ : listedGroup C.1.toGraphCode.presentation →*
          listedGroup C'.1.toGraphCode.presentation),
        (∀ w, Φ (listedVal _ w) = listedVal _ (substitute F w)) →
        ∀ w, (e'.symm.toMonoidHom.comp (Φ.comp e.toMonoidHom)) (listedVal _ w) =
          listedVal _ (substitute (pieceWords t t' F) w) := by
  simp only [presentedTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ht ht'
  obtain ⟨⟨htree, hi⟩, hpar⟩ := ht
  obtain ⟨⟨htree', hi'⟩, hpar'⟩ := ht'
  obtain ⟨e, he, -⟩ := exists_mulEquiv_symm_of_isoTest hi
  obtain ⟨e', he', he''⟩ := exists_mulEquiv_symm_of_isoTest hi'
  refine ⟨e, e', htree, htree', fun χ hχ k hk => ?_, fun χ hχ k hk => ?_, fun F Φ hΦ w => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he, listedVal_substitute_single, hχ,
      hpar k hk]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he', listedVal_substitute_single, hχ,
      hpar' k hk]
  · exact listedVal_composeWords (φ := Φ.comp e.toMonoidHom) (ψ := e'.symm.toMonoidHom)
      (fun v => listedVal_composeWords (φ := e.toMonoidHom) he hΦ v) he'' w

/-- **The failure to be good has exactly the passing certificates.** -/
theorem exists_badMapTest_iff {p : (PieceInput × PieceInput) × Bool} {P Q : List (List ℕ)}
    {h : List GenWord} {Ψ : pieceGroup p.1.1 P →* pieceGroup p.1.2 Q}
    (hΨ : ∀ w, Ψ (listedVal _ w) = listedVal _ (substitute h w)) :
    (∃ q, badMapTest p P Q h q = true) ↔ ¬ IsGoodMap p P Q Ψ := by
  rw [IsGoodMap, not_and_or, ← exists_colourTest_iff (col := p.1.1.2.2) (col' := p.1.2.2.2)
    (D := pieceList p.1.1 P) (D' := pieceList p.1.2 Q) hΨ,
    ← exists_signTest_iff (D := pieceList p.1.1 P) (D' := pieceList p.1.2 Q) hΨ]
  constructor
  · rintro ⟨q | q, hq⟩
    · exact Or.inl ⟨q, hq⟩
    · exact Or.inr ⟨q, hq⟩
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · exact ⟨.inl q, hq⟩
    · exact ⟨.inr q, hq⟩

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

/-- Signs are primitive recursive. -/
theorem primrec_signOf : Primrec signOf := Primrec.dom_bool _

/-- The signed list of a piece is primitive recursive. -/
theorem primrec_pieceList : Primrec₂ pieceList :=
  (((fst.comp fst).pair snd).pair ((primrec_sideList.comp (fst.comp fst)).pair
    ((NormalSurfaces.primrec_tetraList.comp (fst.comp fst)).pair
      (fst.comp (snd.comp fst))))).to₂

/-- The images of a composite are primitive recursive. -/
theorem primrec_composeWords : Primrec₂ composeWords :=
  (list_map fst (primrec_substitute.comp (snd.comp fst) snd).to₂).to₂

/-- **The images of a map of pieces are primitive recursive.** -/
theorem primrec_pieceWords :
    Primrec fun z : (PresentedCert × PresentedCert) × List GenWord =>
      pieceWords z.1.1 z.1.2 z.2 :=
  primrec_composeWords.comp
    (primrec_composeWords.comp (fst.comp (fst.comp (fst.comp (snd.comp (fst.comp fst))))) snd)
    (fst.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))

/-- **The test against a map of pieces is primitive recursive.** -/
theorem primrec_badMapTest :
    Primrec fun z : (((PieceInput × PieceInput) × Bool) × List (List ℕ) × List (List ℕ)) ×
        List GenWord × BadMapCert => badMapTest z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 := by
  let ζ := (((PieceInput × PieceInput) × Bool) × List (List ℕ) × List (List ℕ)) ×
    List GenWord × BadMapCert
  have hx : Primrec fun z : ζ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hy : Primrec fun z : ζ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have he : Primrec fun z : ζ => z.1.1.2 := snd.comp (fst.comp fst)
  have hh : Primrec fun z : ζ => z.2.1 := fst.comp snd
  have hD : Primrec fun z : ζ => (pieceList z.1.1.1.1 z.1.2.1, pieceList z.1.1.1.2 z.1.2.2) :=
    (primrec_pieceList.comp hx (fst.comp (snd.comp fst))).pair
      (primrec_pieceList.comp hy (snd.comp (snd.comp fst)))
  have hcol : Primrec fun z : ζ => ((pieceList z.1.1.1.1 z.1.2.1, pieceList z.1.1.1.2 z.1.2.2),
      (z.1.1.1.1.2.2, z.1.1.1.2.2.2), z.2.1) :=
    hD.pair (((snd.comp (snd.comp hx)).pair (snd.comp (snd.comp hy))).pair hh)
  have hsign : Primrec fun z : ζ => ((pieceList z.1.1.1.1 z.1.2.1, pieceList z.1.1.1.2 z.1.2.2),
      signOf z.1.1.2, z.2.1) := hD.pair ((primrec_signOf.comp he).pair hh)
  have hc : Primrec₂ fun (z : ζ) (q : ColourCert) =>
      colourTest (pieceList z.1.1.1.1 z.1.2.1) (pieceList z.1.1.1.2 z.1.2.2)
        z.1.1.1.1.2.2 z.1.1.1.2.2.2 z.2.1 q :=
    (primrec_colourTest.comp ((hcol.comp fst).pair snd)).to₂
  have hs : Primrec₂ fun (z : ζ) (q : SignCert) =>
      signTest (pieceList z.1.1.1.1 z.1.2.1) (pieceList z.1.1.1.2 z.1.2.2)
        (signOf z.1.1.2) z.2.1 q :=
    (primrec_signTest.comp ((hsign.comp fst).pair snd)).to₂
  refine (Primrec.sumCasesOn (snd.comp snd) hc hs).of_eq fun z => ?_
  rcases z.2.2 with q | q <;> rfl

end Computability

end LowDimensionalTopology.Refuter
