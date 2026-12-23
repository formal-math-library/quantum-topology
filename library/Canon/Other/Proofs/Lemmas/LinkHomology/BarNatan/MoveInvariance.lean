import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketListing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Invariance of the bracket under code equivalence, from the three moves

If each move between planar codes keeps the bracket up to isomorphism in the homotopy category,
so does equivalence of codes, whatever the listings of the states.
-/

namespace Canon

namespace VirtualTangleDiagram

open CategoryTheory BarNatan

variable {b : ℕ} {k : Type*} [CommRing k] {D D' : VirtualTangleDiagram b}

/-- Being planar together with brackets isomorphic up to homotopy. -/
def BracketHomotopic (k : Type*) [CommRing k] (D D' : VirtualTangleDiagram b) : Prop :=
  (D.IsPlanar ↔ D'.IsPlanar) ∧ ∀ (hD : D.IsPlanar) (hD' : D'.IsPlanar),
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD'))

theorem bracketHomotopic_equivalence : Equivalence (BracketHomotopic (b := b) k) where
  refl _ := ⟨Iff.rfl, fun _ _ => ⟨Iso.refl _⟩⟩
  symm h := ⟨h.1.symm, fun hD hD' => let ⟨φ⟩ := h.2 hD' hD; ⟨φ.symm⟩⟩
  trans h h' := ⟨h.1.trans h'.1, fun hD hD'' =>
    let ⟨φ⟩ := h.2 hD (h.1.1 hD); let ⟨ψ⟩ := h'.2 (h.1.1 hD) hD''; ⟨φ ≪≫ ψ⟩⟩

/-- Equivalent codes have brackets isomorphic up to homotopy, if moves do so. -/
theorem MoveEquiv.bracketHomotopic
    (hone : ∀ E E' : VirtualTangleDiagram b, E.IsReidemeisterOne E' →
      ∀ (hE : E.IsPlanar) (hE' : E'.IsPlanar),
        Nonempty ((HomotopyCategory.quotient _ _).obj (E.bracket k hE) ≅
          (HomotopyCategory.quotient _ _).obj (E'.bracket k hE')))
    (htwo : ∀ E E' : VirtualTangleDiagram b, E.IsReidemeisterTwo E' →
      ∀ (hE : E.IsPlanar) (hE' : E'.IsPlanar),
        Nonempty ((HomotopyCategory.quotient _ _).obj (E.bracket k hE) ≅
          (HomotopyCategory.quotient _ _).obj (E'.bracket k hE')))
    (hthree : ∀ E E' : VirtualTangleDiagram b, E.IsReidemeisterThree E' →
      ∀ (hE : E.IsPlanar) (hE' : E'.IsPlanar),
        Nonempty ((HomotopyCategory.quotient _ _).obj (E.bracket k hE) ≅
          (HomotopyCategory.quotient _ _).obj (E'.bracket k hE')))
    (h : D.MoveEquiv D') : BracketHomotopic k D D' :=
  h.induction bracketHomotopic_equivalence
    (fun _ _ he => ⟨(he.toUnoriented).isPlanar_iff, fun hE hE' =>
      let ⟨φ⟩ := he.nonempty_bracket_iso (k := k) hE hE'
      ⟨(HomotopyCategory.quotient _ _).mapIso φ⟩⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', hone E E' hm⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', htwo E E' hm⟩)
    (fun E E' hE hE' hm => ⟨iff_of_true hE hE', hthree E E' hm⟩)

/-- Any two listings of the states of brackets that are isomorphic up to homotopy give such
brackets. -/
theorem BracketHomotopic.bracketAlong (h : BracketHomotopic k D D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) {ι ι' : ℤ → Type} [∀ r, Fintype (ι r)] [∀ r, Fintype (ι' r)]
    (e : ∀ r, ι r ≃ D.Layer r) (e' : ∀ r, ι' r ≃ D'.Layer r) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracketAlong k hD e) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracketAlong k hD' e')) := by
  obtain ⟨a⟩ := nonempty_bracketAlong_iso (k := k) hD e
  obtain ⟨c⟩ := nonempty_bracketAlong_iso (k := k) hD' e'
  obtain ⟨φ⟩ := h.2 hD hD'
  exact ⟨(HomotopyCategory.quotient _ _).mapIso a ≪≫ φ ≪≫
    (HomotopyCategory.quotient _ _).mapIso c.symm⟩

end VirtualTangleDiagram

end Canon
