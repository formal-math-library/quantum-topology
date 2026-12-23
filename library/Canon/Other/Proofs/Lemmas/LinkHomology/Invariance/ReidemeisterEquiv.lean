import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterOne
import Canon.Other.Proofs.Lemmas.LinkHomology.Invariance.ReidemeisterTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleNormalise

/-!
# Khovanov homology of Reidemeister equivalent diagrams

Isomorphisms of codes and the three moves leave Khovanov homology unchanged in every bidegree,
so it depends only on the class of a planar oriented diagram.
-/

namespace Canon.LinkHomology

open LinkDiagram

variable (R : Type*) [CommRing R]

/-- Reidemeister equivalent planar diagrams have isomorphic Khovanov homology in every
bidegree. -/
theorem nonempty_khovanovHomology_equiv_of_reidemeisterEquiv {D D' : LinkDiagram}
    (hD : D.IsPlanar) (h : D.ReidemeisterEquiv D') (i j : ℤ) :
    Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j) := by
  suffices H : (D.IsPlanar ↔ D'.IsPlanar) ∧ (D.IsPlanar →
      Nonempty (khovanovHomology R D i j ≃ₗ[R] khovanovHomology R D' i j)) from H.2 hD
  clear hD
  have hmove : ∀ E E' : LinkDiagram, E.IsPlanar → E'.IsPlanar →
      E.IsReidemeisterOne E' ∨ E.IsReidemeisterTwo E' ∨ E.IsReidemeisterThree E' →
      Nonempty (khovanovHomology R E i j ≃ₗ[R] khovanovHomology R E' i j) := by
    rintro E E' hE hE' (h | h | h)
    · exact nonempty_khovanovHomology_equiv_of_isReidemeisterOne R hE hE' h i j
    · exact nonempty_khovanovHomology_equiv_of_isReidemeisterTwo R hE hE' h i j
    · have hsign : ∀ v : Bool, (Finset.univ.filter fun c => E'.isPositive c = v).card =
          (Finset.univ.filter fun c => E.isPositive c = v).card := fun v => by
        obtain ⟨-, a, b, c, s, t, u, e, -, hs, -⟩ := h
        exact (Finset.card_equiv e fun c => by simp [hs]).symm
      exact (bracketEquivalent_of_isReidemeisterThree h hE hE').nonempty_linearEquiv hE hE'
        (hsign true) (hsign false) i j
  induction h with
  | rel x y r =>
    rcases r with h | ⟨x', y', h₁, h₂, hx', hy', h⟩
    · exact ⟨h.toUnoriented.isPlanar_iff,
        fun hx => nonempty_khovanovHomology_equiv_of_isIso R h hx i j⟩
    · have hx := h₁.toUnoriented.isPlanar_iff.2 hx'
      have hy := h₂.toUnoriented.isPlanar_iff.2 hy'
      refine ⟨iff_of_true hx hy, fun _ => ?_⟩
      obtain ⟨e₁⟩ := nonempty_khovanovHomology_equiv_of_isIso R h₁ hx i j
      obtain ⟨e₂⟩ := nonempty_khovanovHomology_equiv_of_isIso R h₂ hy i j
      rcases h with h | h
      · obtain ⟨e⟩ := hmove _ _ hx' hy' h
        exact ⟨e₁.trans (e.trans e₂.symm)⟩
      · obtain ⟨e⟩ := hmove _ _ hy' hx' h
        exact ⟨e₁.trans (e.symm.trans e₂.symm)⟩
  | refl x => exact ⟨Iff.rfl, fun _ => ⟨.refl R _⟩⟩
  | symm x y _ ih =>
    exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).map LinearEquiv.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hx => ?_⟩
    obtain ⟨e₁⟩ := ih₁.2 hx
    obtain ⟨e₂⟩ := ih₂.2 (ih₁.1.1 hx)
    exact ⟨e₁.trans e₂⟩

end Canon.LinkHomology
