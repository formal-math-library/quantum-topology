import Canon.Other.Proofs.Lemmas.Knot.Tangle.TriangleShapes
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance

/-!
# Reduction of invariance to local moves

Every move on a code is a move of a small code spliced into an outside part, and one shape of
triangle gives the others with the help of bigons. So invariance follows from compatibility of
the complexes with splicing, the kinks, the bigons and one triangle.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization VirtualTangleDiagram

/-- If shifted complexes are kept by splicing, and the two sides of each kink, of each bigon and of
the positive triangle with strands entering side by side have them, then so have codes joined by
moves. -/
theorem IsShiftedComplex.of_local_moves {n : ℕ}
    (hsplice : ∀ {b m} (O : VirtualTangleDiagram (b + m)) {L L' : VirtualTangleDiagram m}
      (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)
      (h' : ∀ j, O.isInward (Fin.natAdd b j) ≠ L'.isInward j),
      IsShiftedComplex n L L' → IsShiftedComplex n (splice O L h) (splice O L' h'))
    (hkink : ∀ s, IsShiftedComplex n (kinkAt s) (oneStrand ((kinkAt s).isInward 0)))
    (hbigon : ∀ p q s t hs, IsShiftedComplex n (bigonAt p q s t hs)
      (arcsPair ((bigonAt p q s t hs).isInward 0) ((bigonAt p q s t hs).isInward 1)))
    (htriangle : ∀ hs, IsShiftedComplex n (triangleAt true true true 1 3 1 hs)
      (slidTriangle true true true 1 3 1 hs))
    {b : ℕ} {D D' : VirtualTangleDiagram b} (hDD' : D.MoveEquiv D') :
    IsShiftedComplex n D D' := by
  have hiso : ∀ {b} {D D' : VirtualTangleDiagram b}, D.IsIso D' → IsShiftedComplex n D D' :=
    fun h => IsShiftedComplex.of_isIso n h
  have hr : ∀ b, Equivalence (IsShiftedComplex n (b := b)) := fun b =>
    ⟨fun E => hiso (isIso_refl E), IsShiftedComplex.symm, IsShiftedComplex.trans⟩
  have htwo : ∀ {b} {E E' : VirtualTangleDiagram b},
      E.IsReidemeisterTwo E' → IsShiftedComplex n E E' := by
    intro b E E' h
    obtain ⟨O, p, q, s, t, hs, h₁, h₂, hE, hE'⟩ := h.exists_splice
    exact (hiso hE).trans ((hsplice O h₁ h₂ (hbigon p q s t hs)).trans (hiso hE').symm)
  refine IsShiftedComplex.of_moves hiso ?_ (fun _ _ h => htwo h) ?_ hDD'
  · intro b E E' _ _ h
    obtain ⟨O, s, h₁, h₂, hE, hE'⟩ := h.exists_splice
    exact (hiso hE).trans ((hsplice O h₁ h₂ (hkink s)).trans (hiso hE').symm)
  · intro b E E' _ _ h
    obtain ⟨O, p, q, w, s, t, u, hs, h₁, h₂, hE, hE'⟩ := h.exists_splice
    have hlocal :=
      relatesSlide_all (IsShiftedComplex n) hr hiso hsplice htwo htriangle p q w s t u hs
    exact (hiso hE).trans ((hsplice O h₁ h₂ hlocal).trans (hiso hE').symm)

/-- If shifted complexes are kept by splicing, and the two sides of each kink, of each bigon and of
the positive triangle with strands entering side by side have them, then the complexes of any two
diagrams of a tangle differ by the shift of their crossings. -/
theorem exists_iso_shift_of_local_moves {n : ℕ}
    (hsplice : ∀ {b m} (O : VirtualTangleDiagram (b + m)) {L L' : VirtualTangleDiagram m}
      (h : ∀ j, O.isInward (Fin.natAdd b j) ≠ L.isInward j)
      (h' : ∀ j, O.isInward (Fin.natAdd b j) ≠ L'.isInward j),
      IsShiftedComplex n L L' → IsShiftedComplex n (splice O L h) (splice O L' h'))
    (hkink : ∀ s, IsShiftedComplex n (kinkAt s) (oneStrand ((kinkAt s).isInward 0)))
    (hbigon : ∀ p q s t hs, IsShiftedComplex n (bigonAt p q s t hs)
      (arcsPair ((bigonAt p q s t hs).isInward 0) ((bigonAt p q s t hs).isInward 1)))
    (htriangle : ∀ hs, IsShiftedComplex n (triangleAt true true true 1 3 1 hs)
      (slidTriangle true true true 1 3 1 hs))
    {a c : ℕ} (T : Tangle a c) (D D' : VirtualTangleDiagram (a + c)) (hD : D.Represents T)
    (hD' : D'.Represents T) (μ : Marking D) (μ' : Marking D') :
    ∃ h : D'.isInward = D.isInward,
      Nonempty (μ.tangleComplex n rfl ≅
        ((shiftFunctor n _ (D.numCrossings + D'.numCrossings : ZMod 2)
          0).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n h)) ∧
      ((D.numCrossings : ZMod 2) = D'.numCrossings →
        Nonempty (μ.tangleComplex n rfl ≅ μ'.tangleComplex n h)) :=
  (IsShiftedComplex.of_local_moves hsplice hkink hbigon htriangle
    (hD.moveEquiv hD' T.isIsotopic_refl)).exists_iso μ μ'

end Canon.LinkHomology.KhovanovRozansky
