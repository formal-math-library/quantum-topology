import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Cancel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Equivalence

/-!
# Adjoining a strip to a tangle diagram

Brackets of diagrams filling `attach` and `stack`, and the straight complex up to equivalence of
degree zero: the means by which a crossing is adjoined at the rim and cancelled by the opposite
crossing through the second move (Bar-Natan, Lemmas 8.8 and 8.9).
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory ArcCode

variable {m : ℕ}

/-- Brackets filling `attach` are the family of its two factors. -/
theorem tensorComplex_attach_bracket (T : ∀ i, VirtualTangleDiagram (attachHoles m i))
    (hT : ∀ i, (T i).IsPlanar) :
    ((attach m).cobFunctor ℤ).tensorComplex (fun i => (T i).bracket ℤ (hT i)) =
      attachComplex ((T 0).bracket ℤ (hT 0)) ((T 1).bracket ℤ (hT 1)) := by
  have h : (fun i => (T i).bracket ℤ (hT i)) =
      attachFamily ((T 0).bracket ℤ (hT 0)) ((T 1).bracket ℤ (hT 1)) :=
    funext fun i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rfl
  congr 1

/-- Brackets filling `stack` are the family of its two factors. -/
theorem tensorComplex_stack_bracket (T : ∀ i, VirtualTangleDiagram (stackHoles m i))
    (hT : ∀ i, (T i).IsPlanar) :
    ((stack m).cobFunctor ℤ).tensorComplex (fun i => (T i).bracket ℤ (hT i)) =
      stackComplex ((T 0).bracket ℤ (hT 0)) ((T 1).bracket ℤ (hT 1)) := by
  have h : (fun i => (T i).bracket ℤ (hT i)) =
      stackFamily ((T 0).bracket ℤ (hT 0)) ((T 1).bracket ℤ (hT 1)) :=
    funext fun i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rfl
  congr 1

/-- Two stacked strips that one bigon reduces to parallel strands cancel. -/
theorem areEquivalentInDegreeZero_straightComplex
    {s : ∀ i, Fin (stackHoles m i) → Bool} {t : Fin (m + m) → Bool}
    {s₀ : ∀ i, Fin (noHoles i) → Bool} (E : ArcCode (stackHoles m) (m + m))
        (hEdir : E.IsDirected s t)
    (hE : E = stack m) (I : ArcCode (noHoles) (m + m)) (hIdir : I.IsDirected s₀ t)
    (hI : I = straight m) (T : ∀ i, VirtualTangleDiagram (stackHoles m i))
    (hs : ∀ i, (T i).isInward = s i) (hT : ∀ i, (T i).IsPlanar)
    (P : ∀ i, VirtualTangleDiagram (noHoles i)) (hP : ∀ i, (P i).isInward = s₀ i)
    (h : (E.orientedFill hEdir T hs).IsReidemeisterTwo (I.orientedFill hIdir P hP)) :
    AreEquivalentInDegreeZero (straightComplex ℤ m)
      (stackComplex ((T 0).bracket ℤ (hT 0)) ((T 1).bracket ℤ (hT 1))) := by
  have hP' : ∀ i, (P i).IsPlanar := fun i => i.elim0
  have h₁ := areEquivalentInDegreeZero_fill (R := ℤ) T hT E hEdir hs
  have h₂ := areEquivalentInDegreeZero_fill (R := ℤ) P hP' I hIdir hP
  have h₃ : AreEquivalentInDegreeZero
      ((E.orientedFill hEdir T hs).bracket ℤ (E.isPlanar_orientedFill hEdir T hs hT))
      ((I.orientedFill hIdir P hP).bracket ℤ (I.isPlanar_orientedFill hIdir P hP hP')) :=
    areEquivalentInDegreeZero_of_isReidemeisterTwo h _ _
  have key := (h₁.trans (h₃.trans h₂.symm)).symm
  obtain rfl : E = stack m := hE
  obtain rfl : I = straight m := hI
  rw [← tensorComplex_stack_bracket T hT]
  convert key using 2

end Canon.BarNatan

end
