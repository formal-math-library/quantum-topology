import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Bigon
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Iso
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Kink
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Triangle
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# The value of a planar code is a Reidemeister invariant

Reidemeister equivalent planar codes have isotopic values.
-/

namespace Canon.LinkDiagram

open SlicedTangle CodeValue

variable {D D' : LinkDiagram} {w w' : Word}

/-- Planar codes on the two sides of one move have isotopic values. -/
theorem HasValue.of_move (hP : D.IsPlanar) (hP' : D'.IsPlanar)
    (h : D.IsReidemeisterOne D' ∨ D.IsReidemeisterTwo D' ∨ D.IsReidemeisterThree D')
    (hw : D.HasValue w) (hw' : D'.HasValue w') : PlainIsotopic [] [] w w' := by
  rcases h with ⟨c, s, e, hk, he, hp⟩ | ⟨c, d, s, t, e, hb, he, hp⟩ |
    ⟨hf, a, b, c, s, t, u, e, ht, hp, he⟩
  · exact hw.kink hP hP' hk (.uncoloured he hp) hw'
  · exact hw.bigon hP hP' hb (.uncoloured he hp) hw'
  · exact hw.triangle hP hP' ht e hp he (fun _ => rfl)
      (by rw [circleColours_uncoloured, circleColours_uncoloured, hf]) hw'

/-- Reidemeister equivalent planar codes have isotopic values. -/
theorem HasValue.of_reidemeisterEquiv (hP : D.IsPlanar) (hP' : D'.IsPlanar)
    (h : D.ReidemeisterEquiv D') (hw : D.HasValue w) (hw' : D'.HasValue w') :
    PlainIsotopic [] [] w w' := by
  suffices H : (D.IsPlanar ↔ D'.IsPlanar) ∧ (D.IsPlanar → D'.IsPlanar → ∀ w w',
      D.HasValue w → D'.HasValue w' → PlainIsotopic [] [] w w') from H.2 hP hP' w w' hw hw'
  clear hw hw' hP hP'
  induction h with
  | rel A B r =>
    rcases r with r | ⟨A₁, B₁, hA, hB, hA₁, hB₁, r⟩
    · exact ⟨r.toUnoriented.isPlanar_iff, fun hP _ w w' hw hw' =>
        hw.unique hP (HasValue.of_isIso r hw')⟩
    · have hA' := hA.toUnoriented.isPlanar_iff.2 hA₁
      have hB' := hB.toUnoriented.isPlanar_iff.2 hB₁
      refine ⟨iff_of_true hA' hB', fun _ _ w w' hw hw' => ?_⟩
      have hw₁ : A₁.HasValue w := HasValue.of_isIso hA.symm hw
      have hw₁' : B₁.HasValue w' := HasValue.of_isIso hB.symm hw'
      rcases r with r | r
      exacts [hw₁.of_move hA₁ hB₁ r hw₁', (hw₁'.of_move hB₁ hA₁ r hw₁).symm]
  | refl A => exact ⟨.rfl, fun hP _ _ _ hw hw' => hw.unique hP hw'⟩
  | symm A B _ ih =>
    exact ⟨ih.1.symm, fun hB hA w w' hw hw' => (ih.2 hA hB w' w hw' hw).symm⟩
  | trans A B C _ _ i j =>
    refine ⟨i.1.trans j.1, fun hA hC w w' hw hw' => ?_⟩
    obtain ⟨v, hv⟩ := exists_hasValue (i.1.1 hA)
    exact (i.2 hA (i.1.1 hA) w v hw hv).trans (j.2 (i.1.1 hA) hC v w' hv hw')

end Canon.LinkDiagram
