/-
The gaps at the frontier of a band disc are alike.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Coherent
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.RimPath

/-!
# The frontier gaps of a band disc

The frontier of a band disc is one path, along which inwardness of the upper gaps is kept.  So the
upper gaps at the frontier are all inward, or each is the lower gap of the sheet above it.

## Main results

* `PatternedComplex.Pattern.IsCutBandDisc.inward_or_coherent`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I : Point P.count → Prop}

/-- **The frontier gaps are all inward, or each is the lower gap of the sheet above.** -/
theorem IsCutBandDisc.inward_or_coherent (h : P.IsCutBandDisc s A I) (hs : P.IsCoorientation s) :
    (∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) ∨
      ∀ p, A p → ¬ I p → ∃ q, P.lowerGap s q = P.upperGap s p := by
  let J : Point P.count → Prop := fun p => P.IsInwardGap s (P.upperGap s p)
  have hflip : ∀ p, J p → J (P.flipPoint p) := fun p e => by
    show P.IsInwardGap s (P.upperGap s (P.flipPoint p))
    rw [upperGap_flipPoint hs]
    exact e.flipGap hs
  have harc : ∀ p, A p → ¬ I p → J p → J (P.arc p) := fun p hp hI e => by
    show P.IsInwardGap s (P.upperGap s (P.arc p))
    rw [upperGap_arc hs (h.strip p hp hI)]
    exact e.stripMate hs (h.strip p hp hI)
  have hglue : ∀ p, C.kind p.1 = .glued → J p → J (P.gluePoint p) := fun p hk e => by
    show P.IsInwardGap s (P.upperGap s (P.gluePoint p))
    rw [upperGap_gluePoint hs hk]
    exact e.glueGap hs (by rw [kind_upperGap, hk])
  have hpath : ∀ p q, Relation.EqvGen (P.IsRimStep A I) p q → (J p ↔ J q) := by
    intro p q hpq
    induction hpq with
    | rel p q e =>
      obtain ⟨hp, -, rfl | ⟨hI, rfl⟩ | ⟨-, hk, rfl⟩⟩ := e
      · exact ⟨hflip p, fun e => P.flipPoint_flipPoint p ▸ hflip _ e⟩
      · refine ⟨harc p hp hI, fun e => P.arc_arc p ▸ harc _ ((h.arc p).2 hp) ?_ e⟩
        exact fun e' => hI ((h.side_arc p).1 e')
      · exact ⟨hglue p hk, fun e => P.gluePoint_gluePoint p ▸
          hglue _ (by rw [fst_gluePoint, C.kind_glue, hk]) e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  by_cases hone : ∃ p, A p ∧ ¬ I p ∧ J p
  · obtain ⟨p, hp, hI, hJ⟩ := hone
    exact Or.inl fun q hq hqI => (hpath p q (h.eqvGen_rimStep ⟨hp, hI⟩ ⟨hq, hqI⟩)).1 hJ
  · exact Or.inr fun p hp hI =>
      exists_lowerGap_eq_of_not_isInwardGap (h.strip p hp hI) fun e => hone ⟨p, hp, hI, e⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
