import Canon.WFoam.ChordSKTG

/-!
# The skeleta among the chord diagrams of degree zero

Every kind of signed knotted trivalent graphs has each of its graphs among the chord diagrams
without chords on it.

## Main results

* `WFoamB.SKTG.isOn_of_quot_eq`, `WFoamB.SKTG.of_mem_chordSpace_zero`.
-/

namespace WFoamB

open Diagram SKTG ChordRel

namespace SKTG

/-- A representative of the skeleton of a kind is a graph. -/
theorem isGraph_of_quot_eq (s : sKTGSig.Kind) {g : Diagram Unit}
    (hs : (Quot.mk _ g : SKTG.Skeleton) = s.1) : IsGraph g := by
  obtain ⟨g₀, hg₀, e⟩ := exists_on_kind s
  have key : ∀ a b, SameSkeleton a b → (IsGraph a ↔ IsGraph b) := fun a b h =>
    iff_of_true h.1 ⟨valid_of_relisted h.2 h.1.1, h.2.2.2.2.1 ▸ h.1.2⟩
  refine (Relation.EqvGen.rec (motive := fun a b _ => IsGraph a ↔ IsGraph b) key
    (fun _ => Iff.rfl) (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    (Quot.eqvGen_exact (e.trans hs.symm))).1 ?_
  exact SKTG.isGraph_skeleton hg₀.1

/-- A representative of the skeleton of a kind is a chord diagram on it without chords. -/
theorem isOn_of_quot_eq (s : sKTGSig.Kind) {g : Diagram Unit}
    (hs : (Quot.mk _ g : SKTG.Skeleton) = s.1) : ChordSpace.IsOn s g := by
  obtain ⟨g₀, hg₀, e⟩ := exists_on_kind s
  refine ⟨(isChordDiagram_iff_of_quot_eq (e.trans hs.symm)).1 (isChordDiagram_skeleton hg₀), ?_⟩
  rw [(isGraph_of_quot_eq s hs).skeleton_eq, hs]

/-- **The graph of every kind is a chord diagram without chords on it.** -/
theorem of_mem_chordSpace_zero {K : Type*} [Field K] (s : sKTGSig.Kind) {g : Diagram Unit}
    (hs : (Quot.mk _ g : SKTG.Skeleton) = s.1) : ChordSpace.of K g ∈ ChordSpace K s 0 :=
  Submodule.subset_span
    ⟨g, isOn_of_quot_eq s hs, by rw [(isGraph_of_quot_eq s hs).2]; rfl, rfl⟩

end SKTG

end WFoamB
