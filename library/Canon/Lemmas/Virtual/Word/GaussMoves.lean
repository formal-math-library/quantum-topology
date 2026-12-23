/-
The moves of virtual link diagrams and the moves of their signed Gauss codes.
-/
import Canon.Lemmas.Virtual.Word.ClassicalMoves
import Canon.Lemmas.Virtual.Word.Code
import Canon.Lemmas.Virtual.Word.FirstMove
import Canon.Lemmas.Virtual.Word.SecondMove
import Canon.Lemmas.Virtual.Word.ThirdMove

/-!
# Virtual link diagrams with related codes are equivalent

A move of signed Gauss codes is a renaming of the crossings, the removal of a kink or of a bigon, or
the exchange of passages in a triangle.  A move of virtual link diagrams acts on the codes of their
classical crossings as such a move.  Conversely two diagrams whose codes differ by such a move are
joined by moves of diagrams, since virtual moves join any two diagrams with the same code.

The result is due to Goussarov, Polyak and Viro.

## Main definitions and results

* `Reidemeister.GaussCode.Step`: a move of signed Gauss codes.
* `Virtual.step_diagramCode_of_move`: moves of diagrams are moves of codes.
* `Virtual.equivalent_of_step`: moves of codes come from moves of diagrams.
-/

open Diagram Reidemeister

namespace Reidemeister.GaussCode

variable {C C' : Type*} [DecidableEq C]

/-- A move of signed Gauss codes: `G'` is `G` with its crossings renamed, or `G` without a crossing
whose passages follow each other, or `G` without the two crossings of a bigon, or `G` with the
passages exchanged along the three sides of a triangle, up to the names of the crossings. -/
def Step (G : GaussCode C) (G' : GaussCode C') : Prop :=
  G.Iso G' ∨
  (∃ (x : C) (f : C' → C), G.IsKink x ∧ G'.Embeds (G.kill x) f ∧ ∀ b, b = x ↔ ∀ c, f c ≠ b) ∨
  (∃ (x y : C) (f : C' → C), G.IsBigon x y ∧ G'.Embeds ((G.kill y).kill x) f ∧
    ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) ∨
  ∃ (x y z : C) (dT dM dB : Bool), G.IsTriangle x y z dT dM dB ∧ (G.triangleFlip x y z).Iso G'

end Reidemeister.GaussCode

namespace Virtual

open GaussCode

variable {X Y : OrientedDiagram}

/-- Erasing classical crossings of a diagram removes them from the code. -/
theorem exists_embeds_killList_of_erases {cs : List Y.code.Crossing} (hnd : cs.Nodup)
    (h : OrientedDiagram.Erases Y cs X) :
    ∃ f : X.ClassicalCrossing → Y.ClassicalCrossing,
      (∀ l : List Y.ClassicalCrossing, l.Nodup → (∀ z, z ∈ l ↔ z.1 ∈ cs) →
        (Arrow.diagramCode X).Embeds ((Arrow.diagramCode Y).killList l) f) ∧
        ∀ b : Y.ClassicalCrossing, b.1 ∈ cs ↔ ∀ c, f c ≠ b := by
  obtain ⟨hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  refine ⟨fun z => ⟨f z.1, (hV z.1).trans z.2⟩, fun l hl' hmem =>
    embeds_classicalCode_of_erase hnd hf hcs hl hedge hV hover hdir hl' hmem, fun b => ?_⟩
  refine (hcs b.1).trans ⟨fun h c hc => h c.1 (congrArg Subtype.val hc), fun h c hc => ?_⟩
  exact h ⟨c, by rw [← hV, hc, b.2]⟩ (Subtype.ext hc)

/-- A classical curl is a kink of the code. -/
theorem step_of_addsCurl (h : OrientedDiagram.AddsCurl false X Y) :
    (Arrow.diagramCode Y).Step (Arrow.diagramCode X) := by
  obtain ⟨d, hd, hv, hE⟩ := h
  obtain ⟨f, hf, hb⟩ := exists_embeds_killList_of_erases (List.nodup_singleton _) hE
  exact .inr (.inl ⟨⟨d.1, hv⟩, f, isKink_classicalCode hd hv,
    hf [⟨d.1, hv⟩] (List.nodup_singleton _) fun z => by simp [Subtype.ext_iff],
    fun b => by rw [← hb, List.mem_singleton, Subtype.ext_iff]⟩)

/-- A bigon of two classical crossings between an over and an under strand is a bigon of the
code. -/
theorem step_of_addsClassicalBigon (h : OrientedDiagram.AddsClassicalBigon X Y) :
    (Arrow.diagramCode Y).Step (Arrow.diagramCode X) := by
  obtain ⟨a, b, ⟨hab, h₁, h₂⟩, ha, hb, hlev, hE⟩ := h
  obtain ⟨f, hf, hc⟩ := exists_embeds_killList_of_erases (by simp [hab]) hE
  have key (x y : Y.ClassicalCrossing) (hxy : (Arrow.diagramCode Y).IsBigon x y)
      (hm : ∀ z : Y.ClassicalCrossing, z.1 ∈ [a.1, b.1] ↔ z = x ∨ z = y) :
      (Arrow.diagramCode Y).Step (Arrow.diagramCode X) := by
    have hne : x ≠ y := hxy.1
    have h := hf [x, y] (by simp [hne]) fun z => List.mem_pair.trans (hm z).symm
    exact .inr (.inr (.inl ⟨x, y, f, hxy, h, fun z => (hm z).symm.trans (hc z)⟩))
  rcases exists_isBigon_classicalCode (o := Y.orientation) (V := Y.isVirtual) hab h₁ h₂ hlev ha hb
    with hB | hB
  · exact key _ _ hB fun z => by simp [Subtype.ext_iff]
  · exact key _ _ hB fun z => by simp [Subtype.ext_iff, or_comm]

/-- A strand moved across a triangle of classical crossings exchanges the passages in the code. -/
theorem step_of_flipsClassicalTriangle (h : OrientedDiagram.FlipsClassicalTriangle X Y) :
    (Arrow.diagramCode X).Step (Arrow.diagramCode Y) := by
  obtain ⟨a, b, c, ⟨hab, hbc, hac, h₁, h₂, h₃⟩, ha, hb, hc, hlay, hl, e, r, hedge, hV, hover,
    hdir⟩ := h
  obtain ⟨x, y, z, dT, dM, dB, e', hT, he'⟩ := classicalCode_flip (q := Y.orientation)
    (W := Y.isVirtual) hab hbc hac h₁ h₂ h₃ ha hb hc hlay e hl hedge hV hover hdir
  exact .inr (.inr (.inr ⟨x, y, z, dT, dM, dB, hT, e', he'⟩))

/-- **Moves of diagrams are moves of codes.** -/
theorem step_diagramCode_of_move
    (h : X.IsPlanarIsotopic Y ∨ X.IsClassicalMove1 Y ∨ X.IsClassicalMove2 Y ∨
      X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y) :
    (Arrow.diagramCode X).Step (Arrow.diagramCode Y) ∨
      (Arrow.diagramCode Y).Step (Arrow.diagramCode X) := by
  rcases h with h | (h | h) | (h | h) | (h | h) | h
  exacts [.inl (.inl (Arrow.iso_diagramCode_of_isPlanarIsotopic h)), .inr (step_of_addsCurl h),
    .inl (step_of_addsCurl h), .inr (step_of_addsClassicalBigon h),
    .inl (step_of_addsClassicalBigon h), .inl (step_of_flipsClassicalTriangle h),
    .inr (step_of_flipsClassicalTriangle h), .inl (.inl (Arrow.iso_diagramCode_of_isVirtualMove h))]

/-- Diagrams with the same code are equivalent. -/
theorem equivalent_of_iso_diagramCode (h : (Arrow.diagramCode X).Iso (Arrow.diagramCode Y)) :
    X.Equivalent Y :=
  (detourEquivalent_iff_iso_diagramCode.2 h).equivalent

/-- **Moves of codes come from moves of diagrams.** -/
theorem equivalent_of_step {C C' : Type*} [Finite C] [DecidableEq C] {G : GaussCode C}
    {G' : GaussCode C'} (h : G.Step G') (hX : G.Iso (Arrow.diagramCode X))
    (hY : G'.Iso (Arrow.diagramCode Y)) : X.Equivalent Y := by
  have key {X' Y' : OrientedDiagram} (hX' : G.Iso (Arrow.diagramCode X'))
      (hY' : G'.Iso (Arrow.diagramCode Y')) (h : X'.Equivalent Y') : X.Equivalent Y :=
    .trans _ _ _ (equivalent_of_iso_diagramCode (hX.symm.trans hX'))
      (.trans _ _ _ h (equivalent_of_iso_diagramCode (hY'.symm.trans hY)))
  rcases h with h | ⟨x, f, hx, he, hf⟩ | ⟨x, y, f, hxy, he, hf⟩ | ⟨x, y, z, dT, dM, dB, hT, h⟩
  · exact equivalent_of_iso_diagramCode (hX.symm.trans (h.trans hY))
  · obtain ⟨X', Y', e, e', h₁, h₂, h⟩ := exists_equivalent_of_isKink hx he hf
    exact key ⟨e, h₁⟩ ⟨e', h₂⟩ h
  · obtain ⟨X', Y', e, e', h₁, h₂, h⟩ := exists_equivalent_of_isBigon hxy he hf
    exact key ⟨e, h₁⟩ ⟨e', h₂⟩ h
  · obtain ⟨X', Y', e, e', h₁, h₂, h'⟩ := exists_equivalent_of_isTriangle hT
    exact key ⟨e, h₁⟩ (h.symm.trans ⟨e', h₂⟩) h'

end Virtual
