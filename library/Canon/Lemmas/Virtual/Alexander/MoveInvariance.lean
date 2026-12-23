/-
The two-variable determinant of the classical code of a virtual diagram under the moves.
-/
import Canon.Lemmas.Virtual.Alexander.CodeDet
import Canon.Lemmas.Virtual.Arrow.MoveSum

/-!
# The two-variable determinant under the moves of virtual diagrams

Isotopies, virtual moves and mixed moves rename the classical code of a diagram, the classical
moves act on it as the moves of signed codes.  So the two-variable determinant of the classical
code changes at most by a power of `a * b`.

## Main results

* `Virtual.Alexander.SameUpToPower`: two values differ by a power of `a * b`.
* `Virtual.Alexander.codeAlexander_of_equivalent`: the determinant is an invariant of virtual
  links up to powers of `a * b`.
-/

open Diagram Reidemeister GaussCode

namespace Virtual.Alexander

variable {R : Type*} [CommRing R]

/-- The determinants of two diagrams differ by a power of `a * b`. -/
def SameUpToPower (a b : Rˣ) (X Y : OrientedDiagram) : Prop :=
  ∃ n : ℤ, codeAlexander a b (Arrow.diagramCode Y) =
    ((a * b) ^ n : Rˣ) * codeAlexander a b (Arrow.diagramCode X)

variable {s t : Rˣ} {X Y Z : OrientedDiagram}

/-- The relation is symmetric. -/
theorem SameUpToPower.symm (h : SameUpToPower s t X Y) : SameUpToPower s t Y X := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [hk, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    Units.val_one, one_mul]⟩

/-- Equal determinants. -/
theorem SameUpToPower.of_eq
    (h : codeAlexander s t (Arrow.diagramCode Y) = codeAlexander s t (Arrow.diagramCode X)) :
    SameUpToPower s t X Y :=
  ⟨0, by simp [h]⟩

/-- Diagrams whose classical codes differ by a renaming. -/
theorem sameUpToPower_of_iso (h : (Arrow.diagramCode X).Iso (Arrow.diagramCode Y)) :
    SameUpToPower s t X Y := by
  obtain ⟨e, he⟩ := h
  refine .of_eq ?_
  rw [he, ← codeAlexander_eq_of_embeds s t (Arrow.embeds_map _ e) e.surjective]

/-- A classical curl. -/
theorem sameUpToPower_of_addsCurl (h : OrientedDiagram.AddsCurl false X Y) :
    SameUpToPower s t X Y := by
  obtain ⟨d, hd, hv, hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  set x : Y.ClassicalCrossing := ⟨d.1, hv⟩ with hx
  refine codeAlexander_of_isKink s t
    (isKink_classicalCode (o := Y.orientation) (V := Y.isVirtual) hd hv)
    (embeds_classicalCode_of_erase (cs := [d.1]) (List.nodup_singleton _) hf hcs hl hedge hV hover
      hdir (cs' := [x]) (List.nodup_singleton _) fun z => by simp [hx, Subtype.ext_iff])
    fun z => ⟨fun ⟨w, hw⟩ e => ?_, fun hz => ?_⟩
  · rw [e] at hw
    exact (hcs d.1).1 List.mem_cons_self w.1 (congrArg Subtype.val hw)
  · by_contra hne
    have := (hcs z.1).2 fun w hw => hne ⟨⟨w, by rw [← hV, hw, z.2]⟩, Subtype.ext hw⟩
    exact hz (Subtype.ext (List.mem_singleton.1 this))

/-- A bigon of two classical crossings between an over and an under strand. -/
theorem sameUpToPower_of_addsClassicalBigon (h : OrientedDiagram.AddsClassicalBigon X Y) :
    SameUpToPower s t X Y := by
  obtain ⟨a, b, ⟨hab, h₁, h₂⟩, ha, hb, hlev, hl, f, r, hf, hcs, hedge, hV, hover, hdir⟩ := h
  set x : Y.ClassicalCrossing := ⟨a.1, ha⟩ with hx
  set y : Y.ClassicalCrossing := ⟨b.1, hb⟩ with hy
  have hxy : x ≠ y := fun e => hab (congrArg Subtype.val e)
  have hrange : ∀ (z : Y.ClassicalCrossing),
      (∃ w : X.ClassicalCrossing, (⟨f w.1, (hV w.1).trans w.2⟩ : Y.ClassicalCrossing) = z) ↔
        z ≠ x ∧ z ≠ y := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨fun e => (hcs a.1).1 (by simp) w.1 (congrArg Subtype.val e),
        fun e => (hcs b.1).1 (by simp) w.1 (congrArg Subtype.val e)⟩
    · rintro ⟨hzx, hzy⟩
      by_contra hne
      have := (hcs z.1).2 fun w hw => hne ⟨⟨w, by rw [← hV, hw, z.2]⟩, Subtype.ext hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.elim (fun e => hzx (Subtype.ext e)) fun e => hzy (Subtype.ext e)
  rcases exists_isBigon_classicalCode (o := Y.orientation) (V := Y.isVirtual) hab h₁ h₂ hlev ha hb
    with hB | hB
  · exact .of_eq (codeAlexander_of_isBigon s t hB
      (embeds_classicalCode_of_erase (cs := [a.1, b.1]) (by simp [hab]) hf hcs hl hedge hV hover
        hdir (cs' := [x, y]) (by simp [hxy]) fun z => by simp [hx, hy, Subtype.ext_iff]) hrange)
  · exact .of_eq (codeAlexander_of_isBigon s t hB
      (embeds_classicalCode_of_erase (cs := [a.1, b.1]) (by simp [hab]) hf hcs hl hedge hV hover
        hdir (cs' := [y, x]) (by simp [hxy.symm]) fun z => by
          simp [hx, hy, Subtype.ext_iff, or_comm])
      fun z => (hrange z).trans and_comm)

/-- A strand moved across a triangle of classical crossings in three layers. -/
theorem sameUpToPower_of_flipsClassicalTriangle
    (h : OrientedDiagram.FlipsClassicalTriangle X Y) : SameUpToPower s t X Y := by
  obtain ⟨a, b, c, ⟨hab, hbc, hac, h₁, h₂, h₃⟩, ha, hb, hc, hlay, hl, e, r, hedge, hV, hover,
    hdir⟩ := h
  obtain ⟨x, y, z, dT, dM, dB, e', hT, he'⟩ := classicalCode_flip (q := Y.orientation)
    (W := Y.isVirtual) hab hbc hac h₁ h₂ h₃ ha hb hc hlay e hl hedge hV hover hdir
  refine .of_eq ?_
  rw [show Arrow.diagramCode Y = ((Arrow.diagramCode X).triangleFlip x y z).map e' from he',
    ← codeAlexander_eq_of_embeds s t (Arrow.embeds_map _ e') e'.surjective]
  exact codeAlexander_triangleFlip s t hT

/-- A move keeps the determinant up to a power of `s * t`. -/
theorem sameUpToPower_of_move
    (h : X.IsPlanarIsotopic Y ∨ X.IsClassicalMove1 Y ∨ X.IsClassicalMove2 Y ∨
      X.IsClassicalMove3 Y ∨ X.IsVirtualMove Y) : SameUpToPower s t X Y := by
  rcases h with h | (h | h) | (h | h) | (h | h) | h
  · exact sameUpToPower_of_iso (Arrow.iso_diagramCode_of_isPlanarIsotopic h)
  · exact sameUpToPower_of_addsCurl h
  · exact (sameUpToPower_of_addsCurl h).symm
  · exact sameUpToPower_of_addsClassicalBigon h
  · exact (sameUpToPower_of_addsClassicalBigon h).symm
  · exact sameUpToPower_of_flipsClassicalTriangle h
  · exact (sameUpToPower_of_flipsClassicalTriangle h).symm
  · exact sameUpToPower_of_iso (Arrow.iso_diagramCode_of_isVirtualMove h)

/-- The two-variable determinant is an invariant of virtual links up to powers of `a * b`. -/
theorem codeAlexander_of_equivalent (a b : Rˣ) {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    ∃ n : ℤ, codeAlexander a b (Arrow.diagramCode Y) =
      ((a * b) ^ n : Rˣ) * codeAlexander a b (Arrow.diagramCode X) := by
  induction h with
  | rel U V h => exact sameUpToPower_of_move h
  | refl U => exact ⟨0, by simp⟩
  | symm U V _ ih => exact SameUpToPower.symm ih
  | trans U V W _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl⟩ := ih'
    exact ⟨l + k, by rw [hl, hk, ← mul_assoc, ← Units.val_mul, ← zpow_add]⟩

end Virtual.Alexander
