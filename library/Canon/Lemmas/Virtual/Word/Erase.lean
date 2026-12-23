/-
Erasing crossings of virtual link diagrams and of their codes.
-/
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Virtual.Arrow.MoveSum
import Canon.Lemmas.Virtual.Word.Marked

/-!
# Erasing crossings of virtual link diagrams

Crossings that can be erased from the picture of a virtual link diagram can be erased from the
diagram, and the code of the classical crossings that are left is the code without the erased ones.

## Main results

* `Virtual.OrientedDiagram.exists_erases`: erasing crossings.
* `Virtual.exists_diagramCode_eq_map_of_erases`: the code after erasing classical crossings.
-/

open Diagram Reidemeister

namespace Virtual

/-- Crossings that can be erased from the picture of a diagram can be erased from the diagram. -/
theorem OrientedDiagram.exists_erases (X : OrientedDiagram) {cs : List X.code.Crossing} {D : PD}
    (h : X.code.Erases cs D) : ∃ Y : OrientedDiagram, X.Erases cs Y := by
  obtain ⟨f, r, hfr⟩ := h
  obtain ⟨o, ho⟩ := hfr.exists_orientation X.orientation
  exact ⟨marked D o fun c => X.isVirtual (f c), hfr.1, f, r, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
    fun _ => rfl, fun x i hx => (hfr.2.2.2.2 x i).trans
      (marked_isOver (D := D) (o := o) (V := fun c => X.isVirtual (f c)) hx i).symm, ho⟩

/-- Let `G` be the code of the classical crossings of a diagram.  After some of these are erased the
code is `G` without them. -/
theorem exists_diagramCode_eq_map_of_erases {C C₀ : Type*} [DecidableEq C] {X Y : OrientedDiagram}
    {G : GaussCode C} {e : C ≃ X.ClassicalCrossing} (he : Arrow.diagramCode X = G.map e)
    {cs : List C} (hnd : cs.Nodup) (h : X.Erases (cs.map fun c => (e c).1) Y) {G₀ : GaussCode C₀}
    {f : C₀ → C} (hG : G₀.Embeds (G.killList cs) f) (hf : ∀ b, b ∈ cs ↔ ∀ c, f c ≠ b) :
    ∃ e₀ : C₀ ≃ Y.ClassicalCrossing, Arrow.diagramCode Y = G₀.map e₀ := by
  obtain ⟨hl, g, r, hg, hcs, hedge, hV, hover, hdir⟩ := h
  have hmem : ∀ x : X.ClassicalCrossing, x ∈ cs.map e ↔ x.1 ∈ cs.map fun c => (e c).1 :=
    fun x => by simp only [List.mem_map, Subtype.ext_iff]
  set ι : Y.ClassicalCrossing → X.ClassicalCrossing := fun z => ⟨g z.1, (hV z.1).trans z.2⟩ with hι
  have hY : (Arrow.diagramCode Y).Embeds ((Arrow.diagramCode X).killList (cs.map e)) ι :=
    embeds_classicalCode_of_erase (hnd.map fun c c' h => e.injective (Subtype.ext h)) hg hcs hl
      hedge hV hover hdir (hnd.map e.injective) hmem
  have hK := (Arrow.embeds_map G e).killList cs
  rw [← he] at hK
  have hG' : G₀.Embeds ((Arrow.diagramCode X).killList (cs.map e)) fun c => e (f c) :=
    ⟨e.injective.comp hG.1, fun p => (hK.2.1 (f p.1, p.2)).trans
      (congrArg (fun q : C × Bool => (e q.1, q.2)) (hG.2.1 p)),
      fun c => (hK.2.2.1 (f c)).trans (hG.2.2.1 c), hG.2.2.2.trans hK.2.2.2⟩
  have hex : ∀ c : C₀, ∃ z, ι z = e (f c) := fun c => by
    obtain ⟨w, hw⟩ : ∃ w, g w = (e (f c)).1 := by
      by_contra hne
      have h1 := (hmem (e (f c))).2 ((hcs _).2 fun w hw => hne ⟨w, hw⟩)
      obtain ⟨b, hb, hb'⟩ := List.mem_map.1 h1
      exact (hf b).1 hb c (e.injective hb').symm
    exact ⟨⟨w, by rw [← hV, hw, (e (f c)).2]⟩, Subtype.ext hw⟩
  choose k hk using hex
  refine (GaussCode.Embeds.of_embeds (g := k) ?_ hY).eq_map fun z => ?_
  · rw [show ι ∘ k = fun c => e (f c) from funext hk]
    exact hG'
  · obtain ⟨c, hc⟩ : ∃ c, f c = e.symm (ι z) := by
      by_contra hne
      have h1 := (hf _).2 fun c hc => hne ⟨c, hc⟩
      have h2 := (hmem _).1 (List.mem_map_of_mem (f := e) h1)
      rw [Equiv.apply_symm_apply] at h2
      exact (hcs _).1 h2 z.1 rfl
    exact ⟨c, hY.1 ((hk c).trans (by rw [hc, Equiv.apply_symm_apply]))⟩

end Virtual
