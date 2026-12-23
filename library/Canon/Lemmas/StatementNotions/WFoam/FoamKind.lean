import Canon.Lemmas.WFoam.SKTG.Compatibility
import Canon.Lemmas.WFoam.SKTG.OpenedUnzip

/-!
# The kind of the foam of a knotted graph

Whatever diagram of a class of knotted graphs is read as a foam diagram, the skeleton of the foam
is the skeleton of the graph read as a skeleton of foams. So the images of one class have one
kind.

## Main results

* `WFoamB.IsFoamOf.skeleton_eq`: the kind of an image.
* `WFoamB.IsFoamOf.kind_unique`: two images of one class have one kind.
-/

namespace WFoamB

open WFoamB.Diagram SKTG

namespace Diagram

/-- Wen-free diagrams on one skeleton have, without their chords, the same skeleton diagram. -/
theorem SameEdges.same_skeleton {σ σ' τ : Type} {d : Diagram σ} {d' : Diagram σ'}
    (h : SameEdges d d') (hw : Mark.wen ∉ d.marks) (hw' : Mark.wen ∉ d'.marks) :
    Same (d.skeleton : Diagram τ) (d'.skeleton : Diagram τ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hnil : ∀ {υ : Type} {e : Diagram υ}, Mark.wen ∉ e.marks → ∀ w ∈ e.words,
      (w.filter fun x => decide (x = Mark.wen)) = [] := fun {υ e} he w hwm =>
    List.filter_eq_nil_iff.2 fun x hx hd =>
      he (List.mem_flatten.2 ⟨w, hwm, of_decide_eq_true hd ▸ hx⟩)
  have hs : ∀ {υ : Type} {e : Diagram υ}, Mark.wen ∉ e.marks →
      (e.skeleton : Diagram τ).strands =
        (e.strands.map fun s => (s.1, s.2.2)).map fun p => ((p.1, [], p.2) : Strand) :=
    fun {υ e} he => by
      simp only [Diagram.skeleton, strands_mk, List.map_map]
      exact List.map_congr_left fun s hsm => by
        simp only [Function.comp_apply,
          hnil he s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hsm, rfl⟩))]
  have hl : ∀ {υ : Type} {e : Diagram υ}, Mark.wen ∉ e.marks →
      (e.skeleton : Diagram τ).loops = List.replicate e.loops.length [] := fun {υ e} he => by
    simp only [Diagram.skeleton, loops_mk]
    exact List.eq_replicate_iff.2 ⟨List.length_map .., fun w hwm => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hwm
      exact hnil he v (List.mem_append_right _ hv)⟩
  refine ⟨h1, h2, h3, rfl, ?_, ?_⟩
  · rw [hs hw, hs hw']
    exact h4.map _
  · rw [hl hw, hl hw', h5]

end Diagram

namespace Diagram

/-- A skeleton has no chords and no chord marks. -/
theorem hasChords_skeleton {σ τ : Type} (d : Diagram σ) : (d.skeleton : Diagram τ).HasChords := by
  have h : (d.skeleton : Diagram τ).marks.filter (fun x => decide (x ≠ Mark.wen)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx hne => by
      obtain ⟨w, hw, hxw⟩ := List.mem_flatten.1 hx
      simp only [words, Diagram.skeleton, strands_mk, loops_mk, List.map_map, List.mem_append,
        List.mem_map, Function.comp_apply] at hw
      rcases hw with ⟨s, -, rfl⟩ | ⟨v, -, rfl⟩ <;>
        exact of_decide_eq_true hne (of_decide_eq_true (List.mem_filter.1 hxw).2)
  exact (List.Perm.of_eq h).trans (List.Perm.of_eq rfl)

end Diagram

namespace IsFoamOf

/-- **The kind of the image**: the skeleton of an image of a class of knotted graphs is the
skeleton of any graph that represents the skeleton of the class, read as a foam. -/
theorem skeleton_eq {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (h : IsFoamOf x y) {g : Diagram Unit}
    (hg : Quot.mk _ g = x.1.1) (hw : Mark.wen ∉ g.marks) :
    y.1.1 = Quot.mk _ ((toFoam g).skeleton : Diagram Bool) := by
  obtain ⟨d, hx, hy⟩ := h
  obtain ⟨d₀, hd₀, e⟩ := x.2.2.1
  have hv := ((Class.mk_eq_mk_iff.1 (e.trans hx)).isDiagram_iff.1 hd₀).1
  have hs : skeletonOf d = x.1.1 := (congrArg Class.skeleton hx.symm).trans x.2.2.2
  have hdw : d.WenFree :=
    (ChordRel.of_skeleton_isChordSkeleton hv (hs ▸ ChordRel.exists_on_kind x.1)).2.1
  rw [← hg, skeletonOf, proper_eq hv] at hs
  refine (y.2.2.2.symm.trans (congrArg FoamClass.skeleton hy)).trans ?_
  have hT : ∀ {σ : Type} {e : Diagram σ}, e.HasSkeleton →
      ((toFoam e).skeleton : Diagram Bool).Valid := fun {σ e} he =>
    ⟨SameEdges.hasSkeleton (sameEdges_skeleton (toFoam e)) (hasSkeleton_toFoam he),
      hasChords_skeleton (toFoam e)⟩
  have hE : SameEdges d g := SameEdges.symm (sameEdges_of_skeleton_eq hs.symm)
  refine (Quot.sound (WFoamB.Cong.of _ _ (Or.inr
    ⟨toFoam_eq_relabel d ▸ valid_relabel _ hv, rfl⟩))).trans ?_
  exact Quot.sound (WFoamB.Cong.of _ _ (Or.inl ⟨hT hv.1, hT (SameEdges.hasSkeleton hE hv.1),
    Or.inl ((SameEdges.toFoam hE).same_skeleton (wenFree_toFoam hdw) (wenFree_toFoam hw))⟩))

/-- **Two images of one class of knotted graphs have one kind.** -/
theorem kind_unique {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y y' : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (h : IsFoamOf x y) (h' : IsFoamOf x y') :
    y.1 = y'.1 := by
  obtain ⟨g, hg, e⟩ := ChordRel.exists_on_kind x.1
  have hw : Mark.wen ∉ (g.skeleton : Diagram Unit).marks :=
    (ChordRel.isChordDiagram_skeleton hg).2.2.1
  exact Subtype.ext ((h.skeleton_eq e hw).trans (h'.skeleton_eq e hw).symm)

end IsFoamOf

end WFoamB
