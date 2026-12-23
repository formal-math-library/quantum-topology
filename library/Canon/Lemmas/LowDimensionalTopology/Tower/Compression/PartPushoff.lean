/-
The complexity of the surfaces pushed off the parts of a set of regions.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Complexity
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffPlaces
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffSplit

/-!
# Complexities of pushed parts add up

When a pushable set of regions falls into a part and the rest, the surface parallel to the set is
the disjoint union of the surfaces parallel to the two: a point belongs to the part if the dart
beside it does. Hence the complexities add up.

## Main results

* `PatternedComplex.IsPushablePart.exists_pointMap`: the points of a part among those of the set.
* `PatternedComplex.IsPushablePart.complexity_pushoff_add`: complexities add up.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {L M : Finset (Fin C.size)}

/-- A map commuting with involutions at a point does so at its mate. -/
private theorem comm_apply_apply {α β : Type*} {a : α → α} {b : β → β} {f : α → β}
    (ha : Function.Involutive a) (hb : Function.Involutive b) {p : α} (hp : f (a p) = b (f p)) :
    f (a (a p)) = b (f (a p)) := by
  rw [ha, hp, hb]

namespace IsPushablePart

/-- **The points of a part among the points of the set.** -/
theorem exists_pointMap (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    ∃ f : Point (pushoff (hp.pushable h)).count → Point (pushoff h).count, Function.Injective f ∧
      (∀ p, f ((pushoff (hp.pushable h)).arc p) = (pushoff h).arc (f p)) ∧
      (∀ p, f ((pushoff (hp.pushable h)).flipPoint p) = (pushoff h).flipPoint (f p)) ∧
      (∀ p, f ((pushoff (hp.pushable h)).gluePoint p) = (pushoff h).gluePoint (f p)) ∧
      ∀ q, q ∈ Set.range f ↔ h.nearDart q ∈ M := by
  classical
  have hM := hp.pushable h
  have tail_of_not : ∀ p : Point (pushoff hM).count,
      (¬ ∃ hd : IsHeadMark M p.1, p = headPoint hd) → IsTailMark M p.1 := fun p hn => by
    rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    exacts [hd, absurd ⟨hd, rfl⟩ hn]
  have hH : ∀ {d}, IsHeadMark M d → IsHeadMark L d := fun hd =>
    (hp.isHeadMark_iff h _).2 (.inl hd)
  let f : Point (pushoff hM).count → Point (pushoff h).count := fun p =>
    if hd : ∃ hd : IsHeadMark M p.1, p = headPoint hd then headPoint (hH hd.1)
    else tailPoint (hp.isTailMark h (tail_of_not p hd))
  have fH : ∀ {d} (hd : IsHeadMark M d), f (headPoint hd) = headPoint (hH hd) := fun hd =>
    dif_pos ⟨hd, rfl⟩
  have fT : ∀ {d} (hd : IsTailMark M d), f (tailPoint hd) = tailPoint (hp.isTailMark h hd) :=
    fun hd => dif_neg fun ⟨_, he⟩ => tailPoint_ne_headPoint hd _ he
  have arcH : ∀ {d} (hd : IsHeadMark M d),
      f ((pushoff hM).arc (headPoint hd)) = (pushoff h).arc (f (headPoint hd)) := by
    intro d hd
    have ht := hM.isTailMark_firstReturn hd
    have hk : returnTime C.next (fun e => C.flip e ∉ L) ⟨d, (hH hd).2.1⟩ =
        returnTime C.next (fun e => C.flip e ∉ M) ⟨d, hd.2.1⟩ :=
      returnTime_eq (hp.isTailMark h ht).2.1 fun j hj e =>
        not_mem_of_le_returnTime j.succ_pos hj fun hm => e (hp.subset hm)
    rw [fH, show (pushoff hM).arc (headPoint hd) = tailPoint ht from
        hM.isRunMarking.markArc_headPoint hd, fT,
      show (pushoff h).arc (headPoint (hH hd)) = tailPoint (h.isTailMark_firstReturn (hH hd)) from
        h.isRunMarking.markArc_headPoint (hH hd)]
    refine tailPoint_congr ?_ _ _
    show (C.next ^ _) d = (C.next ^ _) d
    rw [hk]
  have flipH : ∀ {d} (hd : IsHeadMark M d),
      f ((pushoff hM).flipPoint (headPoint hd)) = (pushoff h).flipPoint (f (headPoint hd)) := by
    intro d hd
    rw [hM.flipPoint_headPoint, fT, fH, h.flipPoint_headPoint]
  refine ⟨f, fun p q e => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun q => ⟨?_, fun hq => ?_⟩⟩
  · rcases eq_tailPoint_or_headPoint p with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases eq_tailPoint_or_headPoint q with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp only [fH, fT] at e
    · exact tailPoint_congr (congrArg Sigma.fst e :) _ _
    · exact absurd e (tailPoint_ne_headPoint _ _)
    · exact absurd e.symm (tailPoint_ne_headPoint _ _)
    · exact headPoint_congr (congrArg Sigma.fst e :) _ _
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hs := hM.isHeadMark_firstReturn hd
      rw [show tailPoint hd = (pushoff hM).arc (headPoint hs) from
        ((pushoff hM).arc_arc _).symm.trans
          (congrArg _ (hM.isRunMarking.markArc_tailPoint hd))]
      exact comm_apply_apply (pushoff hM).arc_arc (pushoff h).arc_arc (arcH hs)
    · exact arcH hd
  · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hs := (hM.isHeadMark_flip d).2 hd
      rw [show tailPoint hd = (pushoff hM).flipPoint (headPoint hs) from
        ((hM.flipPoint_headPoint hs).trans (tailPoint_congr (C.flip_flip d) _ _)).symm]
      exact comm_apply_apply (pushoff hM).flipPoint_flipPoint (pushoff h).flipPoint_flipPoint
        (flipH hs)
    · exact flipH hd
  · have key : ∀ {d} (hd : IsHeadMark M d) (hk : C.kind d = .glued),
        (pushoff hM).gluePoint (headPoint hd) = tailPoint ((hM.isTailMark_glue hk).2 hd) ∧
        f ((pushoff hM).gluePoint (headPoint hd)) = (pushoff h).gluePoint (f (headPoint hd)) := by
      intro d hd hk
      have e : (pushoff hM).gluePoint (headPoint hd) = tailPoint ((hM.isTailMark_glue hk).2 hd) :=
        reversePoint_headPoint _ _ _ ((C.glue_ne_iff d).2 hk) hd _
      refine ⟨e, ?_⟩
      rw [e, fT, fH]
      exact (reversePoint_headPoint _ _ _ ((C.glue_ne_iff d).2 hk) (hH hd) _).symm
    by_cases hk : C.kind p.1 = .glued
    · rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · have hk' : C.kind (C.glue d) = .glued := by rw [C.kind_glue]; exact hk
        obtain ⟨e, hc⟩ := key ((hM.isHeadMark_glue hk).2 hd) hk'
        rw [show tailPoint hd = (pushoff hM).gluePoint (headPoint ((hM.isHeadMark_glue hk).2 hd))
          from (e.trans (tailPoint_congr (C.glue_glue d) _ _)).symm]
        exact comm_apply_apply (pushoff hM).gluePoint_gluePoint (pushoff h).gluePoint_gluePoint hc
      · exact (key hd hk).2
    · have hfix := C.glue_eq_self hk
      rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      all_goals
        rw [show (pushoff hM).gluePoint _ = _ from if_pos hfix]
        simp only [fH, fT]
        exact (if_pos hfix).symm
  · rintro ⟨p, rfl⟩
    rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [fT, IsPushable.nearDart_tailPoint]
      exact hd.2.2
    · rw [fH, IsPushable.nearDart_headPoint]
      exact hd.2.2
  · rcases eq_tailPoint_or_headPoint q with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [IsPushable.nearDart_tailPoint] at hq
      exact ⟨_, fT ⟨fun e => hd.1 (hp.subset e), fun e => hd.2.1 (hp.subset e), hq⟩⟩
    · rw [IsPushable.nearDart_headPoint] at hq
      exact ⟨_, fH ⟨fun e => hd.1 (hp.subset e), fun e => hd.2.1 (hp.subset e), hq⟩⟩

/-- **Complexities of pushed parts add up.** -/
theorem complexity_pushoff_add (hp : C.IsPushablePart L M) (h : C.IsPushable L) :
    (pushoff h).complexity =
      (pushoff (hp.pushable h)).complexity +
        (pushoff ((hp.compl h).pushable h)).complexity := by
  obtain ⟨f, hf, f₀, f₁, f₂, hmem⟩ := hp.exists_pointMap h
  obtain ⟨g, hg, g₀, g₁, g₂, hmem'⟩ := (hp.compl h).exists_pointMap h
  have closed : ∀ {a : Perm (Point (pushoff (hp.pushable h)).count)}
      {b : Perm (Point (pushoff h).count)}, (∀ p, f (a p) = b (f p)) → (∀ q, b (b q) = q) →
      ∀ q, b q ∈ Set.range f ↔ q ∈ Set.range f := fun {a b} hab hbb q =>
    ⟨fun ⟨p, e⟩ => ⟨a p, by rw [hab, e, hbb]⟩, fun ⟨p, e⟩ => ⟨a p, by rw [hab, e]⟩⟩
  have hc : Set.range g = (Set.range f)ᶜ := Set.ext fun q => by
    rw [Set.mem_compl_iff, hmem, hmem', Finset.mem_sdiff, and_iff_right (h.nearDart_mem q)]
  unfold Pattern.complexity
  rw [flagComplexity_eq_add (closed f₀ (pushoff h).arc_arc)
    (closed f₁ (pushoff h).flipPoint_flipPoint) (closed f₂ (pushoff h).gluePoint_gluePoint)]
  congr 1
  · refine (flagComplexity_congr (Equiv.ofInjective f hf) ?_ ?_ ?_).symm
    exacts [fun p => Subtype.ext (f₀ p), fun p => Subtype.ext (f₁ p), fun p => Subtype.ext (f₂ p)]
  · refine (flagComplexity_congr ((Equiv.ofInjective g hg).trans (Equiv.setCongr hc))
      ?_ ?_ ?_).symm
    exacts [fun p => Subtype.ext (g₀ p), fun p => Subtype.ext (g₁ p), fun p => Subtype.ext (g₂ p)]

end IsPushablePart

end NormalSurfaces.Knottedness.PatternedComplex
