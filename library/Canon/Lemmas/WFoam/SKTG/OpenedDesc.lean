import Canon.Lemmas.WFoam.SKTG.OpenedRelators
import Canon.Lemmas.WFoam.SKTG.Keep
import Canon.Lemmas.WFoam.Eval.ValuePart

/-!
# Linear maps out of the arrow diagrams with the closed components cut open

A linear map of arrow diagrams descends to the diagrams with the closed components cut open as
soon as, on the diagrams without wens on some skeleta, it does not see the slides across the
pairs. Two linear maps that agree on the diagrams on one skeleton agree on the values and on
the sums over the directions of the chords of the diagrams on it.

## Main results

* `WFoamB.ArrowSpace.exists_opened_desc`: the descent.
* `WFoamB.ArrowSpace.map_value_eq`, `WFoamB.ArrowSpace.map_orientSum_eq`: agreement on one
  skeleton.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

variable {σ : Type}

/-- A mark put last on the edge that stops at an end keeps the skeleton. -/
theorem sameEdges_appendAt (e : End) (m : Mark) (d : Diagram σ) :
    SameEdges d (d.appendAt e m) := by
  refine ⟨rfl, rfl, rfl, List.Perm.of_eq ?_, rfl⟩
  simp only [Diagram.appendAt, setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- A mark put first on the edge that starts at an end keeps the skeleton. -/
theorem sameEdges_prependAt (e : End) (m : Mark) (d : Diagram σ) :
    SameEdges d (d.prependAt e m) := by
  refine ⟨rfl, rfl, rfl, List.Perm.of_eq ?_, rfl⟩
  simp only [Diagram.prependAt, setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- A renaming of the marks keeps the skeleton. -/
theorem sameEdges_mapMarks (f : Mark → Mark) (d : Diagram σ) : SameEdges d (d.mapMarks f) := by
  rw [ChordRel.mapMarks_eq_bindMarks]
  exact sameEdges_bindMarks _ d

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- **Descent to the diagrams with the closed components cut open.** A linear map that does not
see the slides of the diagrams without wens on the skeleta with the property `q` gives a linear
map of the quotient by the slides, the same on these diagrams. -/
theorem exists_opened_desc (q : Diagram Unit → Prop)
    (hq : ∀ d d' : Diagram Unit, SameEdges d d' → (q d' ↔ q d)) (ψ : Raw K true →ₗ[K] M)
    (hψ : ∀ D : Diagram Unit, D.Valid → D.WenFree → q D → ∀ k, 0 < k → k + 2 ≤ D.ends →
      Even (D.ends - k) → D.isOut (End.tangle k) = true →
      D.isOut (End.tangle (k + 1)) = false → ∀ m ∈ D.marks,
        ψ (of K true (appendAt (End.tangle k) m (D.bindMarks (rmF m)))) =
          ψ (of K true (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))))) :
    ∃ U : Opened K →ₗ[K] M, ∀ D : Diagram Unit, D.WenFree → q D →
      U (toOpened K (of K true D)) = ψ (of K true D) := by
  obtain ⟨P, hP⟩ := exists_keep (K := K) q hq
  refine ⟨(slides K).liftQ (ψ ∘ₗ P) (Submodule.span_le.2 ?_), fun D hw hD => ?_⟩
  · rintro x ⟨D, k, m, hD, hw, h0, hk, he, h1, h2, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
    have hb : (D.bindMarks (rmF m)).WenFree := (wenFree_bindMarks_iff _ D fun z => by
      unfold rmF
      split_ifs with h
      · simp [h, hmw]
      · simp [eq_comm]).2 hw
    have hwf : ∀ X : Diagram Unit, (∀ z ∈ X.marks, z = m ∨ z ∈ (D.bindMarks (rmF m)).marks) →
        X.WenFree := fun X h hX => (h _ hX).elim (fun e => hmw e.symm) hb
    have ha : (appendAt (End.tangle k) m (D.bindMarks (rmF m))).WenFree := hwf _ fun z hz => by
      rcases Diagram.mem_marks.1 hz with ⟨s, hs, hzs⟩ | hz
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        split_ifs at hzs
        · rcases List.mem_append.1 hzs with h | h
          · exact Or.inr (Diagram.mem_marks.2 (Or.inl ⟨t, ht, h⟩))
          · exact Or.inl (List.mem_singleton.1 h)
        · exact Or.inr (Diagram.mem_marks.2 (Or.inl ⟨t, ht, hzs⟩))
      · exact Or.inr (Diagram.mem_marks.2 (Or.inr hz))
    have hp : (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))).WenFree :=
      hwf _ fun z hz => by
      rcases Diagram.mem_marks.1 hz with ⟨s, hs, hzs⟩ | hz
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        split_ifs at hzs
        · rcases List.mem_cons.1 hzs with h | h
          · exact Or.inl h
          · exact Or.inr (Diagram.mem_marks.2 (Or.inl ⟨t, ht, h⟩))
        · exact Or.inr (Diagram.mem_marks.2 (Or.inl ⟨t, ht, hzs⟩))
      · exact Or.inr (Diagram.mem_marks.2 (Or.inr hz))
    have hqa : q (appendAt (End.tangle k) m (D.bindMarks (rmF m))) ↔ q D :=
      hq _ _ ((sameEdges_bindMarks _ D).trans (sameEdges_appendAt _ m _))
    have hqp : q (prependAt (End.tangle (k + 1)) m (D.bindMarks (rmF m))) ↔ q D :=
      hq _ _ ((sameEdges_bindMarks _ D).trans (sameEdges_prependAt _ m _))
    by_cases hqD : q D
    · rw [(hP _).1 ⟨ha, hqa.2 hqD⟩, (hP _).1 ⟨hp, hqp.2 hqD⟩]
      exact hψ D hD hw hqD k h0 hk he h1 h2 m hm
    · rw [(hP _).2 fun h => hqD (hqa.1 h.2), (hP _).2 fun h => hqD (hqp.1 h.2)]
  · show ψ (P (of K true D)) = _
    rw [(hP D).1 ⟨hw, hD⟩]

/-- Linear maps that agree on the arrow diagrams on the skeleton of a frame agree on the series
inserted in it. -/
theorem map_fillSeries_eq {n : ℕ} {F : Diagram Unit} (hF : F.IsFrame n) (hw : F.WenFree)
    (X : ArrowAlgebra.Series K n) (m : ℕ) {f g : Raw K true →ₗ[K] M}
    (h : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D → D.chords.length = m →
      f (of K true D) = g (of K true D)) :
    f (fillSeries K true F X m) = g (fillSeries K true F X m) := by
  have hc := GradedCompletion.component_mem (𝒜 := ArrowAlgebra.degreePart K n) m X
  rw [fillSeries]
  generalize GradedCompletion.component (ArrowAlgebra.degreePart K n) m X = y at hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]
  | mem a ha =>
    obtain ⟨D, hDm, rfl⟩ := ha
    rw [fill_of K true hF]
    exact h _ (StrandDiagram.valid_fillIn hF D) (StrandDiagram.wenFree_fillIn hw D)
      ⟨rfl, rfl, rfl, List.Perm.of_eq (by
        simp [StrandDiagram.fillIn, Diagram.reword, Function.comp_def]), by
        simp [StrandDiagram.fillIn, Diagram.reword]⟩
      ((StrandDiagram.chords_fillIn F D).trans hDm)

/-- Linear maps that agree on the arrow diagrams on one skeleton with as many arrows as the
degree agree on that part of the value of a diagram on it. -/
theorem map_value_eq_degree (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (m : ℕ) {f g : Raw K true →ₗ[K] M}
    (h : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges d D → D.chords.length = m →
      f (of K true D) = g (of K true D)) :
    f (value K true X d m) = g (value K true X d m) := by
  classical
  unfold value boxEval
  refine map_fillSeries_eq (IsLabelling.isFrame (hd.isLabelling_slotAt.map _))
    (wenFree_frameWith hw _) _ m fun D hD hDw he hm => h D hD hDw (SameEdges.trans ?_ he) hm
  exact ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [frameWith, Function.comp_def]), by
    simp [frameWith]⟩

/-- Linear maps that agree on the arrow diagrams on one skeleton agree on the values of a
diagram on it. -/
theorem map_value_eq (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (m : ℕ) {f g : Raw K true →ₗ[K] M}
    (h : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges d D →
      f (of K true D) = g (of K true D)) :
    f (value K true X d m) = g (value K true X d m) :=
  map_value_eq_degree X hd hw m fun D hD hDw he _ => h D hD hDw he

/-- Linear maps that agree on the arrow diagrams on one skeleton agree on the sum over the
directions of the chords of a diagram on it. -/
theorem map_orientSum_eq {d : Diagram Unit} (hd : d.Valid) (hw : d.WenFree)
    {f g : Raw K true →ₗ[K] M}
    (h : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges d D →
      f (of K true D) = g (of K true D)) :
    f (mk K true (Orientation.orientSum K d)) = g (mk K true (Orientation.orientSum K d)) := by
  rw [Orientation.mk_orientSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ =>
    h _ (Orientation.valid_flip hd T) (fun hm => ?_) (sameEdges_mapMarks _ d)
  rw [marks_mapMarks] at hm
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
  exact Orientation.flipMark_ne_wen T (fun e' : z = Mark.wen => hw (e' ▸ hz)) e

end ArrowSpace

end WFoamB
