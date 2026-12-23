import Canon.Lemmas.WFoam.SKTG.BalloonUnary
import Canon.Lemmas.WFoam.SKTG.OpenedGlueMaps
import Canon.Lemmas.WFoam.SKTG.ChordFill

/-!
# The operations act along the zigzag

Insertion and stick-on of knotted graphs commute with filling a frame when the other input has
no marks, and so does reading as a foam. So maps that act as the operations on the diagrams of
each kind act along the zigzag as foams do.

## Main results

* `WFoamB.SKTG.actsAlongZigzag`: the eight equations.
-/

namespace WFoamB

open Diagram ArrowSpace StrandDiagram
open IsFoamOf (toFoam foamType)

namespace StrandDiagram

variable {n : ℕ}

/-- A union with the diagram on no strands fills a frame as the diagram itself. -/
theorem fillIn_tensor_empty (G : Diagram Unit) (D : StrandDiagram n) :
    (D.tensor (empty 0)).fillIn G = D.fillIn G := by
  unfold fillIn
  rw [show (D.tensor (empty 0)).degree = D.degree by rw [degree_tensor, degree_empty]; omega]
  refine Diagram.reword_congr (fun w _ => List.flatMap_congr fun z _ => ?_) _
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < n + 0 then _ else []) = if h : i < n then _ else []
    by_cases hi : i < n
    · rw [dif_pos (by omega), dif_pos hi, tensor_val,
        show (⟨i, by omega⟩ : Fin (n + 0)) = Fin.castAdd 0 ⟨i, hi⟩ from rfl]
      simp only [Fin.addCases_left]
      rfl
    · rw [dif_neg (by omega), dif_neg hi]
  · rfl
  · rfl

/-- A diagram without marks is itself with the diagram on no strands filled in. -/
theorem fillIn_empty_of_marks {E : Diagram Unit} (hm : E.marks = []) (hc : E.chords = []) :
    (empty 0).fillIn E = E := by
  have hw : ∀ w ∈ E.words, w = [] := fun w hw =>
    List.eq_nil_iff_forall_not_mem.2 fun z hz => by
      have h : z ∈ E.marks := List.mem_flatten.2 ⟨w, hw, hz⟩
      rw [hm] at h
      exact List.not_mem_nil h
  conv_rhs => rw [← mk_eta E]
  unfold fillIn
  simp only [Diagram.reword, degree_empty, hc, List.replicate_zero]
  congr 1
  · refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    have h := hw s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
    exact Prod.ext rfl (Prod.ext (by simp [h]) rfl)
  · refine (List.map_congr_left fun w hw' => ?_).trans (List.map_id _)
    simp [hw w (List.mem_append_right _ hw')]

/-- Inserting a diagram without marks commutes with filling. -/
theorem insert_fillIn_left {F E : Diagram Unit} (hF : F.IsFrame n) (ε : End)
    (hε : (F.strandAt ε).isSome) (hi : SKTG.Insertable E) (hm : E.marks = [])
    (hc : E.chords = []) (D : StrandDiagram n) :
    SKTG.insert ε (D.fillIn F) E = D.fillIn (SKTG.insert ε F E) := by
  conv_lhs => rw [← fillIn_empty_of_marks hm hc]
  rw [fillIn_insert hF ε hε hi, fillIn_tensor_empty]

/-- Sticking onto a diagram without marks commutes with filling. -/
theorem same_stick_fillIn_right {T F : Diagram Unit} (hT : T.HasSkeleton) (hm : T.marks = [])
    (hc : T.chords = []) {ε : End} (hε : (T.strandAt ε).isSome) (sg : Bool) (hF : F.ends = 1)
    (D : StrandDiagram n) :
    Same (SKTG.stick ε sg T (D.fillIn F)) (D.fillIn (SKTG.stick ε sg T F)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  obtain ⟨hsT, hse⟩ := ArrowFlow.strandAt_some hs
  have hs0 : s.2.1 = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => by
    have h : z ∈ T.marks := Diagram.mem_marks.2 (Or.inl ⟨s, hsT, hz⟩)
    rw [hm] at h
    exact List.not_mem_nil h
  simp only [SKTG.stick, hs, if_pos hF, if_pos (show (D.fillIn F).ends = 1 from hF),
    juxt_fillIn_right F hm hc D]
  unfold fillIn
  simp only [Diagram.mapEnds_reword, Diagram.strands_reword]
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
  simp only [Diagram.reword, strands_mk, List.map_cons, List.flatMap_nil,
    hs0]
  refine ((List.Perm.cons_inv (a := s) ?_).cons _).cons _
  set L := ((Diagram.juxt T F).mapEnds fun x =>
    if x = End.tangle T.ends then End.leg (T.vertices.length + F.vertices.length)
      (if sg then (2 : Leg) else 1) else x).strands
  have hne : ∀ e, (e = s.1 ∨ e = s.2.2) → e ≠ End.tangle T.ends := fun e he h => by
    have := HasSkeleton.lt_ends_of_mem hT hsT (l := T.ends)
      (he.imp (fun h' => h'.symm.trans h) fun h' => h'.symm.trans h)
    omega
  have hsL : s ∈ L := by
    refine List.mem_map.2 ⟨s, List.mem_append_left _ hsT, ?_⟩
    simp [hne s.1 (Or.inl rfl), hne s.2.2 (Or.inr rfl)]
  refine List.Perm.trans ?_ (List.perm_cons_erase (List.mem_map.2 ⟨s, hsL, by
    simp only [Prod.ext_iff, hs0, List.flatMap_nil, and_self]⟩))
  refine List.Perm.trans (List.Perm.of_eq ?_) ((List.perm_cons_erase hsL).symm.map _)
  have e : (s.1, ([] : List Mark), s.2.2) = s := Prod.ext rfl (Prod.ext hs0.symm rfl)
  simp only [List.map_cons, hs0, List.flatMap_nil, e]

end StrandDiagram

namespace SKTG

/-- Ways to write one diagram are read as ways to write one foam. -/
theorem same_toFoam {σ : Type} {d d' : Diagram σ} (h : Same d d') :
    Same (toFoam d) (toFoam d') := by
  rw [toFoam_eq_relabel, toFoam_eq_relabel, h.sameEdges.foamType_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.mapEnds (flipEnd (foamType d))
  refine ⟨h1, ?_, h3, h4, h5, h6⟩
  show (List.range d'.vertices.length).map _ = (List.range d.vertices.length).map _
  rw [h.2.1]

variable {K : Type*} [Field K] {B : Sym₂ → Opened K →ₗ[K] Opened K →ₗ[K] Opened K}
  {X : BoxValues K}
  (hB : ∀ j : Sym₂, ∃ g f : Diagram Unit, (Quot.mk _ g : Skeleton) = j.1.2.1.1 ∧
    (Quot.mk _ f : Skeleton) = j.1.2.2.1 ∧ ActsAs₂ X (B j) j.1.1 g f)

include hB in
/-- A map for the kinds of two planar diagrams on arrow diagrams of which one has no arrows. -/
theorem glue_of_ofDiagram {j : Op₂} {p q : Diagram Bool} (hp : IsDiagram p) (hq : IsDiagram q)
    (h : Applies j (ofDiagram p hp).1 (ofDiagram q hq).1) {a b : Diagram Unit}
    (ha : ChordRel.IsChordDiagram a) (hb : ChordRel.IsChordDiagram b)
    (hpa : SameEdges p a) (hqb : SameEdges q b) (hlp : a.loops = []) (hlq : b.loops = [])
    (hab : a.chords = [] ∨ b.chords = []) :
    B ⟨(j, (ofDiagram p hp).1, (ofDiagram q hq).1), h⟩
        (toOpened K (ArrowSpace.of K true (toFoam a)))
        (toOpened K (ArrowSpace.of K true (toFoam b))) =
      toOpened K (ArrowSpace.of K true (openLoops (toFoam (glue j a b)))) := by
  obtain ⟨g, f, hg, hf, hact⟩ := hB ⟨(j, (ofDiagram p hp).1, (ofDiagram q hq).1), h⟩
  have e : ∀ {d : Diagram Bool}, d.Valid →
      (Quot.mk _ (d.skeleton : Diagram Unit) : Skeleton) = skeletonOf d := fun hd =>
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq hd)).symm
  have hga : SameEdges g a :=
    (sameEdges_of_skeleton_eq (hg.trans (e hp.1).symm)).trans hpa
  have hfb : SameEdges f b :=
    (sameEdges_of_skeleton_eq (hf.trans (e hq.1).symm)).trans hqb
  exact hact.2.2 a b ha hb hga hfb
    (List.eq_nil_of_length_eq_zero (hga.2.2.2.2.symm.trans (by rw [hlp]; rfl)))
    (List.eq_nil_of_length_eq_zero (hfb.2.2.2.2.symm.trans (by rw [hlq]; rfl))) hab

/-- A filled frame on a graph is a chord diagram. -/
theorem isChordDiagram_fillIn {n : ℕ} {S : Diagram Unit} (hS : S.IsFrame n)
    (hw : Mark.wen ∉ S.marks) (hc : S.caps = 0) (he : S.ends = 1 ∨ S.ends = 2)
    (D : StrandDiagram n) : ChordRel.IsChordDiagram (D.fillIn S) :=
  ⟨valid_fillIn hS D, hc, wenFree_fillIn hw D, he⟩

include hB in
/-- An insertion into a filled frame. -/
theorem insert_fill_left {ε : End} {p q : Diagram Bool} (hp : IsDiagram p) (hq : IsDiagram q)
    (h : Applies (Sum.inl (Sum.inl ε)) (ofDiagram p hp).1 (ofDiagram q hq).1)
    {S S' E : Diagram Unit} (hS : S.IsFrame 1) (hw : Mark.wen ∉ S.marks) (hc : S.caps = 0)
    (he : S.ends = 1 ∨ S.ends = 2) (hE : ChordRel.IsChordDiagram E) (hEm : E.marks = [])
    (hEc : E.chords = []) (hpS : SameEdges p S) (hqE : SameEdges q E)
    (hlS : S.loops = []) (hlE : E.loops = []) (hε : (S.strandAt ε).isSome)
    (hi : Insertable E) (hS' : insert ε S E = S') (hl' : S'.loops = [])
    (hF : (toFoam S).IsFrame 1) (hF' : (toFoam S').IsFrame 1) (x : ArrowAlgebra K 1) :
    B ⟨(Sum.inl (Sum.inl ε), (ofDiagram p hp).1, (ofDiagram q hq).1), h⟩
        (toOpened K (fill K true (toFoam S) x)) (toOpened K (ArrowSpace.of K true (toFoam E))) =
      toOpened K (fill K true (toFoam S') x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hof c D =>
    simp only [map_smul, LinearMap.smul_apply, fill_of K true hF, fill_of K true hF']
    rw [← ChordSpace.toFoam_fillIn, glue_of_ofDiagram hB hp hq h (isChordDiagram_fillIn hS hw hc he D) hE
      (hpS.trans (sameEdges_fillIn S D)) hqE (by simp [fillIn, Diagram.reword, hlS]) hlE
      (Or.inr hEc)]
    simp only [glue]
    rw [insert_fillIn_left hS ε hε hi hEm hEc D, hS', openLoops_of_loops_eq_nil, ChordSpace.toFoam_fillIn]
    simp [toFoam, fillIn, Diagram.reword, mapEnds, setVertices, hl']

include hB in
/-- A stick-on of a filled frame. -/
theorem stick_fill_right {ε : End} {sg : Bool} {p q : Diagram Bool} (hp : IsDiagram p)
    (hq : IsDiagram q)
    (h : Applies (Sum.inr (Sum.inr (Sum.inl ε, sg))) (ofDiagram p hp).1 (ofDiagram q hq).1)
    {T S S' : Diagram Unit} (hT : ChordRel.IsChordDiagram T) (hTm : T.marks = [])
    (hTc : T.chords = []) (hS : S.IsFrame 1) (hw : Mark.wen ∉ S.marks) (hc : S.caps = 0)
    (he : S.ends = 1) (hpT : SameEdges p T) (hqS : SameEdges q S) (hlT : T.loops = [])
    (hlS : S.loops = []) (hε : (T.strandAt ε).isSome) (hS' : stick ε sg T S = S')
    (hl' : S'.loops = []) (hSf : S'.IsFrame 1) (hF : (toFoam S).IsFrame 1)
    (hF' : (toFoam S').IsFrame 1) (x : ArrowAlgebra K 1) :
    B ⟨(Sum.inr (Sum.inr (Sum.inl ε, sg)), (ofDiagram p hp).1, (ofDiagram q hq).1), h⟩
        (toOpened K (ArrowSpace.of K true (toFoam T))) (toOpened K (fill K true (toFoam S) x)) =
      toOpened K (fill K true (toFoam S') x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, fill_of K true hF, fill_of K true hF']
    rw [← ChordSpace.toFoam_fillIn, glue_of_ofDiagram hB hp hq h hT
      (isChordDiagram_fillIn hS hw hc (Or.inl he) D) hpT (hqS.trans (sameEdges_fillIn S D)) hlT
      (by simp [fillIn, Diagram.reword, hlS]) (Or.inl hTc)]
    simp only [glue]
    have hsm := same_stick_fillIn_right hT.1.1 hTm hTc hε sg he D
    rw [hS'] at hsm
    have hv : (stick ε sg T (D.fillIn S)).Valid := hsm.symm.valid (valid_fillIn hSf D)
    have hloop : (stick ε sg T (D.fillIn S)).loops = [] := by
      have := hsm.symm.sameEdges.2.2.2.2
      exact List.eq_nil_of_length_eq_zero (this.trans (by simp [fillIn, Diagram.reword, hl']))
    rw [openLoops_of_loops_eq_nil (by simp [toFoam, mapEnds, setVertices, hloop]),
      ← ChordSpace.toFoam_fillIn]
    exact congrArg (fun c' => c • c') (congrArg (toOpened K) (of_eq_of_same K true
      (valid_relabel _ hv) (valid_relabel _ (valid_fillIn hSf D))
      (same_toFoam hsm)))

variable {U : Op₁ × Kind → Opened K →ₗ[K] Opened K}
  (hU : ∀ i : Op₁ × Kind, ∃ g : Diagram Unit, (Quot.mk _ g : Skeleton) = i.2.1 ∧
    ActsOnArrows (U i) i.1 g)
  {G : ∀ α, sKTG.Obj α → ℕ → Opened K}
  (hG : ∀ (d : Diagram Bool) (hd : IsDiagram d), (d.skeleton : Diagram Unit).marks = [] →
    G _ (ofDiagram d hd).2 0 =
      toOpened K (ArrowSpace.of K true (openLoops (toFoam (d.skeleton : Diagram Unit)))))

include hB hU hG in
/-- **The operations act along the zigzag.** -/
theorem actsAlongZigzag : ActsAlongZigzag U B G := by
  have hZ : ∀ x : ArrowAlgebra K 1, _ := fun x => zigzag_unary hU x
  refine ⟨fun x => ?_, fun x => (hZ x).1, fun x => ?_, fun x => ?_, fun x => (hZ x).2.1,
    fun x => (hZ x).2.2.1, fun x => (hZ x).2.2.2.1, fun x => (hZ x).2.2.2.2⟩
  · rw [hG _ isDiagram_bubbleDiagram (by decide +kernel),
      openLoops_of_loops_eq_nil (by decide +kernel)]
    exact insert_fill_left hB (S := balloonSlot) (S' := bubbleSlot)
      (E := (bubbleDiagram : Diagram Bool).skeleton) isDiagram_balloonDiagram
      isDiagram_bubbleDiagram _
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel) rfl (Or.inl rfl) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ⟨rfl, rfl, rfl, by decide +kernel, rfl⟩
      ⟨rfl, rfl, rfl, by decide +kernel, rfl⟩ rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩ x
  · rw [hG _ isDiagram_stuckNoose (by decide +kernel),
      openLoops_of_loops_eq_nil (by decide +kernel)]
    exact stick_fill_right hB (S := switchWith id (End.leg 0 2) bubbleSlot) (S' := stuckSlot)
      (T := (stuckNoose.skeleton : Diagram Unit)) isDiagram_stuckNoose isDiagram_balloonBubble _
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩ x
  · rw [hG _ isDiagram_associatorDiagram (by decide +kernel),
      openLoops_of_loops_eq_nil (by decide +kernel)]
    exact insert_fill_left hB (S := stuckSlot) (S' := zigzagSlot₀)
      (E := (associatorDiagram : Diagram Bool).skeleton) isDiagram_stuckBoth
      isDiagram_associatorDiagram _
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by unfold HasSkeleton; decide +kernel, by decide +kernel, by decide +kernel⟩ x

end SKTG

end WFoamB
