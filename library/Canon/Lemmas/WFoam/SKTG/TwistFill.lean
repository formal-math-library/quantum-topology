import Canon.Lemmas.WFoam.SKTG.AssociatorChords
import Canon.Lemmas.WFoam.SKTG.ChordFill
import Canon.Lemmas.WFoam.SKTG.TwistValue

/-!
# Chord diagrams on two edges between two vertices

On the graph of the bubble and on that of the twisted bubbles every chord end on an outer edge
moves over the vertex next to it to the two middle edges, by VI. So the classes on these graphs
are drawn in the frame of the middle edges, and every sequence of them has a series under `α`.
Its term of degree one is a multiple of the two arrows between the strands plus terms on one
strand, since the sum over the directions is symmetric.

## Main definitions

* `WFoamB.SKTG.middleFrame`: the frame with a slot on each middle edge.

## Main results

* `WFoamB.ChordSpace.chordSpace_le_fillChord`: every class is drawn in the middle edges.
* `WFoamB.ChordSpace.exists_hasSeries`.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam)
open GradedCompletion (component)

namespace SKTG

/-- Two middle edges between a splitting and a merging vertex, to the legs `x` and `y` of the
latter, with a slot on each, first the one that leaves the leg `2`. -/
def middleFrame (x y : Leg) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [Mark.over 1], End.leg 1 y),
      (End.leg 0 2, [Mark.over 0], End.leg 1 x), (End.leg 1 0, [], End.tangle 1)] []
    (List.replicate 2 ())

theorem toFoam_middleFrame : toFoam (middleFrame 2 1) = twistFrame := by decide

theorem skeleton_twistDiagram (up : Bool) :
    ((twistDiagram up).skeleton : Diagram Unit) = (middleFrame 2 1).skeleton := by
  cases up <;> decide

end SKTG

namespace ChordSpace

open SKTG ChordRel StrandDiagram

variable {K : Type*} [Field K] {x y : Leg}

theorem isChordFrame_middleFrame (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) :
    IsChordFrame (middleFrame x y) 2 := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨⟨by unfold HasSkeleton; decide, by decide, by decide⟩, rfl, by decide, Or.inr rfl⟩

/-- A diagram on the graph of two middle edges. -/
private def middle (x y : Leg) (w₀ a b w₁ : List Mark) (m : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, w₀, End.leg 0 0), (End.leg 0 1, b, End.leg 1 y),
      (End.leg 0 2, a, End.leg 1 x), (End.leg 1 0, w₁, End.tangle 1)] []
    (List.replicate m ())

private theorem marks_middle (w₀ a b w₁ : List Mark) (m : ℕ) :
    (middle x y w₀ a b w₁ m).marks = w₀ ++ (b ++ (a ++ w₁)) := by
  simp [middle, Diagram.marks, Diagram.words]

private theorem of_middle_mem (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) {m : ℕ} :
    ∀ (k : ℕ) (w₀ a b w₁ : List Mark), w₀.length + w₁.length = k →
      IsChordDiagram (middle x y w₀ a b w₁ m) →
      of K (middle x y w₀ a b w₁ m) ∈
        (Finsupp.supported K K {D : StrandDiagram 2 | D.degree = m}).map
          (fillChord K (middleFrame x y)) := by
  intro k
  induction k with
  | zero =>
    intro w₀ a b w₁ hk hY
    obtain ⟨rfl, rfl⟩ : w₀ = [] ∧ w₁ = [] := by
      simpa [List.length_eq_zero_iff] using hk
    have hw : ∀ z ∈ (middle x y [] a b [] m).marks, endMark (markLetter z) = z := fun z hz => by
      rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · rfl
      · rfl
      · exact absurd hz hY.2.2.1
    have hp : (middle x y [] a b [] m).marks.Perm
        ((List.range m).flatMap fun c => [Mark.over c, Mark.under c]) := by
      have h := hY.1.2
      rwa [List.filter_eq_self.2 fun z hz => decide_eq_true (ne_of_mem_of_not_mem hz hY.2.2.1),
        show (middle x y [] a b [] m).chords.length = m from List.length_replicate] at h
    rw [marks_middle] at hp hw
    have hv := ArrowWord.isValid_of_perm (w := ![a.map markLetter, b.map markLetter]) (d := m) (by
      have h := hp.map markLetter
      rw [List.map_flatMap] at h
      refine List.Perm.trans ?_ h
      simpa [ArrowWord.ends, List.finRange_succ] using List.perm_append_comm)
    let D : StrandDiagram 2 := ⟨_, hv.2⟩
    refine ⟨Finsupp.single D 1, Finsupp.single_mem_supported K 1 (a := D) hv.1, ?_⟩
    rw [fillChord, Finsupp.linearCombination_single, one_smul]
    congr 1
    rw [fillIn, show D.degree = m from hv.1]
    simp only [Diagram.reword, middleFrame, middle, strands_mk, loops_mk, ends_mk, vertices_mk,
      caps_mk, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e₀ : (a.map markLetter).map endMark = a := by
      rw [List.map_map]
      exact (List.map_congr_left fun z hz => hw z (by simp [hz])).trans (List.map_id a)
    have e₁ : (b.map markLetter).map endMark = b := by
      rw [List.map_map]
      exact (List.map_congr_left fun z hz => hw z (by simp [hz])).trans (List.map_id b)
    simp [D, slotWord, e₀, e₁]
  | succ k ih =>
    intro w₀ a b w₁ hk hY
    have hnd : (middle x y w₀ a b w₁ m).marks.Nodup := by
      refine List.nodup_iff_count_le_one.2 fun z => ?_
      by_cases hz : z ∈ (middle x y w₀ a b w₁ m).marks
      · exact le_of_eq (ArrowFlow.count_marks_of_valid hY.1
          (ne_of_mem_of_not_mem hz hY.2.2.1) hz)
      · rw [List.count_eq_zero.2 hz]
        exact Nat.zero_le 1
    rw [marks_middle] at hnd
    rcases List.eq_nil_or_concat' w₀ with rfl | ⟨w, z, rfl⟩
    · obtain ⟨z, w, rfl⟩ : ∃ z w, w₁ = z :: w := by
        cases w₁ with
        | nil => simp at hk
        | cons z w => exact ⟨z, w, rfl⟩
      have hr : ∀ l : List Mark, z ∉ l → (l.flatMap fun e => if e = z then [] else [e]) = l :=
        fun l hl => by
          rw [List.flatMap_congr fun e he => if_neg fun h : e = z => hl (h ▸ he)]
          simp
      simp only [List.nil_append, List.nodup_append, List.nodup_cons] at hnd
      have hzw := hr w hnd.2.1.2.1.1
      have hza := hr a fun h => hnd.2.1.2.2 z h z List.mem_cons_self rfl
      have hzb := hr b fun h => hnd.2.2 z h z (List.mem_append_right _ List.mem_cons_self) rfl
      have hm : z ∈ (middle x y [] a b (z :: w) m).marks := by simp [marks_middle]
      have h := (respects_cls K).vi _ 1 z trivial hY Nat.one_lt_two hm
      have ht := fun t => of_mem_viTerms hY (t := t) (show 1 < 2 from Nat.one_lt_two) hm
      have e : ArrowRel.viTerms (middle x y [] a b (z :: w) m) 1 z =
          [((-1), middle x y [] a b (z :: w) m),
            (1, if x = 1 then middle x y [] (a ++ [z]) b w m
              else middle x y [] a (b ++ [z]) w m),
            (1, if x = 1 then middle x y [] a (b ++ [z]) w m
              else middle x y [] (a ++ [z]) b w m)] := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp +decide [ArrowRel.viTerms, List.finRange_succ, middle, Diagram.isOut,
            Diagram.strandInto,
            Diagram.insertAt, Diagram.bindMarks, setStrands, setLoops, hza, hzb, hzw,
            List.flatMap_cons]
      rw [e] at h ht
      simp only [evalTerms_cons, evalTerms_nil, Int.cast_neg, Int.cast_one, one_smul, neg_smul,
        add_zero, neg_add_eq_zero] at h
      change cls K _ ∈ _
      rw [h]
      simp only [List.forall_mem_cons] at ht
      obtain ⟨-, ⟨h₁, -⟩, ⟨h₂, -⟩, -⟩ := ht
      split_ifs at h₁ h₂ ⊢ <;>
        exact Submodule.add_mem _ (ih _ _ _ _ (by simp at hk ⊢; omega) h₁)
          (ih _ _ _ _ (by simp at hk ⊢; omega) h₂)
    · have hr : ∀ l : List Mark, z ∉ l → (l.flatMap fun e => if e = z then [] else [e]) = l :=
        fun l hl => by
          rw [List.flatMap_congr fun e he => if_neg fun h : e = z => hl (h ▸ he)]
          simp
      simp only [List.nodup_append] at hnd
      have hzw := hr w fun h => hnd.1.2.2 z h z List.mem_cons_self rfl
      have hout := hnd.2.2 z (List.mem_append_right _ List.mem_cons_self)
      have hzb := hr b fun h => hout z (List.mem_append_left _ h) rfl
      have hza := hr a fun h => hout z (List.mem_append_right _ (List.mem_append_left _ h)) rfl
      have hz1 := hr w₁ fun h => hout z (List.mem_append_right _ (List.mem_append_right _ h)) rfl
      have hm : z ∈ (middle x y (w ++ [z]) a b w₁ m).marks := by simp [marks_middle]
      have h := (respects_cls K).vi _ 0 z trivial hY Nat.two_pos hm
      have ht := fun t => of_mem_viTerms hY (t := t) (show 0 < 2 from Nat.two_pos) hm
      have e : ArrowRel.viTerms (middle x y (w ++ [z]) a b w₁ m) 0 z =
          [(1, middle x y (w ++ [z]) a b w₁ m),
            ((-1), middle x y w a (z :: b) w₁ m), ((-1), middle x y w (z :: a) b w₁ m)] := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp +decide [ArrowRel.viTerms, List.finRange_succ, middle, Diagram.isOut,
            Diagram.strandInto,
            Diagram.insertAt, Diagram.bindMarks, setStrands, setLoops, hza, hzb, hzw, hz1,
            List.flatMap_append]
      rw [e] at h ht
      simp only [evalTerms_cons, evalTerms_nil, Int.cast_neg, Int.cast_one, one_smul, neg_smul,
        add_zero, ← neg_add] at h
      simp only [List.forall_mem_cons] at ht
      obtain ⟨-, ⟨h₁, -⟩, ⟨h₂, -⟩, -⟩ := ht
      change cls K _ ∈ _
      rw [eq_neg_of_add_eq_zero_left h, neg_neg]
      exact Submodule.add_mem _ (ih _ _ _ _ (by simp at hk ⊢; omega) h₁)
        (ih _ _ _ _ (by simp at hk ⊢; omega) h₂)

/-- **Every class on the graph of two middle edges is drawn in them.** -/
theorem chordSpace_le_fillChord (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) {s : sKTGSig.Kind}
    (hs : s.1 = Quot.mk _ ((middleFrame x y).skeleton : Diagram Unit)) (m : ℕ) :
    ChordSpace K s m ≤ (Finsupp.supported K K {D : StrandDiagram 2 | D.degree = m}).map
      (fillChord K (middleFrame x y)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, ⟨hd, hq⟩, rfl, rfl⟩
  have hrel : Relisted (d.skeleton : Diagram Unit) (middleFrame x y).skeleton :=
    Relation.EqvGen.rec (motive := fun a b _ => Relisted a b) (fun _ _ h => h.2) relisted_refl
      (fun _ _ _ e => relisted_symm e) (fun _ _ _ _ _ e e' => relisted_trans e e')
      (Quot.eqvGen_exact (hq.trans hs))
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := (relisted_iff _ _).1 hrel
  have hloops : d.loops = [] := List.length_eq_zero_iff.1 (by
    simpa [Diagram.skeleton, middleFrame] using (congrArg List.length h6).symm)
  have hperm : ([(End.tangle 0, ([] : List Mark), End.leg 0 0), (End.leg 0 1, [], End.leg 1 y),
      (End.leg 0 2, [], End.leg 1 x), (End.leg 1 0, [], End.tangle 1)] : List Strand).Perm
      (d.strands.map fun t => (t.1, t.2.1.filter (fun u => decide (u = Mark.wen)), t.2.2)) := by
    simpa +decide [Diagram.skeleton, middleFrame] using h5
  obtain ⟨L, hL, hLd⟩ := List.perm_comp_forall₂ hperm
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun t _ => rfl) :
      List.Forall₂ (fun u t => u = (t.1, t.2.1.filter (fun v => decide (v = Mark.wen)), t.2.2))
        (d.strands.map fun t => (t.1, t.2.1.filter (fun v => decide (v = Mark.wen)), t.2.2))
        d.strands)
  match L, hL with
  | [⟨a₀, w₀, c₀⟩, ⟨a₁, b, c₁⟩, ⟨a₂, a, c₂⟩, ⟨a₃, w₁, c₃⟩], hL =>
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true, Prod.mk.injEq] at hL
    obtain ⟨⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, ⟨rfl, -, rfl⟩, rfl, -, rfl⟩ := hL
    have hr : Relisted d (middle x y w₀ a b w₁ d.chords.length) := by
      refine (relisted_iff _ _).2 ⟨?_, ?_, ?_, ?_, hLd, by simp [hloops, middle]⟩
      · exact h1
      · exact h2
      · exact h3
      · exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
    change cls K d ∈ _
    rw [cls_relisted hr]
    exact of_middle_mem hxy _ _ _ _ _ rfl (isChordDiagram_of_relisted hr hd)

theorem sumDirs_mem_degreePart {n m : ℕ} {c : StrandDiagram n →₀ K}
    (hc : c ∈ Finsupp.supported K K {D : StrandDiagram n | D.degree = m}) :
    sumDirs K c ∈ ArrowAlgebra.degreePart K n m := by
  rw [sumDirs, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ =>
    Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [degree_flipDirs]
  exact (Finsupp.mem_supported K c).1 hc hD

/-- The sums over the directions of the diagrams with one arrow on two strands. -/
theorem sumDirs_mem_of_degree_one {c : StrandDiagram 2 →₀ K}
    (hc : c ∈ Finsupp.supported K K {D : StrandDiagram 2 | D.degree = 1}) :
    sumDirs K c ∈ LinearMap.range (ArrowAlgebra.placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap ⊔
      LinearMap.range (ArrowAlgebra.placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap ⊔
        Submodule.span K {ArrowAlgebra.of K (arrow (0 : Fin 2) 1) +
          ArrowAlgebra.of K (arrow (1 : Fin 2) 0)} := by
  rw [sumDirs, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
  have hd : D.degree = 1 := (Finsupp.mem_supported K c).1 hc hD
  have h : (D.1 0 ++ D.1 1).Perm [Sum.inl 0, Sum.inr 0] := by
    have h := D.2
    unfold ArrowWord.IsValid at h
    rw [show ArrowWord.degree D.1 = 1 from hd] at h
    simpa [ArrowWord.ends, List.finRange_succ] using h
  have hsum : ∑ T ∈ (Finset.range D.degree).powerset, ArrowAlgebra.of K (flipDirs T D) =
      ArrowAlgebra.of K (flipDirs ∅ D) + ArrowAlgebra.of K (flipDirs {0} D) := by
    rw [hd, show (Finset.range 1).powerset = {∅, {0}} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsum]
  have cases2 : D = arrow 0 0 ∨ D = flipDirs {0} (arrow 0 0) ∨ D = arrow 1 1 ∨
      D = flipDirs {0} (arrow 1 1) ∨ D = arrow 0 1 ∨ D = arrow 1 0 := by
    have hmem : ∀ z ∈ D.1 0 ++ D.1 1, z = Sum.inl 0 ∨ z = Sum.inr 0 := fun z hz => by
      simpa using h.subset hz
    have hlen := h.length_eq
    have hnd := h.nodup_iff.2 (by decide)
    have e : ∀ E : StrandDiagram 2, D.1 0 = E.1 0 → D.1 1 = E.1 1 → D = E := fun E h₀ h₁ =>
      Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩))
    suffices h' : (D.1 0, D.1 1) = ((arrow 0 0).1 0, (arrow 0 0).1 1) ∨
        (D.1 0, D.1 1) = ((flipDirs {0} (arrow 0 0)).1 0, (flipDirs {0} (arrow 0 0)).1 1) ∨
        (D.1 0, D.1 1) = ((arrow 1 1).1 0, (arrow 1 1).1 1) ∨
        (D.1 0, D.1 1) = ((flipDirs {0} (arrow 1 1)).1 0, (flipDirs {0} (arrow 1 1)).1 1) ∨
        (D.1 0, D.1 1) = ((arrow 0 1).1 0, (arrow 0 1).1 1) ∨
        (D.1 0, D.1 1) = ((arrow 1 0).1 0, (arrow 1 0).1 1) by
      simp only [Prod.mk.injEq] at h'
      exact h'.imp (fun h => e _ h.1 h.2) (Or.imp (fun h => e _ h.1 h.2) (Or.imp
        (fun h => e _ h.1 h.2) (Or.imp (fun h => e _ h.1 h.2) (Or.imp (fun h => e _ h.1 h.2)
          fun h => e _ h.1 h.2))))
    rcases h0 : D.1 0 with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩ <;>
      rcases h1 : D.1 1 with _ | ⟨p', _ | ⟨q', _ | ⟨r', l'⟩⟩⟩ <;>
        simp [h0, h1] at hlen hmem hnd
    all_goals
      rcases hmem.1 with rfl | rfl <;> rcases hmem.2 with rfl | rfl
    all_goals first
      | decide
      | simp at hnd
  have hs : ∀ i : Fin 2, ∀ T : Finset ℕ, ∀ E : StrandDiagram 1,
      flipDirs T D = E.reword (collect ![i]) →
      ArrowAlgebra.of K (flipDirs T D) ∈
        LinearMap.range (ArrowAlgebra.placeHom K ![i]
          (Function.injective_of_subsingleton _)).toLinearMap :=
    fun i T E hE => ⟨ArrowAlgebra.of K E, by
      rw [hE, AlgHom.toLinearMap_apply, ArrowAlgebra.placeHom_of]⟩
  rcases cases2 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.add_mem _
      (hs 0 ∅ (arrow 0 0) (by decide)) (hs 0 {0} (flipDirs {0} (arrow 0 0)) (by decide))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.add_mem _
      (hs 0 ∅ (flipDirs {0} (arrow 0 0)) (by decide)) (hs 0 {0} (arrow 0 0) (by decide))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.add_mem _
      (hs 1 ∅ (arrow 0 0) (by decide)) (hs 1 {0} (flipDirs {0} (arrow 0 0)) (by decide))))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.add_mem _
      (hs 1 ∅ (flipDirs {0} (arrow 0 0)) (by decide)) (hs 1 {0} (arrow 0 0) (by decide))))
  · refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    rw [one_smul, show flipDirs ∅ (arrow (0 : Fin 2) 1) = arrow 0 1 by decide,
      show flipDirs {0} (arrow (0 : Fin 2) 1) = arrow 1 0 by decide]
  · refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    rw [one_smul, show flipDirs ∅ (arrow (1 : Fin 2) 0) = arrow 1 0 by decide,
      show flipDirs {0} (arrow (1 : Fin 2) 0) = arrow 0 1 by decide, add_comm]

/-- **A sequence of classes on two middle edges has a series under `α`**, whose term of degree
one is a multiple of the two arrows between the edges plus terms on one edge. -/
theorem exists_hasSeries (hxy : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) {s : sKTGSig.Kind}
    (hs : s.1 = Quot.mk _ ((middleFrame x y).skeleton : Diagram Unit))
    (z : ∀ m, ChordSpace K s m) :
    ∃ E : ArrowAlgebra.Series K 2, HasSeries (fun m => (z m : Raw K)) (middleFrame x y) E ∧
      component (ArrowAlgebra.degreePart K 2) 1 E ∈
        LinearMap.range (ArrowAlgebra.placeHom K ![(0 : Fin 2)] (by decide)).toLinearMap ⊔
          LinearMap.range (ArrowAlgebra.placeHom K ![(1 : Fin 2)] (by decide)).toLinearMap ⊔
            Submodule.span K {ArrowAlgebra.of K (arrow (0 : Fin 2) 1) +
              ArrowAlgebra.of K (arrow (1 : Fin 2) 0)} := by
  choose c hc hz using fun m => Submodule.mem_map.1 (chordSpace_le_fillChord hxy hs m (z m).2)
  refine ⟨GradedCompletion.mk _ fun m => ⟨_, sumDirs_mem_degreePart (hc m)⟩,
    fun m => ⟨c m, (hz m).symm, by rw [GradedCompletion.component_mk]⟩, ?_⟩
  rw [GradedCompletion.component_mk]
  exact sumDirs_mem_of_degree_one (hc 1)

end ChordSpace

end WFoamB
