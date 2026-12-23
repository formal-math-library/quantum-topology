import Canon.Lemmas.WFoam.Unique.StrandsPush
import Canon.Lemmas.WFoam.SkeletonLoops
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.VertexOntoWen

/-!
# Every arrow diagram on open parallel strands is placed on them

On a foam skeleton that is the one of `n` open parallel strands, every element of degree `m` of
the space of arrow diagrams is an element of degree `m` of the algebra of arrow diagrams on `n`
strands, placed on the strands (`WFoamB.ArrowSpace.part_le_map_placeMap_strands`): with wens,
each strand has an even number of them, and they cancel.
-/

namespace WFoamB

open Diagram ArrowSpace StrandsPush

namespace StrandsPush

open ArrowWord StrandDiagram VertexPush

variable {n : ℕ} {d : Diagram Unit}

/-- A diagram with the counts and the reduced parities of `n` open parallel strands has their
shape, and every one of its strands has an even number of wens. -/
theorem isStrands_of_counts (he : d.ends = (strands false n).ends)
    (hv : d.vertices.length = (strands false n).vertices.length)
    (hc : d.caps = (strands false n).caps) (hl : d.loops.length = (strands false n).loops.length)
    (hp : d.edgeParities.Perm (strands false n).edgeParities) :
    IsStrands (parallel false n) d ∧ ∀ u ∈ d.words, wenCount u % 2 = 0 := by
  have hln : d.loops = [] := List.eq_nil_of_length_eq_zero hl
  have hvn : d.vertices = [] := List.eq_nil_of_length_eq_zero hv
  have h0 : (strands false n).edgeParities =
      (List.finRange n).map fun j => (End.tangle j.1, false, topEnd false n j.1) := by
    change List.map _ ((List.range n).map _) = _
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
    rfl
  rw [h0] at hp
  refine ⟨⟨he, hvn, hc, hln, ?_⟩, fun u hu => ?_⟩
  · have h := hp.map fun e : End × Bool × End => (e.1, e.2.2)
    rw [List.map_map] at h
    unfold Diagram.edgeParities edgeParitiesOf at h
    rwa [List.map_map] at h
  · unfold Diagram.words at hu
    rw [hln, List.append_nil] at hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    have hmem : (s.1, edgeParity (End.twist d.vertices) s.1 (wenCount s.2.1) s.2.2, s.2.2) ∈
        (List.finRange n).map fun j : Fin n => (End.tangle j.1, false, topEnd false n j.1) :=
      hp.mem_iff.1 (List.mem_map.2 ⟨s, hs, rfl⟩)
    obtain ⟨j, -, e⟩ := List.mem_map.1 hmem
    obtain ⟨e1, e2, e3⟩ : End.tangle j.1 = s.1 ∧
        false = edgeParity (End.twist d.vertices) s.1 (wenCount s.2.1) s.2.2 ∧
        topEnd false n j.1 = s.2.2 := by simpa using e
    rw [← e1, ← e3] at e2
    by_contra hne
    have h1 : wenCount s.2.1 % 2 = 1 := by omega
    simp [edgeParity, End.isCap, End.twist, End.tangle, topEnd, h1] at e2

/-- A valid diagram without wens on parallel strands is its diagram of arrow ends, placed. -/
theorem of_eq_placeMap (K : Type*) [Field K] (o : Bool) {capped : Bool}
    (h : IsStrands (parallel capped n) d)
    (hd : d.Valid) (hw : d.WenFree) :
    of K o d = strandsPlace K o n capped (ArrowAlgebra.of K (ofWord (strandArrows n d))) := by
  have hval := h.isValid hd
  have hv := StrandDiagram.valid_place (strands capped n) (fun i => End.tangle i.1)
    (ofWord (strandArrows n d)) (valid_strands capped n) (bare_strands capped n)
    (strands_start capped (Function.Embedding.refl (Fin n)))
  rw [strandsPlace_of]
  refine ArrowSpace.of_eq_of_same K o hd hv ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, ?_, ?_, ?_⟩
  · refine eq_of_length_eq_unit ?_
    rw [StrandDiagram.chords_place]
    unfold StrandDiagram.degree
    rw [ofWord_val hval.2, hval.1]
  · have hs := strands_place (sh := parallel capped n) (Function.Embedding.refl (Fin n))
      (ofWord (strandArrows n d))
    rw [skeleton_parallel] at hs
    refine (List.Perm.of_eq hs).trans ?_
    have hrec : d.strands = (d.strands.map fun s => (s.1, s.2.2)).map
        fun p => (p.1, wordFrom d p.1, p.2) := by
      rw [List.map_map]
      refine (List.map_id _).symm.trans (List.map_congr_left fun s hs' => ?_)
      exact Prod.ext rfl (Prod.ext (h.wordFrom_fst hs').symm rfl)
    refine List.Perm.symm ?_
    rw [hrec]
    refine (h.2.2.2.2.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, placedWord]
    refine congrArg (fun w => (End.tangle j.1, w, topEnd capped n j.1)) ?_
    have hc : collect (Function.Embedding.refl (Fin n)) j = [j] :=
      collect_apply (f := fun i : Fin n => i) Function.injective_id j
    rw [hc, List.flatMap_singleton, ofWord_val hval.2]
    refine (map_ofEnd_arrows fun hm => hw (h.marks_perm.mem_iff.2
      (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hm⟩))).symm
  · rw [h.2.2.2.1]
    exact List.Perm.refl _

end StrandsPush

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool) {n : ℕ}

/-- **Every orientable arrow diagram on parallel strands, open or capped, is placed on them.** -/
theorem part_le_map_strandsPlace {capped : Bool} {s : oSkeletonSig.Kind}
    (hs : IsOnSkeleton true s (strands capped n)) (m : ℕ) :
    part K true s m ≤ (ArrowAlgebra.degreePart K n m).map (strandsPlace K true n capped) := by
  have hsk : ((strands capped n).skeleton : Diagram Bool).edgeParities =
      (strands capped n).edgeParities := (wenSame_skeleton (strands capped n)).edgeParities_eq
  have h0 : (strands capped n).edgeParities.map (fun e : End × Bool × End => (e.1, e.2.2)) =
      (List.finRange n).map fun j => (End.tangle j.1, topEnd capped n j.1) := by
    unfold Diagram.edgeParities edgeParitiesOf
    rw [List.map_map]
    change List.map _ ((List.range n).map _) = _
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
    rfl
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_wenFree_of_mem_part_true K s m hx
  rw [show mk K true y = ∑ d ∈ y.support, y d • of K true d from
    map_mk_eq_sum K true LinearMap.id y]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hw, hd'⟩ := hy d hd
  obtain ⟨he, hvl, hc, hp⟩ := Skeleton.parityEq_of_mk_eq_orientable (hd'.trans hs.symm)
  have hl : d.loops.length = (strands capped n).loops.length :=
    ((loops_length_skeleton d).symm.trans
      (Skeleton.loops_length_eq_of_mk_eq_orientable (hd'.trans hs.symm))).trans
        (loops_length_skeleton _)
  have hC : IsStrands (parallel capped n) d := by
    refine ⟨he, List.eq_nil_of_length_eq_zero hvl, hc, List.eq_nil_of_length_eq_zero hl, ?_⟩
    have h := (hsk ▸ (List.Perm.of_eq (wenSame_skeleton d).edgeParities_eq.symm).trans hp :
      d.edgeParities.Perm (strands capped n).edgeParities).map
        fun e : End × Bool × End => (e.1, e.2.2)
    rw [h0] at h
    unfold Diagram.edgeParities edgeParitiesOf at h
    rwa [List.map_map] at h
  refine ⟨_, Submodule.subset_span ⟨_, ?_, rfl⟩, (of_eq_placeMap K true hC hv hw).symm⟩
  unfold StrandDiagram.degree
  rw [StrandDiagram.ofWord_val (hC.isValid hv).2, (hC.isValid hv).1, hm]

/-- **Every arrow diagram on open parallel strands is placed on them.** -/
theorem part_le_map_placeMap_strands {s : (foamSig o).Kind}
    (hs : IsOnSkeleton o s (strands false n)) (m : ℕ) :
    part K o s m ≤ (ArrowAlgebra.degreePart K n m).map (strandsPlace K o n false) := by
  have hsk : ((strands false n).skeleton : Diagram Bool).edgeParities =
      (strands false n).edgeParities := (wenSame_skeleton (strands false n)).edgeParities_eq
  have hsl : ((strands false n).skeleton : Diagram Bool).loops.length =
      (strands false n).loops.length := loops_length_skeleton _
  have key : ∀ d : Diagram Unit, d.Valid → d.chords.length = m → d.WenFree →
      IsStrands (parallel false n) d → of K o d ∈
        (ArrowAlgebra.degreePart K n m).map (strandsPlace K o n false) := by
    intro d hv hm hw hC
    refine ⟨_, Submodule.subset_span ⟨_, ?_, rfl⟩, (of_eq_placeMap K o hC hv hw).symm⟩
    unfold StrandDiagram.degree
    rw [StrandDiagram.ofWord_val (hC.isValid hv).2, (hC.isValid hv).1, hm]
  intro x hx
  cases o
  · obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_false_of_mk_eq K s m hx hs
    have hsum : mk K false y = ∑ d ∈ y.support, y d • of K false d :=
      map_mk_eq_sum K false LinearMap.id y
    rw [hsum]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
    obtain ⟨hv, hm, hl, he, hvl, hc, hp⟩ := hy d hd
    obtain ⟨hC, heven⟩ := isStrands_of_counts he hvl hc (hl.trans hsl) (hsk ▸ hp)
    obtain ⟨c, e⟩ := exists_of_eq_smul_mapWords_filter K hv heven
    rw [e]
    refine Submodule.smul_mem _ _ (key _ ((VertexPush.valid_mapWords_iff fun u => by
      rw [List.filter_filter]
      simp only [Bool.and_self]).2 hv) hm ?_ ((isStrands_mapWords _ d).2 hC))
    intro hmem
    unfold Diagram.marks at hmem
    rw [words_mapWords] at hmem
    obtain ⟨l, hl', hxl⟩ := List.mem_flatten.1 hmem
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hl'
    simpa using (List.mem_filter.1 hxl).2
  · exact part_le_map_strandsPlace K hs m hx

end ArrowSpace

end WFoamB
