/-
The group of cells under an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBall
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Chain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Faces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.NodeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndNodes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PartCollapse

/-!
# The group under an end ball

The regions of a chain over the exits of an end ball and those glued to them are the quads under
the frontier and their partners. With these unglued the node of the ball is a closed set of darts,
so it is the group of a record, and the record may be collapsed when this part is a cap.

## Main results

* `IsEndBall.chainDarts_eq`: the regions to be unglued.
* `IsEndNode.exists_capRecord`: the record.
* `IsEndLakes.exists_endRecord`: one for each component of end lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- **The regions of a chain over the exits and those glued to them** are the quads under the
frontier and their partners. -/
theorem IsEndBall.chainDarts_eq (h : P.IsEndBall s K b U) {out : List (Fin (C.cut P).size)}
    (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) :
    (C.cut P).chainDarts out = P.frontierRegions K U := by
  classical
  have key : ∀ u, cutEquiv P u ∈ (out.flatMap fun o => [o, (C.cut P).next o,
      (C.cut P).next ((C.cut P).next o),
      (C.cut P).next ((C.cut P).next ((C.cut P).next o))]) ↔ P.IsEndQuadDart K U u := fun u => by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨o, ho, hu⟩
      obtain ⟨e, he, rfl⟩ := (hout o).1 ho
      obtain ⟨a, -⟩ := he.2.2
      obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a
      simp only [cut_next, q₁, q₂, q₃, EmbeddingLike.apply_eq_iff_eq] at hu
      exact ⟨e, he, a, hu⟩
    · rintro ⟨e, he, a, hu⟩
      obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a
      refine ⟨_, (hout _).2 ⟨e, he, rfl⟩, ?_⟩
      simp only [cut_next, q₁, q₂, q₃, EmbeddingLike.apply_eq_iff_eq]
      exact hu
  ext d
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [mem_frontierRegions, chainDarts, mem_union, List.mem_toFinset, key]
  refine or_congr_right ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 hm
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective x
    rw [cut_glue, EmbeddingLike.apply_eq_iff_eq] at hxu
    rw [← hxu, P.cutGlue_cutGlue]
    exact (key v).1 (List.mem_toFinset.1 hx)
  · refine Finset.mem_image.2 ⟨_, List.mem_toFinset.2 ((key _).2 hm), ?_⟩
    rw [cut_glue, P.cutGlue_cutGlue]

/-- **The node of an end ball is the group of a record**, with the exits as chain, that may be
collapsed when the node with the quads unglued is a cap. -/
theorem IsEndNode.exists_capRecord {h : P.IsEndBall s K b U} {N : Finset (Fin (C.cut P).size)}
    (hN : P.IsEndNode h N) {out : List (Fin (C.cut P).size)}
    (hout : ∀ o, o ∈ out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩))
    {lakes : Fin 3}
    (hcap : ∀ (X : PatternedComplex)
      (f : Fin X.size → Fin ((C.cut P).unglue h.isUngluable_frontierRegions).size), IsPartMap f →
        (∀ d, d ∈ N ↔ ∃ x, f x = d) → ∀ out', out'.map f = out → X.IsCap out' lakes)
    (V : Finset (Fin (C.cut P).size)) :
    ∃ r : (C.cut P).CapRecord, r.node = N ∧ r.out = out ∧ r.lakes = lakes ∧
      (C.cut P).IsCollapsible V r := by
  refine h.isUngluable_frontierRegions.exists_capRecord_of_isCap (h.chainDarts_eq hout)
    (fun o ho => ?_) (fun d hd => (hN.rot_mem d).2 hd) (fun d hd => (hN.flip_mem d).2 hd)
    (fun d hd => (hN.glue_mem d).2 hd) hcap V
  obtain ⟨e, he, rfl⟩ := (hout o).1 ho
  exact (hN.seg_flip_mem_iff (h.count_eq_zero he.1)).2 (hN.seg_mem he.1)

/-- **A component of end lakes of a least surface gives a record**: the node of an end ball over it
is a cap over the chain of its exits. -/
theorem IsEndLakes.exists_endRecord (hK : P.IsEndLakes s b K) (hG : C.IsGoodStage)
    (hP : P.IsLeastSurface) (hs : P.IsCoorientation s) (hn : ¬ C.IsNull (P.signedCount s)) :
    ∃ U, ∃ h : P.IsEndBall s K b U, ∃ r : (C.cut P).CapRecord, P.IsEndNode h r.node ∧
      (∀ o, o ∈ r.out ↔ ∃ e, P.IsExit K U e ∧ o = cutEquiv P (.seg ⟨C.flip e, 0⟩)) ∧
      (C.cut P).IsCollapsible ∅ r := by
  obtain ⟨U, h⟩ := hK.exists_isEndBall hG hP hs hn
  obtain ⟨N, hN⟩ := h.exists_endNode hG hP.isConnected hs hn
  obtain ⟨out, closed, hchain, hout, hclosed⟩ := h.exists_endChain hG hs
  obtain ⟨lakes, hX⟩ := h.exists_isCap hG hs hchain hout hclosed hN
  obtain ⟨r, hnodeq, houteq, -, hcoll⟩ := hN.exists_capRecord hout hX ∅
  exact ⟨U, h, r, hnodeq.symm ▸ hN, houteq.symm ▸ hout, hcoll⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
