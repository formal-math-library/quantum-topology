import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.Isomorphism
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.SurfaceOfPattern
import Canon.Published3.PolyhedralGluing.CutPattern

/-!
# Patterned cell complexes cut along a surface

The certificate of knottedness cuts a patterned cell complex along a curve pattern.  The darts of
the cut complex are the official sides of the faces after cutting, and the cut complex is the
official gluing of polyhedra cut along the surface, with its new boundary pattern.

## Main definitions

* `Published3.Links.PatternedComplex.cutSideEquiv`: the darts of the cut complex.
* `Published3.Links.PatternedComplex.cutFinEquiv`: the same with the numbers of the darts.

## Main results

* `Published3.Links.PatternedComplex.cutSideEquiv_apply`: the sides fit together in the same way.
* `Published3.Links.PatternedComplex.isIsomorphism_cut`: the cut complexes are isomorphic.
* `Published3.Links.PatternedComplex.cut_kind_eq_cap_iff`: the caps of the cut complex are the old
  ones.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex PolyhedralGluing.Surface

variable {C : PatternedComplex} (P : C.Pattern)

/-- The darts of the complex cut along a curve pattern are the sides of the faces after cutting
along its surface. -/
def cutSideEquiv : P.CutDart ≃ (surface P).CutSide where
  toFun
    | .seg x => .segment x
    | .along p => .arc p
    | .beside p => .disc p
  invFun
    | .segment x => .seg x
    | .arc p => .along p
    | .disc p => .beside p
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- **Sides after cutting.** The darts of the cut complex follow each other, lie on the edges and
are glued as the official sides of the faces after cutting. -/
theorem cutSideEquiv_apply (u : P.CutDart) :
    (cutSideEquiv P u).next = cutSideEquiv P (P.cutNext u) ∧
      (cutSideEquiv P u).flip = cutSideEquiv P (P.cutFlip u) ∧
      (cutSideEquiv P u).glue = cutSideEquiv P (P.cutGlue u) := by
  have hrev : ∀ x : Place P.count, P.count x.1 + 1 - (x.2.1 + 1) = P.count x.1 - x.2.1 := fun x =>
    Nat.add_sub_add_right _ _ _
  have hglue : ∀ d, C.kind d = .glued ↔ (gluing C).glue d ≠ d := fun d => (C.glue_ne_iff d).symm
  rcases u with x | p | p
  · refine ⟨?_, congrArg CutSide.segment (PolyhedralGluing.Place.ext_val rfl (hrev x)), ?_⟩
    · rw [Pattern.cutNext, apply_dite (cutSideEquiv P)]
      rfl
    · rw [Pattern.cutGlue]
      split_ifs with h
      · exact (if_neg ((hglue _).1 h)).trans
          (congrArg CutSide.segment (PolyhedralGluing.Place.ext_val rfl (hrev x)))
      · exact if_pos (not_not.1 (mt (hglue _).2 h))
  · refine ⟨rfl, rfl, ?_⟩
    rw [Pattern.cutGlue]
    split_ifs with h
    · exact (if_neg ((hglue _).1 h)).trans
        (congrArg CutSide.arc (reverse_glue P ((P.kind_arc p).trans h)))
    · exact if_pos (not_not.1 (mt (hglue _).2 h))
  · refine ⟨?_, rfl, rfl⟩
    rw [Pattern.cutNext, ← reverse_flip]
    rfl

/-- The darts of the cut complex, given by their numbers, as sides of the faces after cutting. -/
noncomputable def cutFinEquiv : Fin (C.cut P).size ≃ (surface P).CutSide :=
  (cutEquiv P).symm.trans (cutSideEquiv P)

/-- The side of a dart of the cut complex. -/
theorem cutFinEquiv_cutEquiv (u : P.CutDart) : cutFinEquiv P (cutEquiv P u) = cutSideEquiv P u :=
  congrArg (cutSideEquiv P) ((cutEquiv P).symm_apply_apply u)

/-- The cut complex is, as a gluing of polyhedra, the gluing cut along the surface. -/
theorem cutFinEquiv_apply (d : Fin (C.cut P).size) :
    ((gluing C).cut (surface P)).next (cutFinEquiv P d) = cutFinEquiv P ((C.cut P).next d) ∧
      ((gluing C).cut (surface P)).flip (cutFinEquiv P d) = cutFinEquiv P ((C.cut P).flip d) ∧
      ((gluing C).cut (surface P)).glue (cutFinEquiv P d) = cutFinEquiv P ((C.cut P).glue d) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_next, cut_flip, cut_glue]
  simp only [cutFinEquiv_cutEquiv]
  exact cutSideEquiv_apply P u

/-- An edge lies in the boundary if the edge that corresponds to it under a bijection does. -/
theorem isBoundaryEdge_of_equiv {D D' : Type*} [Finite D] [Finite D'] {G : PolyhedralGluing D}
    {G' : PolyhedralGluing D'} {e : D ≃ D'} (hf : ∀ d, G'.flip (e d) = e (G.flip d))
    (hg : ∀ d, G'.glue (e d) = e (G.glue d)) {d : D} (h : G'.IsBoundaryEdge (e d)) :
    G.IsBoundaryEdge d := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Subgroup.closure {G.flip, G.glue}, ∀ d, s (e d) = e (t d) := by
    clear h
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with rfl | rfl
      exacts [⟨_, Subgroup.subset_closure (Or.inl rfl), hf⟩,
        ⟨_, Subgroup.subset_closure (Or.inr rfl), hg⟩]
    | one => exact ⟨1, one_mem _, fun _ => rfl⟩
    | mul s s' _ _ ih ih' =>
      obtain ⟨t, ht, h⟩ := ih
      obtain ⟨t', ht', h'⟩ := ih'
      exact ⟨t * t', mul_mem ht ht', fun d => by simp [h', h]⟩
    | inv s _ ih =>
      obtain ⟨t, ht, h⟩ := ih
      exact ⟨t⁻¹, inv_mem ht, fun d => by rw [Equiv.Perm.inv_eq_iff_eq, h]; simp⟩
  exact ⟨t, ht, e.injective (by rw [← hg, ← hst, h])⟩

/-- The surface does not meet the caps. -/
theorem kind_ne_cap (p : Point P.count) : C.kind p.1 ≠ .cap := fun h =>
  absurd (p.2.2.trans_eq (P.count_eq_zero_of_cap _ h)) (Nat.not_lt_zero _)

/-- A crossing lies on a lake when its face is not glued. -/
theorem kind_eq_lake_iff (p : Point P.count) : C.kind p.1 = .lake ↔ C.glue p.1 = p.1 := by
  have h1 := C.glue_ne_iff p.1
  have h2 := kind_ne_cap P p
  cases h : C.kind p.1 <;> simp_all

attribute [local implicit_reducible] patternedGluing

variable (hC : ∀ d, C.mark d = true → C.IsOnBoundary d)

/-- The marked edges of the cut complex are the edges of the new boundary pattern. -/
theorem cutSideEquiv_mem_pattern_iff (u : P.CutDart) :
    cutSideEquiv P u ∈ ((patternedGluing C hC).cut (surface P)).pattern ↔
      P.cutMark u = true := by
  rcases u with x | p | p
  · constructor
    · rintro (⟨y, hy, h⟩ | ⟨q, -, h | h⟩)
      · cases h
        exact hy
      · cases h
      · cases h
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  · refine Iff.trans ?_ (decide_eq_true_iff.trans (kind_eq_lake_iff P p)).symm
    constructor
    · rintro (⟨y, -, h⟩ | ⟨q, hq, h | h⟩)
      · cases h
      · cases h
        exact hq
      · cases h
    · exact fun h => Or.inr ⟨p, h, Or.inl rfl⟩
  · refine Iff.trans ?_ (decide_eq_true_iff.trans (kind_eq_lake_iff P p)).symm
    constructor
    · rintro (⟨y, -, h⟩ | ⟨q, hq, h | h⟩)
      · cases h
      · cases h
      · cases h
        exact hq
    · exact fun h => Or.inr ⟨p, h, Or.inr rfl⟩

include hC in
/-- The marked edges of the cut complex lie in the boundary when the old ones do. -/
theorem isOnBoundary_of_mark_cut (d : Fin (C.cut P).size) (h : (C.cut P).mark d = true) :
    (C.cut P).IsOnBoundary d := by
  let G := (patternedGluing C hC).cut (surface P)
  refine (isOnBoundary_iff _ _).2 (isBoundaryEdge_of_equiv (G' := G.toPolyhedralGluing)
    (fun d => (cutFinEquiv_apply P d).2.1) (fun d => (cutFinEquiv_apply P d).2.2)
    (G.isBoundaryEdge ?_))
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_mark] at h
  rw [cutFinEquiv_cutEquiv]
  exact (cutSideEquiv_mem_pattern_iff P hC u).2 h

/-- After cutting, no vertices of the pattern are isolated. -/
theorem patternVertices_cut : ((patternedGluing C hC).cut (surface P)).patternVertices =
    ((patternedGluing C hC).cut (surface P)).vertexOf ''
      ((patternedGluing C hC).cut (surface P)).pattern := by
  refine Set.Subset.antisymm ?_ fun v hv => Or.inr hv
  rintro _ (⟨d, ⟨e, he, h⟩, rfl⟩ | hv)
  · exact ⟨_, Or.inl ⟨⟨e, 0⟩, he, rfl⟩, PolyhedralGluing.vertexOf_segment_eq _ h⟩
  · exact hv

/-- **The complex cut along a surface.** The patterned cell complex cut along a curve pattern is the
official gluing of polyhedra cut along the surface, with its new boundary pattern. -/
theorem isIsomorphism_cut :
    (patternedGluing (C.cut P) (isOnBoundary_of_mark_cut P hC)).IsIsomorphism
      ((patternedGluing C hC).cut (surface P)) (cutFinEquiv P) := by
  have hm (d : Fin (C.cut P).size) :
      cutFinEquiv P d ∈ ((patternedGluing C hC).cut (surface P)).pattern ↔
        d ∈ (patternedGluing (C.cut P) (isOnBoundary_of_mark_cut P hC)).pattern := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [cutFinEquiv_cutEquiv]
    exact (cutSideEquiv_mem_pattern_iff P hC u).trans (by simp [patternedGluing])
  have h := cutFinEquiv_apply P
  exact ⟨fun d => (h d).1, fun d => (h d).2.1, fun d => (h d).2.2, hm,
    PatternedGluing.vertexOf_apply_mem_iff rfl (patternVertices_cut P hC) (fun d => (h d).1)
      (fun d => (h d).2.1) (fun d => (h d).2.2) hm⟩

/-- **The caps of the cut complex** are those of the old complex. -/
theorem cut_kind_eq_cap_iff (d : Fin (C.cut P).size) : (C.cut P).kind d = .cap ↔
    ∃ x : Place P.count, C.kind x.1 = .cap ∧ cutFinEquiv P d = .segment x := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cutFinEquiv_cutEquiv, cut_kind]
  rcases u with x | p | p
  · refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    cases h
    exact hy
  · refine iff_of_false (kind_ne_cap P p) ?_
    rintro ⟨y, -, h⟩
    cases h
  · refine iff_of_false (by simp [Pattern.cutKind]) ?_
    rintro ⟨y, -, h⟩
    cases h

end Published3.Links.PatternedComplex
