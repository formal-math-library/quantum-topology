/-
Values of the boundary carried to the corners of the cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Open edges and corner values

An edge of a glued side is open when no glued region lies beyond it in either cell, so that it is
an edge of the boundary. When one of any two neighbouring edges of each glued side is open, values
on the darts of the boundary that agree round each vertex as seen along the boundary are the values
of a height of the corners without jumps. Stages have open edges, and they keep them when regions
are unglued and when plates fit at their ends.

## Main definitions

* `PatternedComplex.HasOpenSideEdges`.

## Main results

* `PatternedComplex.exists_cornerValue`: boundary values as heights without jumps.
* `PatternedComplex.HasSteadyBridges.hasOpenSideEdges`, `PatternedComplex.HasOpenSideEdges.unglue`,
  `PatternedComplex.HasOpenSideEdges.plated`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- No glued region lies beyond the edge of a dart, in its cell or in the cell glued to it. -/
def IsOpenSideEdge (d : Fin C.size) : Prop :=
  C.kind (C.flip d) ≠ .glued ∧ C.kind (C.flip (C.glue d)) ≠ .glued

/-- One of any two neighbouring edges of a glued side is open. -/
def HasOpenSideEdges : Prop :=
  ∀ d, C.kind d = .glued → C.IsOpenSideEdge d ∨ C.IsOpenSideEdge (C.next d)

variable {C}

/-- **Boundary values are heights without jumps.** Values on the darts of regions without gluing
that agree at the tail and the head of the two darts of each boundary edge extend to the corners of
all cells without a jump, when every corner has such a dart and edges are open. -/
theorem exists_cornerValue {B : Type*} (hcap : C.IsVertexCapped) (hopen : C.HasOpenSideEdges)
    {v : Fin C.size → B}
    (hv : ∀ x, C.kind x ≠ .glued → v (C.next (C.boundaryMate x)) = v x) :
    ∃ g : Fin C.size → B, (∀ d, g (C.rot d) = g d) ∧
      (∀ d, C.kind d = .glued → g (C.next (C.glue d)) = g d) ∧
      ∀ d, C.kind d ≠ .glued → g d = v d := by
  choose a ha using hcap.exists_ne_glued
  have hstep : ∀ x, C.kind x ≠ .glued → C.kind (C.rot x) ≠ .glued → v (C.rot x) = v x :=
    fun x hx hr => by
      have := hv x hx
      rwa [boundaryMate_eq_flip hx (by rwa [← kind_rot]), next_flip] at this
  have hcorner : ∀ x y, C.rot.SameCycle x y → C.kind x ≠ .glued → C.kind y ≠ .glued →
      v x = v y := fun x y h hx hy => by
    rcases sameCycle_rot_iff.1 h with rfl | rfl | rfl
    · rfl
    · exact (hstep x hx hy).symm
    · have := hstep (C.rot (C.rot x)) hy (by rwa [C.rot_rot_rot])
      rwa [C.rot_rot_rot] at this
  have hg : ∀ d x, C.rot.SameCycle d x → C.kind x ≠ .glued → v (a d) = v x := fun d x h hx =>
    hcorner _ _ ((ha d).1.symm.trans h) (ha d).2 hx
  refine ⟨fun d => v (a d),
    fun d => hcorner _ _ ((ha (C.rot d)).1.symm.trans
      (Perm.SameCycle.trans (Perm.SameCycle.symm ⟨1, by simp⟩) (ha d).1)) (ha _).2 (ha d).2,
    fun d hd => ?_, fun d hd => hg d d (.refl _ _) hd⟩
  -- the pair of corners at the head of `e`, across the glued side of `e`
  obtain ⟨e, rfl⟩ := C.next.surjective d
  have he : C.kind e = .glued := by rwa [next_apply, C.kind_next] at hd
  have key : ∀ u, C.kind u = .glued → C.IsOpenSideEdge u →
      C.boundaryMate (C.flip (C.glue u)) = C.flip u := fun u hu ho => by
    refine ((eq_or_eq_boundaryMate ho.2 ho.1 ?_).resolve_left fun h => ?_).symm
    · exact Setoid.trans' _ (StateCircles.circleSetoid_apply_left C.flip C.glue _) (by
        rw [C.flip_flip]
        exact Setoid.trans' _ (StateCircles.circleSetoid_apply_right C.flip C.glue _) (by
          rw [C.glue_glue]
          exact StateCircles.circleSetoid_apply_left C.flip C.glue _))
    · exact (C.glue_ne_iff u).2 hu (C.flip.injective h).symm
  show v (a (C.next (C.glue (C.next e)))) = v (a (C.next e))
  rw [show C.next (C.glue (C.next e)) = C.glue e from C.next_glue_next e he]
  rcases hopen e he with ho | ho
  · -- the open edge ends at the vertex
    have h₁ := hv _ ho.1
    have hm : C.boundaryMate (C.flip e) = C.flip (C.glue e) := by
      rw [← key e he ho, boundaryMate_boundaryMate]
    rw [hm, next_flip] at h₁
    rw [hg (C.glue e) (C.rot (C.glue e)) ⟨1, by simp⟩
        (by rw [kind_rot]; exact ho.2),
      hg (C.next e) (C.flip e) (Perm.SameCycle.symm ⟨1, by simp⟩) ho.1, h₁]
  · -- the open edge starts at the vertex
    have h₁ := hv _ ho.2
    rw [key _ hd ho, next_flip] at h₁
    rw [hg (C.glue e) (C.flip (C.glue (C.next e)))
        (Perm.SameCycle.symm ⟨1, by
          rw [zpow_one, ← next_apply]
          exact C.next_glue_next e he⟩) ho.2,
      hg (C.next e) (C.rot (C.next e)) ⟨1, by simp⟩ (by rw [kind_rot]; exact ho.1), h₁]

/-- **Stages have open edges.** -/
theorem HasSteadyBridges.hasOpenSideEdges (hs : C.HasSteadyBridges) (hcap : C.IsVertexCapped) :
    C.HasOpenSideEdges := by
  intro d hd
  have hn : C.kind (C.next d) = .glued := (C.kind_next d).trans hd
  rcases hcap (C.next d) with h | h | h
  · exact absurd hn h
  · rw [kind_rot] at h
    exact .inr ⟨h, (hs _ hn).trans_ne h⟩
  · have hr : C.rot (C.rot (C.next d)) = C.flip d := by rw [next_apply, C.rot_rot_rot]
    rw [hr] at h
    exact .inl ⟨h, (hs _ hd).trans_ne h⟩

/-- A region off the gluing stays off it when regions are unglued. -/
theorem kind_unglue_ne {W : Finset (Fin C.size)} {hW : C.IsUngluable W} {d : Fin C.size}
    (h : C.kind d ≠ .glued) : (C.unglue hW).kind d ≠ .glued := by
  by_cases hd : d ∈ W
  · rw [kind_unglue_of_mem hW hd]; decide
  · rwa [kind_unglue_of_not_mem hW hd]

/-- A region glued after ungluing is glued and not among the unglued. -/
theorem of_kind_unglue_eq {W : Finset (Fin C.size)} {hW : C.IsUngluable W} {d : Fin C.size}
    (h : (C.unglue hW).kind d = .glued) : d ∉ W ∧ C.kind d = .glued := by
  have hd : d ∉ W := fun hd => by simp [kind_unglue_of_mem hW hd] at h
  exact ⟨hd, by rwa [kind_unglue_of_not_mem hW hd] at h⟩

/-- Ungluing keeps the corners capped. -/
theorem IsVertexCapped.unglue (hcap : C.IsVertexCapped) {W : Finset (Fin C.size)}
    (hW : C.IsUngluable W) : (C.unglue hW).IsVertexCapped := fun d =>
  (hcap d).imp (fun h => kind_unglue_ne h)
    (Or.imp (fun h => kind_unglue_ne (d := C.rot d) h)
      fun h => kind_unglue_ne (d := C.rot (C.rot d)) h)

/-- **Ungluing keeps edges open.** -/
theorem HasOpenSideEdges.unglue (hopen : C.HasOpenSideEdges) {W : Finset (Fin C.size)}
    (hW : C.IsUngluable W) : (C.unglue hW).HasOpenSideEdges := by
  intro (d : Fin C.size) hd
  obtain ⟨hdW, hdg⟩ := of_kind_unglue_eq hd
  have hnW : C.next d ∉ W := fun h => hdW ((hW.next_mem_iff d).1 h)
  have key : ∀ e, e ∉ W → C.IsOpenSideEdge e → (C.unglue hW).IsOpenSideEdge e := fun e he ho =>
    ⟨kind_unglue_ne ho.1, by rw [glue_unglue, if_neg he]; exact kind_unglue_ne ho.2⟩
  exact (hopen d hdg).imp (key d hdW) (key _ hnW)

namespace PlateData

variable {D : C.PlateData}

/-- **Plates keep edges open** when no glued region lies beyond the edges of their ends. -/
theorem hasOpenSideEdges_plated (hopen : C.HasOpenSideEdges)
    (hend : ∀ i d, D.side i = some d →
      C.kind (C.flip d) ≠ .glued ∧ C.kind (C.flip (C.next (C.next d))) ≠ .glued) :
    (C.plated D).HasOpenSideEdges := by
  have hcorner : ∀ i (j : Fin 4) c, D.IsCorner (i, j) c → (j = 0 ∨ j = 2) →
      C.kind (C.flip c) ≠ .glued ∧
        D.plateKind (D.plateFlip (.side (i, j))) ≠ .glued := by
    rintro i j c ⟨d, hd, rfl⟩ (rfl | rfl)
    · exact ⟨(hend i d hd).1, by simp [plateFlip, plateKind]⟩
    · exact ⟨(hend i d hd).2, by simp [plateFlip, plateKind]⟩
  intro z hz
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  simp only [IsOpenSideEdge, plated_next_apply, plated_flip_apply, plated_glue_apply,
    plated_kind_apply] at hz ⊢
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · by_cases h : ∃ x, D.IsCorner x d
    · obtain ⟨⟨i, j⟩, hx⟩ := h
      rcases (by fin_cases j <;> simp : (j = 0 ∨ j = 2) ∨ (j + 1 = 0 ∨ j + 1 = 2)) with hj | hj
      · left
        rw [D.plateGlue_corner hx]
        exact hcorner i j d hx hj
      · right
        simp only [plateNext]
        rw [D.plateGlue_corner hx.next]
        exact hcorner i _ _ hx.next hj
    · have h' : ¬ ∃ x, D.IsCorner x (C.next d) := fun e => h (exists_isCorner_of_next e)
      simp only [plateNext]
      rw [D.plateGlue_old hd h, D.plateGlue_old _ h']
      exact hopen d hz
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
    · obtain ⟨d, hd, hdc⟩ := id hc
      have h₁ : D.IsCorner (i, j - 1) (C.next^[(j - 1 : Fin 4)] d) := ⟨d, hd, rfl⟩
      rcases (by fin_cases j <;> simp : (j = 0 ∨ j = 2) ∨ (j - 1 = 0 ∨ j - 1 = 2)) with hj | hj
      · left
        rw [D.plateGlue_side hc]
        exact (hcorner i j c hc hj).symm
      · right
        simp only [plateNext]
        rw [D.plateGlue_side h₁]
        exact (hcorner i _ _ h₁ hj).symm
    · simp [plateKind, hn] at hz
  · cases hz

end PlateData

end NormalSurfaces.Knottedness.PatternedComplex
