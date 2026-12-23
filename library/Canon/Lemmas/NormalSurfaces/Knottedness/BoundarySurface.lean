/-
The boundary of a patterned complex as a surface given by flags.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Rim
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# The boundary surface

An edge of the complex that is not inside has two darts of regions without gluing, one at either
end of its chain of glued darts. These regions, sewn along such pairs, are a closed surface. A flag
is a dart of such a region with one of its ends. Every point of this surface lies at one vertex of
the complex; the vertices are regular when each holds one point only.

## Main definitions

* `PatternedComplex.boundaryMate`: the other dart in the boundary at the same edge.
* `PatternedComplex.turn`: the next corner round a vertex in the boundary.
* `PatternedComplex.BoundaryFlag` with `endPerm`, `cornerPerm`, `matePerm`: the flags.
* `PatternedComplex.tailDart`: the vertex of a flag, as a dart starting there.
* `PatternedComplex.HasRegularVertices`, `PatternedComplex.HasSeparateCaps`.
* `PatternedComplex.IsSphereAt`: the component of a flag is a sphere.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- The dart of the boundary region on the other side of the same edge of the complex; glued darts
are kept. -/
noncomputable def boundaryMate : Perm (Fin C.size) :=
  Function.Involutive.toPerm (chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue)
    (chainEnd_chainEnd C.flip_flip C.flip_ne C.glue_glue)

variable {C} {d e : Fin C.size}

/-- The gluing fixes exactly the darts of regions without gluing. -/
theorem glue_eq_self_iff : C.glue d = d ↔ C.kind d ≠ .glued := by
  rw [← not_iff_not, not_not]
  exact C.glue_ne_iff d

/-- The two darts differ. -/
theorem boundaryMate_ne (h : C.kind d ≠ .glued) : C.boundaryMate d ≠ d :=
  chainEnd_ne C.flip_flip C.flip_ne C.glue_glue (glue_eq_self_iff.2 h)

/-- The other dart is of a region without gluing. -/
theorem kind_boundaryMate_ne (h : C.kind d ≠ .glued) : C.kind (C.boundaryMate d) ≠ .glued :=
  glue_eq_self_iff.1 (apply_chainEnd C.flip_flip C.flip_ne C.glue_glue (glue_eq_self_iff.2 h))

/-- Going across twice returns. -/
theorem boundaryMate_boundaryMate (d : Fin C.size) : C.boundaryMate (C.boundaryMate d) = d :=
  chainEnd_chainEnd C.flip_flip C.flip_ne C.glue_glue d

/-- Glued darts are kept. -/
theorem boundaryMate_of_glued (h : C.kind d = .glued) : C.boundaryMate d = d :=
  chainEnd_of_ne C.flip_flip C.flip_ne C.glue_glue ((C.glue_ne_iff d).2 h)

/-- The other dart is of the same edge of the complex. -/
theorem circleSetoid_boundaryMate (d : Fin C.size) :
    circleSetoid C.flip C.glue d (C.boundaryMate d) := by
  by_cases h : C.kind d = .glued
  · rw [boundaryMate_of_glued h]
  · exact circleSetoid_chainEnd C.flip_flip C.flip_ne C.glue_glue (glue_eq_self_iff.2 h)

/-- An edge has no third dart in the boundary. -/
theorem eq_or_eq_boundaryMate (h : C.kind d ≠ .glued) (he : C.kind e ≠ .glued)
    (hde : circleSetoid C.flip C.glue d e) : e = d ∨ e = C.boundaryMate d :=
  eq_or_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue (glue_eq_self_iff.2 h)
    (glue_eq_self_iff.2 he) hde

/-- The marks of an edge agree at all its darts. -/
theorem mark_eq_of_circleSetoid (h : circleSetoid C.flip C.glue d e) : C.mark e = C.mark d :=
  ((circleSetoid_le (r := Setoid.ker C.mark) (fun x => (C.mark_flip x).symm)
    fun x => (C.mark_glue x).symm) h).symm

/-- The two darts in the boundary are marked alike. -/
theorem mark_boundaryMate (d : Fin C.size) : C.mark (C.boundaryMate d) = C.mark d :=
  mark_eq_of_circleSetoid (circleSetoid_boundaryMate d)

/-- The tail of a dart in the boundary is the head of the other one. -/
theorem vertexSetoid_next_boundaryMate (h : C.kind d ≠ .glued) :
    C.vertexSetoid d (C.next (C.boundaryMate d)) := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 h) (P := fun x => C.vertexSetoid d x) (Setoid.refl' _ _)
    fun x hx hne => by
      have hk : C.kind (C.glue (C.flip x)) = .glued := by
        rw [C.kind_glue]; exact (C.glue_ne_iff _).1 hne
      refine Setoid.trans' _ hx (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, ?_⟩))))
      rw [C.glue_glue, next_flip]
  change C.vertexSetoid d
    (C.next (chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue d))
  rw [← hxe, next_flip]
  exact Setoid.trans' _ hx (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-- A region without gluing has no glued darts along its rim. -/
theorem kind_next_ne_iff (d : Fin C.size) : C.kind (C.next d) ≠ .glued ↔ C.kind d ≠ .glued := by
  rw [next_apply, C.kind_next]

variable (C)

/-- The next corner round a vertex in the boundary: across the edge, then to the next dart. -/
noncomputable def turn : Perm (Fin C.size) :=
  C.next * C.boundaryMate

variable {C}

/-- Across an edge and back round its tail. -/
theorem turn_apply (d : Fin C.size) : C.turn d = C.next (C.boundaryMate d) :=
  rfl

variable (C)

/-- The flags of the boundary: darts of regions without gluing, with `false` for the tail and
`true` for the head. -/
abbrev BoundaryFlag : Type :=
  {d : Fin C.size // C.kind d ≠ .glued} × Bool

/-- Changing the end. -/
def endPerm : Perm C.BoundaryFlag :=
  (Equiv.refl _).prodCongr (Bool.involutive_not.toPerm _)

/-- Turning at a corner within a region. -/
def cornerPerm : Perm C.BoundaryFlag :=
  let g : C.BoundaryFlag → C.BoundaryFlag
    | (d, true) => (⟨C.next d.1, (kind_next_ne_iff d.1).2 d.2⟩, false)
    | (d, false) => (⟨C.next.symm d.1, (kind_next_ne_iff _).1
        (by rw [Equiv.apply_symm_apply]; exact d.2)⟩, true)
  have hg : Function.Involutive g := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;> simp [g, -next_apply]
  hg.toPerm g

/-- Changing the region: the other dart of the edge runs backwards. -/
noncomputable def matePerm : Perm C.BoundaryFlag :=
  let g : C.BoundaryFlag → C.BoundaryFlag := fun φ =>
    (⟨C.boundaryMate φ.1.1, kind_boundaryMate_ne φ.1.2⟩, !φ.2)
  have hg : Function.Involutive g := fun φ =>
    Prod.ext (Subtype.ext (boundaryMate_boundaryMate _)) (by simp [g])
  hg.toPerm g

/-- A dart starting at the vertex of a flag. -/
def tailDart (φ : C.BoundaryFlag) : Fin C.size :=
  if φ.2 then C.next φ.1.1 else φ.1.1

variable {C}

/-- The end permutation changes the end of a flag. -/
@[simp]
theorem endPerm_apply (φ : C.BoundaryFlag) : C.endPerm φ = (φ.1, !φ.2) :=
  rfl

/-- The mate permutation passes to the mate on the boundary, at the other end. -/
@[simp]
theorem matePerm_apply (φ : C.BoundaryFlag) :
    C.matePerm φ = (⟨C.boundaryMate φ.1.1, kind_boundaryMate_ne φ.1.2⟩, !φ.2) :=
  rfl

/-- The corner after the head of a dart. -/
theorem cornerPerm_head (d : {d : Fin C.size // C.kind d ≠ .glued}) :
    C.cornerPerm (d, true) = (⟨C.next d.1, (kind_next_ne_iff d.1).2 d.2⟩, false) :=
  rfl

/-- The corner before the tail of a dart. -/
theorem cornerPerm_tail (d : {d : Fin C.size // C.kind d ≠ .glued}) :
    C.cornerPerm (d, false) = (⟨C.next.symm d.1, (kind_next_ne_iff _).1
      (by rw [Equiv.apply_symm_apply]; exact d.2)⟩, true) :=
  rfl

/-- Turning back at the head of a dart. -/
theorem cornerPerm_next (d : {d : Fin C.size // C.kind d ≠ .glued}) :
    C.cornerPerm (⟨C.next d.1, (kind_next_ne_iff d.1).2 d.2⟩, false) = (d, true) :=
  (cornerPerm_tail _).trans (by simp [-next_apply])

variable (C)

/-- **The boundary is a closed surface.** -/
theorem isFlagSurface_boundary : IsFlagSurface C.endPerm C.cornerPerm C.matePerm where
  invol₀ φ := by simp
  invol₁ φ := by
    obtain ⟨d, _ | _⟩ := φ <;> simp [cornerPerm_head, cornerPerm_tail, -next_apply]
  invol₂ φ := Prod.ext (Subtype.ext (boundaryMate_boundaryMate _)) (by simp)
  ne₀ φ e := absurd (congrArg Prod.snd e) (by simp)
  ne₁ φ e := by
    obtain ⟨d, _ | _⟩ := φ <;>
      exact Bool.noConfusion (congrArg Prod.snd e)
  ne₂ φ e := absurd (congrArg Prod.snd e) (by simp)
  comm φ := by simp
  ne₀₂ φ e := boundaryMate_ne φ.1.2 (congrArg (fun ψ => ψ.1.1) e).symm

variable {C}

/-- A corner does not change the vertex. -/
theorem tailDart_cornerPerm (φ : C.BoundaryFlag) : C.tailDart (C.cornerPerm φ) = C.tailDart φ := by
  obtain ⟨d, _ | _⟩ := φ <;> simp [cornerPerm_head, cornerPerm_tail, tailDart, -next_apply]

/-- Flags of one point of the boundary are of one vertex. -/
theorem vertexSetoid_tailDart {φ ψ : C.BoundaryFlag}
    (h : circleSetoid C.cornerPerm C.matePerm φ ψ) :
    C.vertexSetoid (C.tailDart φ) (C.tailDart ψ) := by
  refine (circleSetoid_le (r := C.vertexSetoid.comap C.tailDart) (fun φ => ?_) fun φ => ?_) h
  · rw [Setoid.comap_rel, tailDart_cornerPerm]
  · obtain ⟨d, _ | _⟩ := φ
    · exact vertexSetoid_next_boundaryMate d.2
    · have := vertexSetoid_next_boundaryMate (kind_boundaryMate_ne d.2)
      rw [boundaryMate_boundaryMate] at this
      exact Setoid.symm' _ this

variable (C)

/-- Every vertex holds one point of the boundary surface. -/
def HasRegularVertices : Prop :=
  ∀ φ ψ : C.BoundaryFlag, C.vertexSetoid (C.tailDart φ) (C.tailDart ψ) →
    circleSetoid C.cornerPerm C.matePerm φ ψ

/-- No edge leads from a lake to a cap along the boundary. -/
def HasSeparateCaps : Prop :=
  ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake

/-- The component of a flag in the boundary is a sphere. -/
def IsSphereAt (φ : C.BoundaryFlag) : Prop :=
  eulerChar (FlagMove.componentPerm₀ C.endPerm C.cornerPerm C.matePerm φ)
    (FlagMove.componentPerm₁ C.endPerm C.cornerPerm C.matePerm φ)
    (FlagMove.componentPerm₂ C.endPerm C.cornerPerm C.matePerm φ) = 2

variable {C}

/-- With separate caps a component of the boundary is made of lakes or of caps. -/
theorem HasSeparateCaps.kind_eq_of_flagSetoid (hC : C.HasSeparateCaps) {φ ψ : C.BoundaryFlag}
    (h : flagSetoid C.endPerm C.cornerPerm C.matePerm φ ψ) :
    C.kind ψ.1.1 = C.kind φ.1.1 := by
  refine ((flagSetoid_le (r := Setoid.ker fun φ : C.BoundaryFlag => C.kind φ.1.1)
    (fun _ => rfl) (fun φ => ?_) fun φ => ?_) h).symm
  · change C.kind φ.1.1 = C.kind (C.cornerPerm φ).1.1
    obtain ⟨⟨d, hd⟩, _ | _⟩ := φ
    · have h' : ∀ y, C.kind y = C.kind (C.next y) := fun y => (C.kind_next y).symm
      change C.kind d = C.kind (C.next.symm d)
      rw [h' (C.next.symm d), Equiv.apply_symm_apply]
    · exact (C.kind_next d).symm
  · change C.kind φ.1.1 = C.kind (C.boundaryMate φ.1.1)
    cases hk : C.kind φ.1.1 with
    | glued => exact absurd hk φ.1.2
    | lake => exact (hC _ hk).symm
    | cap =>
      cases hk' : C.kind (C.boundaryMate φ.1.1) with
      | glued => exact absurd hk' (kind_boundaryMate_ne φ.1.2)
      | cap => rfl
      | lake =>
        have := hC _ hk'
        rw [boundaryMate_boundaryMate, hk] at this
        exact this

namespace Pattern

variable (P : C.Pattern)

/-- An edge of the complex carries one number of points. -/
theorem count_eq_of_circleSetoid (h : circleSetoid C.flip C.glue d e) :
    P.count e = P.count d :=
  ((circleSetoid_le (r := Setoid.ker P.count) (fun x => (P.count_flip x).symm)
    fun x => (P.count_glue x).symm) h).symm

/-- The two darts in the boundary carry one number of points. -/
theorem count_boundaryMate (d : Fin C.size) : P.count (C.boundaryMate d) = P.count d :=
  P.count_eq_of_circleSetoid (circleSetoid_boundaryMate d)

/-- The segments of an edge are numbered backwards on the other dart in the boundary. -/
theorem gapSetoid_boundaryMate (h : C.kind d ≠ .glued) (i : Fin (P.count d + 1)) :
    P.gapSetoid ⟨d, i⟩
      ⟨C.boundaryMate d, ⟨P.count d - i, by rw [P.count_boundaryMate]; omega⟩⟩ := by
  obtain ⟨x, ⟨y, rfl, hy, hrel⟩, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne
    C.glue_glue (glue_eq_self_iff.2 h)
    (P := fun x => ∃ y : Place P.count, y.1 = x ∧ y.2.1 = i.1 ∧ P.gapSetoid ⟨d, i⟩ y)
    ⟨⟨d, i⟩, rfl, rfl, Setoid.refl' _ _⟩
    fun x ⟨y, hyx, hy, hrel⟩ hne => by
      subst hyx
      refine ⟨P.reverseGap C.glue P.count_glue (P.reverseGap C.flip P.count_flip y), rfl, ?_,
        Setoid.trans' _ hrel (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr ⟨hne, rfl⟩)))⟩
      have := y.2.2
      simp only [reverseGap, P.count_flip]
      omega
  refine Setoid.trans' _ hrel ?_
  have hlast : P.reverseGap C.flip P.count_flip y =
      ⟨C.boundaryMate d, ⟨P.count d - i, by rw [P.count_boundaryMate]; omega⟩⟩ := by
    have hc : P.count y.1 = P.count d := by
      rw [← P.count_flip y.1, hxe]
      exact P.count_boundaryMate d
    exact Place.ext_val hxe (by simp only [reverseGap]; omega)
  exact hlast ▸ Relation.EqvGen.rel _ _ (Or.inl rfl)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
