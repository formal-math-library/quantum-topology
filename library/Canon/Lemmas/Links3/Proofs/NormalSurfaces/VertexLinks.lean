import Canon.Lemmas.Links3.Surface.FlagSurfaceCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks

/-!
# The links of the vertices of a patterned complex

A patterned complex is glued from balls along regions of their spheres. The links of its vertices
are surfaces that are glued from triangles, one for each vertex of a map on one of these spheres. A
side of such a triangle is a corner of a region, and a vertex of it an end of an edge. The
coboundary maps of a proof, from the edge ends to the corners and from these to the vertices of the
maps, are those of this surface.

## Main results

* `Published3.Links.VertexLinks.linkSurface`: the links of all vertices as a surface given by flags.
* `Published3.Links.VertexLinks.coboundary_zero`, `Published3.Links.VertexLinks.coboundary_one`: the
  coboundary maps agree.
-/

open Equiv NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Published3.Links.VertexLinks

variable (C : PatternedComplex)

/-- The other end of a side. -/
theorem involutive_end : Function.Involutive fun x : Fin C.size × Bool => (x.1, !x.2) := fun x => by
  simp

/-- The other side at a vertex of a triangle. -/
theorem involutive_turn : Function.Involutive fun x : Fin C.size × Bool =>
    if x.2 then (C.rot⁻¹ x.1, false) else (C.rot x.1, true) := by
  rintro ⟨d, _ | _⟩ <;> simp

/-- The same corner, seen from the other cell. -/
theorem involutive_mate : Function.Involutive fun x : Fin C.size × Bool =>
    if C.kind x.1 = .glued then (C.next (C.glue x.1), !x.2) else x := fun x => by
  by_cases h : C.kind x.1 = .glued
  · simp only [h, if_true, kind_next_glue h, next_glue_next_glue h, Bool.not_not]
  · simp only [h, if_false]

/-- The links of the vertices of a patterned complex, as a surface given by flags. The flag `(d, b)`
is a flag of the side that is given by the corner between the edge of the dart `d` and that before
it. Its vertex is the end of the first of these edges if `b` is false and that of the other one if
`b` is true. -/
def linkSurface : Published3.FlagSurface (Fin C.size × Bool) where
  switch := ![(involutive_end C).toPerm, (involutive_turn C).toPerm, (involutive_mate C).toPerm]
  switch_switch := Fin.forall_fin_succ.2 ⟨involutive_end C,
    Fin.forall_fin_two.2 ⟨involutive_turn C, involutive_mate C⟩⟩
  switch_comm x := by
    by_cases h : C.kind x.1 = .glued <;> simp [h]
  switch_zero_ne x h := by
    simpa using congrArg Prod.snd h
  switch_one_ne x h := by
    obtain ⟨d, _ | _⟩ := x <;> simpa using congrArg Prod.snd h
  switch_two_ne x h := by
    by_cases hx : C.kind x.1 = .glued
    · exact next_glue_ne hx (by simpa [hx] using congrArg Prod.fst h)
    · simpa [hx] using congrArg Prod.snd h

theorem switch_one (x : Fin C.size × Bool) : (linkSurface C).switch 1 x =
    if x.2 then (C.rot⁻¹ x.1, false) else (C.rot x.1, true) := rfl

theorem switch_two (x : Fin C.size × Bool) : (linkSurface C).switch 2 x =
    if C.kind x.1 = .glued then (C.next (C.glue x.1), !x.2) else x := rfl

/-- A name for the cells of a surface given by flags, as a bijection. -/
noncomputable def cellEquiv {Φ V : Type*} [Finite Φ] {S : Published3.FlagSurface Φ} {k : Fin 3}
    (f : Φ → V) (hf : Function.Surjective f) (hs : ∀ j ≠ k, ∀ x, f (S.switch j x) = f x)
    (h : ∀ x y, f x = f y → S.cellOf k x = S.cellOf k y) : S.Cell k ≃ V :=
  Equiv.ofBijective
    (Quotient.lift f fun _ _ hxy => FlagSurface.eq_of_cellOf_eq hs (Quotient.sound hxy))
    ⟨by rintro ⟨x⟩ ⟨y⟩ hxy; exact h x y hxy, fun v => (hf v).imp' (S.cellOf k) fun _ hx => hx⟩

/-- The dart at the end of an edge that is the vertex of a flag. -/
def endDart (x : Fin C.size × Bool) : Fin C.size := if x.2 then C.rot⁻¹ x.1 else x.1

theorem cellOf_zero (x : Fin C.size × Bool) :
    (linkSurface C).cellOf 0 x = (linkSurface C).cellOf 0 (endDart C x, false) := by
  obtain ⟨d, _ | _⟩ := x
  · rfl
  · exact (FlagSurface.cellOf_switch (j := 1) (by decide) (d, true)).symm

variable {C} in
theorem cellOf_end {k : Fin 3} (hk : 0 ≠ k) (d : Fin C.size) (b b' : Bool) :
    (linkSurface C).cellOf k (d, b) = (linkSurface C).cellOf k (d, b') := by
  obtain rfl | rfl := Bool.eq_or_eq_not b b'
  · rfl
  · exact FlagSurface.cellOf_switch hk (d, b')

/-- **The vertices of the links are the ends of the edges.** -/
noncomputable def endEquiv : (linkSurface C).Cell 0 ≃ Quotient C.endSetoid :=
  cellEquiv (fun x => ⟦endDart C x⟧) (fun q => by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨(d, false), rfl⟩)
    (fun j hj x => by
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · rw [switch_one]
        obtain ⟨d, _ | _⟩ := x <;> simp [endDart]
      · rw [switch_two]
        split_ifs with h
        · obtain ⟨d, _ | _⟩ := x
          · refine (Quotient.sound (Relation.EqvGen.rel _ _ ⟨h, ?_⟩)).symm
            simp [endDart]
          · exact Quotient.sound (Relation.EqvGen.rel _ _
              ⟨kind_next_glue h, (flip_glue_next_glue h).symm⟩)
        · rfl)
    fun x y h => by
      have key {d e : Fin C.size} (h : C.endSetoid d e) :
          (linkSurface C).cellOf 0 (d, false) = (linkSurface C).cellOf 0 (e, false) := by
        induction h with
        | rel d e h =>
          rw [← FlagSurface.cellOf_switch (j := 2) (by decide) (d, false), switch_two, if_pos h.1,
            cellOf_zero, h.2]
          simp [endDart]
        | refl => rfl
        | symm _ _ _ h => exact h.symm
        | trans _ _ _ _ _ h h' => exact h.trans h'
      rw [cellOf_zero, cellOf_zero C y]
      exact key (Quotient.exact h)

/-- **The sides of the links are the corners of the regions.** -/
noncomputable def cornerEquiv : (linkSurface C).Cell 1 ≃ Quotient C.cornerSetoid :=
  cellEquiv (fun x => ⟦x.1⟧) (fun q => by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨(d, false), rfl⟩)
    (fun j hj x => by
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · rfl
      · rw [switch_two]
        split_ifs with h
        · exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨h, rfl⟩)).symm
        · rfl)
    fun x y h => by
      obtain h | ⟨h, h'⟩ := cornerSetoid_iff.1 (Quotient.exact h)
      · exact (cellOf_end (by decide) _ _ _).trans
          (congrArg (fun d => (linkSurface C).cellOf 1 (d, y.2)) h.symm)
      · rw [← FlagSurface.cellOf_switch (j := 2) (by decide) x, switch_two, if_pos h, ← h']
        exact cellOf_end (by decide) _ _ _

/-- **The triangles of the links are the vertices of the cells.** -/
noncomputable def vertexEquiv :
    (linkSurface C).Cell 2 ≃ Quotient (Perm.SameCycle.setoid C.rot) :=
  cellEquiv (fun x => ⟦x.1⟧) (fun q => by
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨(d, false), rfl⟩)
    (fun j hj x => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rfl
      · rw [switch_one]
        split_ifs
        · exact Quotient.sound ⟨1, by simp⟩
        · exact Quotient.sound ⟨-1, by simp⟩)
    fun x y h => by
      have hrot (d : Fin C.size) :
          (linkSurface C).cellOf 2 (C.rot d, y.2) = (linkSurface C).cellOf 2 (d, y.2) :=
        (cellOf_end (by decide) _ _ _).trans
          ((FlagSurface.cellOf_switch (j := 1) (by decide) (d, false)).trans
            (cellOf_end (by decide) _ _ _))
      obtain ⟨d, b⟩ := x
      obtain ⟨e, b'⟩ := y
      refine (cellOf_end (by decide) _ _ b').trans ?_
      obtain h | h | h := sameCycle_rot_iff.1 (Quotient.exact h)
      · exact congrArg (fun d => (linkSurface C).cellOf 2 (d, b')) h.symm
      · exact ((congrArg (fun d => (linkSurface C).cellOf 2 (d, b')) h).trans (hrot d)).symm
      · exact ((congrArg (fun d => (linkSurface C).cellOf 2 (d, b')) h).trans
          ((hrot _).trans (hrot d))).symm

/-- **The coboundary maps agree**, from the edge ends to the corners. -/
theorem coboundary_zero (g : Quotient C.endSetoid → ZMod 2) :
    (linkSurface C).coboundary 0 (g ∘ endEquiv C) = endCoboundary g ∘ cornerEquiv C := by
  refine funext fun c => ?_
  obtain ⟨⟨d, b⟩, rfl⟩ := (linkSurface C).cellOf_surjective 1 c
  refine (FlagSurface.coboundary_zero_apply (S := linkSurface C) _ (d, b)).trans ?_
  cases b
  · rfl
  · exact add_comm _ _

/-- **The coboundary maps agree**, from the corners to the vertices of the cells. -/
theorem coboundary_one (z : Quotient C.cornerSetoid → ZMod 2) :
    (linkSurface C).coboundary 1 (z ∘ cornerEquiv C) = cornerCoboundary z ∘ vertexEquiv C := by
  refine funext fun c => ?_
  obtain ⟨d, rfl⟩ : ∃ d, (linkSurface C).cellOf 2 (d, true) = c := by
    obtain ⟨⟨d, _ | _⟩, rfl⟩ := (linkSurface C).cellOf_surjective 2 c
    · exact ⟨d, FlagSurface.cellOf_switch (j := 0) (by decide) (d, false)⟩
    · exact ⟨d, rfl⟩
  have hper : Function.minimalPeriod ((linkSurface C).switch 1 ∘ (linkSurface C).switch 0)
      (d, true) = 3 := by
    refine Function.minimalPeriod_eq_prime (p := 3) ?_ fun h => C.rot_ne d (congrArg Prod.fst h)
    exact congrArg (·, true) (C.rot_rot_rot d)
  refine (FlagSurface.coboundary_one_apply (S := linkSurface C) _ (d, true)).trans ?_
  rw [hper, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rfl

end Published3.Links.VertexLinks
