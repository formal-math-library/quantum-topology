/-
Parts of a complex that are products of a surface and an interval.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path

/-!
# Product parts

A product part is made of cells that are prisms between two lakes, named by the darts of their
vertical edges, with their two ends told apart. The ends make up a surface of polygons: the next
side along the rim of an end is `endNext`, and the side of the neighbouring end is `endPartner`.
The rims between ends and glued sides are unmarked and those between ends and lakes are marked.

## Main definitions

* `PatternedComplex.opposite`, `endRim`, `endNext`, `endPartner`: the surface of the ends.
* `PatternedComplex.IsProductPart`, `IsProductPart.dartSet`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The other vertical edge of a four-sided side. -/
def opposite : Perm (Fin C.size) :=
  C.next * C.next

/-- The dart in the end at the head of a vertical dart, on the rim edge after it. -/
def endRim : Perm (Fin C.size) :=
  C.flip * C.next

/-- The vertical dart of the next side along the rim of an end. -/
def endNext : Perm (Fin C.size) :=
  C.opposite * C.flip

/-- The vertical dart of the side across the rim of an end in the neighbouring cell; itself at the
boundary. -/
def endPartner (v : Fin C.size) : Fin C.size :=
  if C.kind v = .glued then C.opposite (C.glue v) else v

/-- The verticals `vert` make up a product part that is glued only to itself, has no cap side and
marks exactly the rims at lakes, and `top` tells the two ends of each of its cells apart. -/
structure IsProductPart (vert : Finset (Fin C.size)) (top : Fin C.size → Bool) : Prop
    extends C.IsProductSet vert where
  /-- The verticals are glued to verticals. -/
  glue_vert : ∀ v ∈ vert, C.glue v ∈ vert
  /-- No side is a cap. -/
  kind_ne_cap : ∀ v ∈ vert, C.kind v ≠ .cap
  /-- Exactly the rims at lakes are marked. -/
  mark_next : ∀ v ∈ vert, C.mark (C.next v) = decide (C.kind v = .lake)
  /-- A vertical edge leads from one end to the other. -/
  top_flip : ∀ v ∈ vert, top (C.flip v) = !top v
  /-- The two vertical darts of a side point to different ends. -/
  top_opposite : ∀ v ∈ vert, top (C.opposite v) = !top v

variable {C}

/-- The next dart of the next one. -/
theorem opposite_apply (v : Fin C.size) : C.opposite v = C.next (C.next v) := rfl

/-- The end dart, spelt out. -/
theorem endRim_apply (v : Fin C.size) : C.endRim v = C.flip (C.next v) := rfl

/-- The next side of an end, spelt out. -/
theorem endNext_apply (v : Fin C.size) : C.endNext v = C.opposite (C.flip v) := rfl

/-- The flipped end dart is the rim of the side. -/
@[simp]
theorem flip_endRim (v : Fin C.size) : C.flip (C.endRim v) = C.next v := C.flip_flip _

/-- The other vertical edge of a side has the kind of the side. -/
theorem kind_opposite (v : Fin C.size) : C.kind (C.opposite v) = C.kind v := by
  simp [opposite, C.kind_next]

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool} (h : C.IsProductPart vert top)
  {v : Fin C.size}

include h

/-- A side has two vertical edges. -/
theorem opposite_mem (v : Fin C.size) (hv : v ∈ vert) : C.opposite v ∈ vert :=
  h.next_next_mem v hv

/-- The other vertical edge of the other one. -/
theorem opposite_opposite (v : Fin C.size) (hv : v ∈ vert) : C.opposite (C.opposite v) = v :=
  h.rim v hv

/-- The ends are lakes. -/
theorem kind_endRim (v : Fin C.size) (hv : v ∈ vert) : C.kind (C.endRim v) = .lake :=
  h.kind_end v hv

/-- The ends are not sides. -/
theorem endRim_not_mem (v : Fin C.size) (hv : v ∈ vert) : C.endRim v ∉ vert := fun e => by
  have := h.flip_mem _ e
  rw [endRim_apply, C.flip_flip] at this
  exact h.next_not_mem v hv this

/-- Next along the rim of a side from the other vertical edge. -/
theorem next_next_opposite (hv : v ∈ vert) : C.next (C.next (C.opposite v)) = v :=
  h.opposite_opposite v hv

/-- The ends follow the sides round their rims. -/
theorem next_endRim (hv : v ∈ vert) : C.next (C.endRim v) = C.endRim (C.endNext v) := by
  set y := C.next (C.opposite (C.flip v)) with hy
  have h₁ : C.next y = C.flip v := h.next_next_opposite (h.flip_mem v hv)
  have h₂ : C.next (C.endRim v) = C.rot (C.next v) := by rw [next_apply, flip_endRim]
  have h₃ : C.rot (C.flip y) = C.flip v := h₁
  have h₄ : C.rot (C.flip v) = C.next v := rfl
  have h₅ := C.rot_rot_rot (C.flip y)
  rw [h₃, h₄] at h₅
  rw [h₂, h₅]
  rfl

/-- The glued rim of a glued side. -/
theorem glue_next (hv : v ∈ vert) (hg : C.kind v = .glued) :
    C.glue (C.next v) = C.next (C.endPartner v) := by
  rw [endPartner, if_pos hg]
  refine C.next.injective ?_
  rw [show C.next (C.glue (C.next v)) = C.glue v from C.next_glue_next v hg]
  exact (h.next_next_opposite (h.glue_vert v hv)).symm

/-- The other vertical edge of a glued side is glued to the other one. -/
theorem glue_opposite (hv : v ∈ vert) (hg : C.kind v = .glued) :
    C.glue (C.opposite v) = C.opposite (C.glue v) := by
  set u := C.opposite v with hu
  have h₁ : C.next (C.glue (C.next v)) = C.glue v := C.next_glue_next v hg
  have h₂ : C.next (C.glue u) = C.glue (C.next v) :=
    C.next_glue_next (C.next v) (by rwa [show C.kind (C.next v) = C.kind v from C.kind_next v])
  refine C.next.injective (C.next.injective ?_)
  rw [h₂, h₁]
  exact (h.next_next_opposite (h.glue_vert v hv)).symm

/-- The partner of a side of an end is one. -/
theorem endPartner_mem (hv : v ∈ vert) : C.endPartner v ∈ vert := by
  rw [endPartner]
  split
  · exact h.opposite_mem _ (h.glue_vert v hv)
  · exact hv

omit h in
/-- The partner of a side has its kind. -/
theorem kind_endPartner (v : Fin C.size) : C.kind (C.endPartner v) = C.kind v := by
  rw [endPartner]
  split
  · rw [kind_opposite, C.kind_glue]
  · rfl

/-- Partners are partners of each other. -/
theorem endPartner_endPartner (hv : v ∈ vert) : C.endPartner (C.endPartner v) = v := by
  by_cases hg : C.kind v = .glued
  · rw [endPartner, if_pos ((kind_endPartner v).trans hg), endPartner, if_pos hg,
      h.glue_opposite (h.glue_vert v hv) ((C.kind_glue v).trans hg), C.glue_glue,
      h.opposite_opposite v hv]
  · simp [endPartner, hg]

/-- The next side along the rim of an end is one. -/
theorem endNext_mem (hv : v ∈ vert) : C.endNext v ∈ vert :=
  h.opposite_mem _ (h.flip_mem v hv)

/-- The next side of an end is at the same end. -/
theorem top_endNext (hv : v ∈ vert) : top (C.endNext v) = top v := by
  rw [endNext_apply, h.top_opposite _ (h.flip_mem v hv), h.top_flip v hv, Bool.not_not]

/-- A side that is not glued is at a lake. -/
theorem kind_eq_lake (hv : v ∈ vert) (hg : C.kind v ≠ .glued) : C.kind v = .lake := by
  cases hk : C.kind v with
  | glued => exact absurd hk hg
  | lake => rfl
  | cap => exact absurd hk (h.kind_ne_cap v hv)

/-- The rim at an end is marked at the boundary only. -/
theorem mark_endRim (hv : v ∈ vert) : C.mark (C.endRim v) = decide (C.kind v = .lake) := by
  rw [endRim_apply, C.mark_flip, h.mark_next v hv]

omit h in
/-- The darts of a product part. -/
def dartSet (_ : C.IsProductPart vert top) (d : Fin C.size) : Prop :=
  d ∈ vert ∨ ∃ v ∈ vert, d = C.next v ∨ d = C.endRim v

/-- The part is closed under the flip. -/
theorem dartSet_flip {d : Fin C.size} (hd : h.dartSet d) : h.dartSet (C.flip d) := by
  rcases hd with hd | ⟨v, hv, rfl | rfl⟩
  · exact .inl (h.flip_mem d hd)
  · exact .inr ⟨v, hv, .inr rfl⟩
  · exact .inr ⟨v, hv, .inl (flip_endRim v)⟩

/-- The part is closed under going along rims. -/
theorem dartSet_next {d : Fin C.size} (hd : h.dartSet d) : h.dartSet (C.next d) := by
  rcases hd with hd | ⟨v, hv, rfl | rfl⟩
  · exact .inr ⟨d, hd, .inl rfl⟩
  · exact .inl (h.opposite_mem v hv)
  · exact .inr ⟨_, h.endNext_mem hv, .inr (h.next_endRim hv)⟩

/-- The part is closed under the gluing. -/
theorem dartSet_glue {d : Fin C.size} (hd : h.dartSet d) : h.dartSet (C.glue d) := by
  by_cases hg : C.kind d = .glued
  · rcases hd with hd | ⟨v, hv, rfl | rfl⟩
    · exact .inl (h.glue_vert d hd)
    · refine .inr ⟨_, h.endPartner_mem hv, .inl (h.glue_next hv ?_)⟩
      rwa [← show C.kind (C.next v) = C.kind v from C.kind_next v]
    · rw [h.kind_endRim v hv] at hg
      cases hg
  · rwa [C.glue_eq_self hg]

/-- The part is closed under going across in the boundary. -/
theorem dartSet_boundaryMate {d : Fin C.size} (hd : h.dartSet d) :
    h.dartSet (C.boundaryMate d) := by
  have := (StateCircles.circleSetoid_le (r := Setoid.ker h.dartSet)
    (fun x => propext ⟨fun hx => h.dartSet_flip hx,
      fun hx => by have := h.dartSet_flip hx; rwa [C.flip_flip] at this⟩)
    fun x => propext ⟨fun hx => h.dartSet_glue hx,
      fun hx => by have := h.dartSet_glue hx; rwa [C.glue_glue] at this⟩)
    (circleSetoid_boundaryMate d)
  exact (Eq.to_iff this).1 hd

/-- The part holds the whole rim of each of its darts. -/
theorem dartSet_of_next {d : Fin C.size} (hd : h.dartSet (C.next d)) : h.dartSet d := by
  obtain ⟨n, hn⟩ := (show C.next.SameCycle (C.next d) d from
    (Perm.SameCycle.refl C.next d).apply_left).exists_nat_pow_eq
  suffices ∀ n, h.dartSet ((C.next ^ n) (C.next d)) from hn ▸ this n
  intro n
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h.dartSet_next ih

/-- Across a vertical edge lies a vertical edge. -/
theorem boundaryMate_mem (hv : v ∈ vert) : C.boundaryMate v ∈ vert := by
  have := (StateCircles.circleSetoid_le (r := Setoid.ker fun x => x ∈ vert)
    (fun x => propext ⟨fun hx => h.flip_mem x hx,
      fun hx => by have := h.flip_mem _ hx; rwa [C.flip_flip] at this⟩)
    fun x => propext ⟨fun hx => h.glue_vert x hx,
      fun hx => by have := h.glue_vert _ hx; rwa [C.glue_glue] at this⟩)
    (circleSetoid_boundaryMate v)
  exact (Eq.to_iff this).1 hv

/-- Across a glued rim of an end lies the partner's end. -/
theorem boundaryMate_endRim_of_glued (hv : v ∈ vert) (hg : C.kind v = .glued) :
    C.boundaryMate (C.endRim v) = C.endRim (C.endPartner v) := by
  have hk : C.kind (C.endRim v) ≠ .glued := by simp [h.kind_endRim v hv]
  have hk' : C.kind (C.endRim (C.endPartner v)) ≠ .glued := by
    simp [h.kind_endRim _ (h.endPartner_mem hv)]
  have hc : StateCircles.circleSetoid C.flip C.glue (C.endRim v)
      (C.endRim (C.endPartner v)) := by
    refine Setoid.trans' _ (StateCircles.circleSetoid_apply_left C.flip C.glue _) ?_
    rw [flip_endRim]
    refine Setoid.trans' _ (StateCircles.circleSetoid_apply_right C.flip C.glue _) ?_
    rw [h.glue_next hv hg]
    exact StateCircles.circleSetoid_apply_left C.flip C.glue _
  rcases eq_or_eq_boundaryMate hk hk' hc with e | e
  · have e' := C.next.injective (C.flip.injective e)
    rw [endPartner, if_pos hg] at e'
    refine absurd (?_ : C.next.SameCycle v (C.glue v)) (C.glue_not_sameCycle v hg)
    exact (show C.next.SameCycle (C.glue v) v from ⟨2, by
      rw [zpow_two, Perm.mul_apply]; exact e'⟩).symm
  · exact e.symm

/-- Across the rim at a lake lies the side. -/
theorem boundaryMate_endRim_of_lake (hv : v ∈ vert) (hg : C.kind v ≠ .glued) :
    C.boundaryMate (C.endRim v) = C.next v := by
  have hk : C.kind (C.endRim v) ≠ .glued := by simp [h.kind_endRim v hv]
  have hk' : C.kind (C.next v) ≠ .glued := (kind_next_ne_iff v).2 hg
  have hc : StateCircles.circleSetoid C.flip C.glue (C.endRim v) (C.next v) := by
    have := StateCircles.circleSetoid_apply_left C.flip C.glue (C.endRim v)
    rwa [flip_endRim] at this
  rcases eq_or_eq_boundaryMate hk hk' hc with e | e
  · exact absurd e (fun e => C.flip_ne (C.next v) e.symm)
  · exact e.symm

/-- Across the rim at a lake lies the end. -/
theorem boundaryMate_next (hv : v ∈ vert) (hg : C.kind v ≠ .glued) :
    C.boundaryMate (C.next v) = C.endRim v := by
  rw [← h.boundaryMate_endRim_of_lake hv hg, boundaryMate_boundaryMate]

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
