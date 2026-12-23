/-
A patterned complex thickened along glued regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Thickening glued regions

A set of regions that is to be unglued need not be a surface: it may be pinched at bridges, round
which it passes more than twice. The thickened complex has between every two regions of the set
that are glued a band, the prism over the region, and round every pinch a hub, a prism over a
polygon, glued to the quads of the bands there. The bands and hubs meet the old cells in a proper
surface, and the old darts keep their rotation, flip, kinds and marks.

A dart `band d` is glued to `d`; `quad d` runs along the bottom of the side of the band at the edge
of `d` and `post d` up from its end; `hub d`, `hubPost d` and `cover d` are the darts of the hub
glued to these and that of the end of the hub behind `hubPost d`.

## Main definitions

* `PatternedComplex.IsThickenable`: what thickening asks of the set.
* `PatternedComplex.thicken`: the thickened complex, with `PatternedComplex.thickEquiv`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- A dart of the set on a bridge: the region beyond its edge is glued. -/
def IsPinchDart (W : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∈ W ∧ C.kind (C.flip d) = .glued

/-- Whether a dart is on a bridge is decidable. -/
instance instDecidablePredIsPinchDart (W : Finset (Fin C.size)) :
    DecidablePred (C.IsPinchDart W) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A set of regions that may be thickened. -/
structure IsThickenable (W : Finset (Fin C.size)) : Prop where
  /-- The regions may be unglued. -/
  isUngluable : C.IsUngluable W
  /-- The gluing keeps the bridges. -/
  glue_pinch : ∀ d, C.IsPinchDart W d → C.IsPinchDart W (C.glue d)
  /-- On a bridge the chain of the cut complex leads to a bridge of the set. -/
  mate_pinch : ∀ d, C.IsPinchDart W d → C.IsPinchDart W ((C.unglue isUngluable).boundaryMate d)
  /-- The regions have no marks at their edges. -/
  mark_eq : ∀ d ∈ W, C.mark d = false
  /-- The mark leaving a corner of a region goes on from the glued corner. -/
  mark_corner : ∀ d ∈ W, C.mark (C.rot (C.next d)) = C.mark (C.rot (C.glue d))
  /-- No mark leaves the end of a bridge. -/
  mark_pinch : ∀ d, C.IsPinchDart W d → C.mark (C.rot (C.next d)) = false

/-- The darts of the thickened complex. -/
inductive ThickDart (W : Finset (Fin C.size))
  /-- An old dart. -/
  | old (d : Fin C.size)
  /-- The dart of a band glued to a dart of the set. -/
  | band (x : {d // d ∈ W})
  /-- The dart along the bottom of the side of a band at the edge of a dart. -/
  | quad (x : {d // d ∈ W})
  /-- The dart up a band from the head of a dart. -/
  | post (x : {d // d ∈ W})
  /-- The dart of a hub glued to a bottom. -/
  | hub (x : {d // C.IsPinchDart W d})
  /-- The dart of a hub glued to an upright. -/
  | hubPost (x : {d // C.IsPinchDart W d})
  /-- The dart in the end of a hub. -/
  | cover (x : {d // C.IsPinchDart W d})
  deriving DecidableEq

variable {C} {W : Finset (Fin C.size)}

namespace ThickDart

/-- The thickened darts as a sum. -/
def sumEquiv : C.ThickDart W ≃ Fin C.size ⊕ ({d // d ∈ W} ⊕ ({d // d ∈ W} ⊕ ({d // d ∈ W} ⊕
    ({d // C.IsPinchDart W d} ⊕ ({d // C.IsPinchDart W d} ⊕ {d // C.IsPinchDart W d}))))) where
  toFun
    | .old d => .inl d
    | .band x => .inr (.inl x)
    | .quad x => .inr (.inr (.inl x))
    | .post x => .inr (.inr (.inr (.inl x)))
    | .hub x => .inr (.inr (.inr (.inr (.inl x))))
    | .hubPost x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
    | .cover x => .inr (.inr (.inr (.inr (.inr (.inr x)))))
  invFun
    | .inl d => .old d
    | .inr (.inl x) => .band x
    | .inr (.inr (.inl x)) => .quad x
    | .inr (.inr (.inr (.inl x))) => .post x
    | .inr (.inr (.inr (.inr (.inl x)))) => .hub x
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .hubPost x
    | .inr (.inr (.inr (.inr (.inr (.inr x))))) => .cover x
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- There are finitely many thickened darts. -/
instance instFintype : Fintype (C.ThickDart W) :=
  Fintype.ofEquiv _ sumEquiv.symm

/-- The part of the thickened complex a dart lies in: old, band, quad, side of a hub, end of a
hub. -/
def layer : C.ThickDart W → ℕ
  | .old _ => 0
  | .band _ => 1
  | .quad _ | .post _ => 2
  | .hub _ | .hubPost _ => 3
  | .cover _ => 4

end ThickDart

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- The glued dart in the set. -/
def glued (h : C.IsThickenable W) (x : {d // d ∈ W}) : {d // d ∈ W} :=
  ⟨C.glue x, h.isUngluable.glue_mem _ x.2⟩

/-- The next dart in the set. -/
def after (h : C.IsThickenable W) (x : {d // d ∈ W}) : {d // d ∈ W} :=
  ⟨C.next x, h.isUngluable.next_mem _ x.2⟩

/-- The dart before in the set. -/
def before (h : C.IsThickenable W) (x : {d // d ∈ W}) : {d // d ∈ W} :=
  ⟨C.next.symm x, (h.isUngluable.next_mem_iff _).1 (by rw [Equiv.apply_symm_apply]; exact x.2)⟩

/-- The glued dart on a bridge. -/
def pinchGlued (h : C.IsThickenable W) (x : {d // C.IsPinchDart W d}) :
    {d // C.IsPinchDart W d} :=
  ⟨C.glue x, h.glue_pinch _ x.2⟩

/-- The other end of the chain at a bridge. -/
noncomputable def pinchMate (h : C.IsThickenable W) (x : {d // C.IsPinchDart W d}) :
    {d // C.IsPinchDart W d} :=
  ⟨(C.unglue h.isUngluable).boundaryMate x.1, h.mate_pinch _ x.2⟩

/-- The glued dart in the complex. -/
@[simp]
theorem coe_glued (x : {d // d ∈ W}) : (h.glued x : Fin C.size) = C.glue x :=
  rfl

/-- The dart after in the complex. -/
@[simp]
theorem coe_after (x : {d // d ∈ W}) : (h.after x : Fin C.size) = C.next x :=
  rfl

/-- The dart before in the complex. -/
@[simp]
theorem coe_before (x : {d // d ∈ W}) : (h.before x : Fin C.size) = C.next.symm x :=
  rfl

/-- The glued dart of a pinch in the complex. -/
@[simp]
theorem coe_pinchGlued (x : {d // C.IsPinchDart W d}) :
    (h.pinchGlued x : Fin C.size) = C.glue x :=
  rfl

/-- Gluing twice gives the dart back. -/
@[simp]
theorem glued_glued (x : {d // d ∈ W}) : h.glued (h.glued x) = x :=
  Subtype.ext (C.glue_glue _)

/-- Gluing a pinch twice gives the dart back. -/
@[simp]
theorem pinchGlued_pinchGlued (x : {d // C.IsPinchDart W d}) :
    h.pinchGlued (h.pinchGlued x) = x :=
  Subtype.ext (C.glue_glue _)

/-- The mate of a pinch is an involution. -/
@[simp]
theorem pinchMate_pinchMate (x : {d // C.IsPinchDart W d}) :
    h.pinchMate (h.pinchMate x) = x :=
  Subtype.ext (boundaryMate_boundaryMate (C := C.unglue h.isUngluable) x.1)

/-- The chain at a bridge has two ends. -/
theorem pinchMate_ne (x : {d // C.IsPinchDart W d}) : h.pinchMate x ≠ x := fun e => by
  have hk : (C.unglue h.isUngluable).kind x.1 ≠ .glued := by
    rw [kind_unglue_of_mem _ x.2.1]
    exact RegionKind.noConfusion
  exact boundaryMate_ne (C := C.unglue h.isUngluable) hk (congrArg Subtype.val e)

/-- The dart after the one before is the dart. -/
@[simp]
theorem after_before (x : {d // d ∈ W}) : h.after (h.before x) = x :=
  Subtype.ext (C.next.apply_symm_apply _)

/-- The dart before the one after is the dart. -/
@[simp]
theorem before_after (x : {d // d ∈ W}) : h.before (h.after x) = x :=
  Subtype.ext (C.next.symm_apply_apply _)

/-- The rims of glued regions run oppositely. -/
theorem after_glued_after (x : {d // d ∈ W}) :
    h.after (h.glued (h.after x)) = h.glued x :=
  Subtype.ext (C.next_glue_next _ (h.isUngluable.kind _ x.2))

/-- The upright at the head of a dart seen from the next side of its band. -/
theorem glued_after_glued_after (x : {d // d ∈ W}) :
    h.glued (h.after (h.glued (h.after x))) = x := by
  rw [after_glued_after, glued_glued]

/-- The next dart along a rim. -/
noncomputable def thickNext (h : C.IsThickenable W) : C.ThickDart W → C.ThickDart W
  | .old d => .old (C.next d)
  | .band x => .band (h.before x)
  | .quad x => .post x
  | .post x => .quad (h.glued x)
  | .hub x => .hubPost (h.pinchGlued x)
  | .hubPost x => .hub x
  | .cover x => .cover (h.pinchMate (h.pinchGlued x))

/-- The same edge of a cell from the other end. -/
noncomputable def thickFlip (h : C.IsThickenable W) : C.ThickDart W → C.ThickDart W
  | .old d => .old (C.flip d)
  | .band x => .quad x
  | .quad x => .band x
  | .post x => .post (h.glued (h.after x))
  | .hub x => .hub (h.pinchMate x)
  | .hubPost x => .cover x
  | .cover x => .hubPost x

/-- The gluing. -/
def thickGlue (_h : C.IsThickenable W) : C.ThickDart W → C.ThickDart W
  | .old d => if hd : d ∈ W then .band ⟨d, hd⟩ else .old (C.glue d)
  | .band x => .old x.1
  | .quad x => if hx : C.IsPinchDart W x.1 then .hub ⟨x.1, hx⟩ else .quad x
  | .post x => if hx : C.IsPinchDart W x.1 then .hubPost ⟨x.1, hx⟩ else .post x
  | .hub x => .quad ⟨x.1, x.2.1⟩
  | .hubPost x => .post ⟨x.1, x.2.1⟩
  | .cover x => .cover x

/-- The kinds: bands, hubs and their quads at bridges are glued, the other new regions lakes. -/
def thickKind (_h : C.IsThickenable W) : C.ThickDart W → RegionKind
  | .old d => C.kind d
  | .band _ | .hub _ | .hubPost _ => .glued
  | .quad x | .post x => if C.IsPinchDart W x.1 then .glued else .lake
  | .cover _ => .lake

/-- The marks: the old ones, going on across the bands. -/
def thickMark (_h : C.IsThickenable W) : C.ThickDart W → Bool
  | .old d => C.mark d
  | .post x => C.mark (C.rot (C.next x.1))
  | _ => false

/-- A region lies in one part. -/
theorem layer_thickNext (u : C.ThickDart W) : (h.thickNext u).layer = u.layer := by
  rcases u with d | x | x | x | x | x | x <;> rfl

/-- Flipping twice does nothing. -/
theorem thickFlip_thickFlip (u : C.ThickDart W) : h.thickFlip (h.thickFlip u) = u := by
  rcases u with d | x | x | x | x | x | x <;>
    simp [thickFlip, C.flip_flip, h.glued_after_glued_after]

/-- Gluing twice does nothing. -/
theorem thickGlue_thickGlue (u : C.ThickDart W) : h.thickGlue (h.thickGlue u) = u := by
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W
    · simp [thickGlue, hd]
    · simp [thickGlue, hd, h.isUngluable.glue_mem_iff, C.glue_glue]
  · simp [thickGlue, x.2]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickGlue, hx]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickGlue, hx]
  · simp [thickGlue, x.2]
  · simp [thickGlue, x.2]
  · rfl

/-- Round a tail there are three darts. -/
theorem thickNext_thickFlip_iterate (u : C.ThickDart W) :
    h.thickNext (h.thickFlip (h.thickNext (h.thickFlip (h.thickNext (h.thickFlip u))))) = u := by
  have hb : ∀ x : {d // d ∈ W}, h.before (h.glued (h.glued (h.after x))) = x := fun x => by simp
  have hp : ∀ x : {d // C.IsPinchDart W d},
      h.pinchMate (h.pinchGlued (h.pinchGlued x)) = h.pinchMate x := fun x => by simp
  rcases u with d | x | x | x | x | x | x
  · simp [thickNext, thickFlip, C.flip_flip, C.rot_rot_rot]
  · simp [thickNext, thickFlip]
  · simp [thickNext, thickFlip]
  · simp [thickNext, thickFlip]
  · simp [thickNext, thickFlip]
  · simp [thickNext, thickFlip]
  · simp [thickNext, thickFlip]

/-- No dart is alone at its tail. -/
theorem thickNext_thickFlip_ne (u : C.ThickDart W) : h.thickNext (h.thickFlip u) ≠ u := by
  rcases u with d | x | x | x | x | x | x <;>
    simp [thickNext, thickFlip, C.flip_flip, C.rot_ne]

/-- An edge has two ends. -/
theorem thickFlip_ne (u : C.ThickDart W) : h.thickFlip u ≠ u := by
  rcases u with d | x | x | x | x | x | x
  · simp [thickFlip, C.flip_ne]
  · simp [thickFlip]
  · simp [thickFlip]
  · intro e
    have e' := congrArg Subtype.val (ThickDart.post.inj e)
    refine C.glue_not_sameCycle (C.next x.1) (h.isUngluable.kind _ (h.after x).2) ?_
    simp only [coe_glued, coe_after] at e'
    rw [e']
    exact (Perm.SameCycle.refl C.next x.1).apply_left
  · simp [thickFlip, h.pinchMate_ne]
  · simp [thickFlip]
  · simp [thickFlip]

/-- A region has one kind. -/
theorem thickKind_thickNext (u : C.ThickDart W) :
    h.thickKind (h.thickNext u) = h.thickKind u := by
  rcases u with d | x | x | x | x | x | x
  · exact C.kind_next d
  · rfl
  · rfl
  · have : C.IsPinchDart W (C.glue x.1) ↔ C.IsPinchDart W x.1 :=
      ⟨fun hd => C.glue_glue x.1 ▸ h.glue_pinch _ hd, h.glue_pinch _⟩
    simp [thickKind, thickNext, this]
  · rfl
  · rfl
  · rfl

/-- The gluing keeps the kinds. -/
theorem thickKind_thickGlue (u : C.ThickDart W) :
    h.thickKind (h.thickGlue u) = h.thickKind u := by
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W <;> simp [thickKind, thickGlue, hd, C.kind_glue, h.isUngluable.kind]
  · simp [thickKind, thickGlue, h.isUngluable.kind _ x.2]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickKind, thickGlue, hx]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickKind, thickGlue, hx]
  · simp [thickKind, thickGlue, x.2]
  · simp [thickKind, thickGlue, x.2]
  · rfl

/-- Exactly the darts of glued regions are moved. -/
theorem thickGlue_ne_iff (u : C.ThickDart W) :
    h.thickGlue u ≠ u ↔ h.thickKind u = .glued := by
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W
    · simp [thickKind, thickGlue, hd, h.isUngluable.kind]
    · simpa [thickKind, thickGlue, hd] using C.glue_ne_iff d
  · simp [thickKind, thickGlue]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickKind, thickGlue, hx]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickKind, thickGlue, hx]
  · simp [thickKind, thickGlue]
  · simp [thickKind, thickGlue]
  · simp [thickKind, thickGlue]

/-- The gluing reverses the rims of glued regions. -/
theorem thickNext_thickGlue_thickNext (u : C.ThickDart W) (hu : h.thickKind u = .glued) :
    h.thickNext (h.thickGlue (h.thickNext u)) = h.thickGlue u := by
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W
    · simp [thickNext, thickGlue, hd, h.isUngluable.next_mem_iff, -next_apply,
        IsThickenable.before]
    · simp only [thickNext, thickGlue, dif_neg hd,
        dif_neg (fun e => hd ((h.isUngluable.next_mem_iff d).1 e))]
      exact congrArg ThickDart.old (C.next_glue_next d hu)
  · simp [thickNext, thickGlue, -next_apply]
  · by_cases hx : C.IsPinchDart W x.1
    · simp [thickNext, thickGlue, hx]
    · simp [thickKind, hx] at hu
  · by_cases hx : C.IsPinchDart W x.1
    · have := h.glue_pinch _ hx
      simp [thickNext, thickGlue, hx, this, IsThickenable.glued, IsThickenable.pinchGlued,
        C.glue_glue]
    · simp [thickKind, hx] at hu
  · simp only [thickNext, thickGlue]
    exact congrArg ThickDart.quad (Subtype.ext (C.glue_glue _))
  · simp [thickNext, thickGlue]
  · cases hu

/-- A mark belongs to an edge. -/
theorem thickMark_thickFlip (u : C.ThickDart W) :
    h.thickMark (h.thickFlip u) = h.thickMark u := by
  rcases u with d | x | x | x | x | x | x
  · exact C.mark_flip d
  · rfl
  · rfl
  · show C.mark (C.rot (C.next (C.glue (C.next x.1)))) = C.mark (C.rot (C.next x.1))
    rw [h.mark_corner _ x.2]
    exact congrArg (fun z => C.mark (C.rot z)) (C.next_glue_next _ (h.isUngluable.kind _ x.2))
  · rfl
  · rfl
  · rfl

/-- A mark belongs to an edge of the complex. -/
theorem thickMark_thickGlue (u : C.ThickDart W) :
    h.thickMark (h.thickGlue u) = h.thickMark u := by
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W <;> simp [thickMark, thickGlue, hd, h.mark_eq, C.mark_glue]
  · simp [thickMark, thickGlue, h.mark_eq _ x.2]
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickMark, thickGlue, hx]
  · by_cases hx : C.IsPinchDart W x.1
    · simpa [thickMark, thickGlue, hx] using (h.mark_pinch _ hx).symm
    · simp [thickMark, thickGlue, hx]
  · rfl
  · simpa [thickMark, thickGlue] using h.mark_pinch _ x.2
  · rfl

/-- Marks avoid the caps. -/
theorem thickKind_ne_cap_of_thickMark (u : C.ThickDart W) (hu : h.thickMark u = true) :
    h.thickKind u ≠ .cap := by
  rcases u with d | x | x | x | x | x | x
  · exact C.kind_ne_cap_of_mark d hu
  · cases hu
  · cases hu
  · by_cases hx : C.IsPinchDart W x.1 <;> simp [thickKind, hx]
  · cases hu
  · cases hu
  · cases hu

/-- A rim stays in its part. -/
theorem layer_iterate (u : C.ThickDart W) (n : ℕ) :
    (h.thickNext^[n] u).layer = u.layer := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', layer_thickNext, ih]

/-- No region is glued to itself. -/
theorem thickNext_iterate_ne_thickGlue (u : C.ThickDart W) (hu : h.thickKind u = .glued)
    (n : ℕ) : h.thickNext^[n] u ≠ h.thickGlue u := by
  intro e
  have hl : (h.thickGlue u).layer = u.layer := e ▸ h.layer_iterate u n
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W
    · simp [thickGlue, hd, ThickDart.layer] at hl
    · have key : ∀ n, h.thickNext^[n] (.old d) = .old ((C.next ^ n) d) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply]; rfl
      rw [key, thickGlue, dif_neg hd] at e
      exact C.glue_not_sameCycle d hu ⟨n, by rw [zpow_natCast]; exact ThickDart.old.inj e⟩
  · simp [thickGlue, ThickDart.layer] at hl
  · by_cases hx : C.IsPinchDart W x.1
    · simp [thickGlue, hx, ThickDart.layer] at hl
    · simp [thickKind, hx] at hu
  · by_cases hx : C.IsPinchDart W x.1
    · simp [thickGlue, hx, ThickDart.layer] at hl
    · simp [thickKind, hx] at hu
  · simp [thickGlue, ThickDart.layer] at hl
  · simp [thickGlue, ThickDart.layer] at hl
  · cases hu

/-- The rotation of the thickened complex. -/
noncomputable def thickRot : Perm (C.ThickDart W) where
  toFun u := h.thickNext (h.thickFlip u)
  invFun u := h.thickNext (h.thickFlip (h.thickNext (h.thickFlip u)))
  left_inv := h.thickNext_thickFlip_iterate
  right_inv := h.thickNext_thickFlip_iterate

/-- The flip of the thickened complex. -/
noncomputable def thickFlipPerm : Perm (C.ThickDart W) where
  toFun := h.thickFlip
  invFun := h.thickFlip
  left_inv := h.thickFlip_thickFlip
  right_inv := h.thickFlip_thickFlip

/-- The gluing of the thickened complex. -/
noncomputable def thickGluePerm : Perm (C.ThickDart W) where
  toFun := h.thickGlue
  invFun := h.thickGlue
  left_inv := h.thickGlue_thickGlue
  right_inv := h.thickGlue_thickGlue

end IsThickenable

variable (C) in
/-- The complex thickened along a set of regions. -/
noncomputable def thicken (h : C.IsThickenable W) : PatternedComplex where
  size := Fintype.card (C.ThickDart W)
  rot := (Fintype.equivFin _).permCongr h.thickRot
  flip := (Fintype.equivFin _).permCongr h.thickFlipPerm
  kind d := h.thickKind ((Fintype.equivFin _).symm d)
  glue := (Fintype.equivFin _).permCongr h.thickGluePerm
  mark d := h.thickMark ((Fintype.equivFin _).symm d)
  rot_rot_rot d := by
    simp [IsThickenable.thickRot, h.thickNext_thickFlip_iterate]
  rot_ne d e := h.thickNext_thickFlip_ne ((Fintype.equivFin _).symm d)
    (by simpa [IsThickenable.thickRot, Equiv.eq_symm_apply] using e)
  flip_flip d := by simp [IsThickenable.thickFlipPerm, h.thickFlip_thickFlip]
  flip_ne d e := h.thickFlip_ne ((Fintype.equivFin _).symm d)
    (by simpa [IsThickenable.thickFlipPerm, Equiv.eq_symm_apply] using e)
  kind_next d := by
    simp [IsThickenable.thickRot, IsThickenable.thickFlipPerm, h.thickFlip_thickFlip,
      h.thickKind_thickNext]
  glue_glue d := by simp [IsThickenable.thickGluePerm, h.thickGlue_thickGlue]
  glue_ne_iff d := by
    rw [← h.thickGlue_ne_iff]
    simp [IsThickenable.thickGluePerm, Equiv.eq_symm_apply]
  kind_glue d := by simp [IsThickenable.thickGluePerm, h.thickKind_thickGlue]
  next_glue_next d hd := by
    simp [IsThickenable.thickRot, IsThickenable.thickFlipPerm, IsThickenable.thickGluePerm,
      h.thickFlip_thickFlip, h.thickNext_thickGlue_thickNext _ hd]
  glue_not_sameCycle d hd hs := by
    obtain ⟨u, rfl⟩ := (Fintype.equivFin _).surjective d
    simp only [Equiv.symm_apply_apply] at hd
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have key : ∀ m, (((Fintype.equivFin _).permCongr h.thickRot *
        (Fintype.equivFin _).permCongr h.thickFlipPerm) ^ m) (Fintype.equivFin _ u) =
          Fintype.equivFin (C.ThickDart W) (h.thickNext^[m] u) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
        simp [IsThickenable.thickRot, IsThickenable.thickFlipPerm, h.thickFlip_thickFlip]
    exact h.thickNext_iterate_ne_thickGlue u hd n
      (by simpa [IsThickenable.thickGluePerm] using (key n).symm.trans hn)
  mark_flip d := by simp [IsThickenable.thickFlipPerm, h.thickMark_thickFlip]
  mark_glue d := by simp [IsThickenable.thickGluePerm, h.thickMark_thickGlue]
  kind_ne_cap_of_mark d hd := h.thickKind_ne_cap_of_thickMark _ hd

variable (h : C.IsThickenable W)

/-- A numbering of the darts of the thickened complex. -/
noncomputable def thickEquiv : C.ThickDart W ≃ Fin (C.thicken h).size :=
  Fintype.equivFin _

/-- The flip of the thickened complex on its darts. -/
@[simp]
theorem thicken_flip (u : C.ThickDart W) :
    (C.thicken h).flip (thickEquiv h u) = thickEquiv h (h.thickFlip u) :=
  congrArg (fun w => Fintype.equivFin _ (h.thickFlip w))
    ((Fintype.equivFin _).symm_apply_apply u)

/-- The rotation of the thickened complex on its darts. -/
@[simp]
theorem thicken_rot (u : C.ThickDart W) :
    (C.thicken h).rot (thickEquiv h u) = thickEquiv h (h.thickNext (h.thickFlip u)) :=
  congrArg (fun w => Fintype.equivFin _ (h.thickRot w))
    ((Fintype.equivFin _).symm_apply_apply u)

/-- The next dart of the thickened complex along a rim. -/
theorem thicken_next (u : C.ThickDart W) :
    (C.thicken h).next (thickEquiv h u) = thickEquiv h (h.thickNext u) := by
  rw [next_apply, thicken_flip, thicken_rot, h.thickFlip_thickFlip]

/-- The gluing of the thickened complex on its darts. -/
@[simp]
theorem thicken_glue (u : C.ThickDart W) :
    (C.thicken h).glue (thickEquiv h u) = thickEquiv h (h.thickGlue u) :=
  congrArg (fun w => Fintype.equivFin _ (h.thickGlue w))
    ((Fintype.equivFin _).symm_apply_apply u)

/-- The kinds in the thickened complex. -/
@[simp]
theorem thicken_kind (u : C.ThickDart W) :
    (C.thicken h).kind (thickEquiv h u) = h.thickKind u :=
  congrArg h.thickKind ((Fintype.equivFin _).symm_apply_apply u)

/-- The marks in the thickened complex. -/
@[simp]
theorem thicken_mark (u : C.ThickDart W) :
    (C.thicken h).mark (thickEquiv h u) = h.thickMark u :=
  congrArg h.thickMark ((Fintype.equivFin _).symm_apply_apply u)

end NormalSurfaces.Knottedness.PatternedComplex
