/-
Patterned cell complexes are gluings of polyhedra.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Published3.PolyhedralGluing.Basic

/-!
# Patterned cell complexes as gluings of polyhedra

The certificate of knottedness cuts a 3-manifold into patterned cell complexes: balls with trivalent
maps on their boundary spheres, which are glued along regions.  They are the official gluings of
polyhedra in which three edges meet at every vertex of a polyhedron, with a choice of caps, among
the faces that are not glued, and of marked edges.

## Main definitions and results

* `Published3.Links.PatternedComplex.gluing C`: the complex `C` as an official gluing of polyhedra.
* `Published3.Links.PatternedComplex.IsPatterned G cap mark`: the gluings, caps and marks that come
  from complexes.
* `Published3.Links.PatternedComplex.ofGluing`: the complex of such a gluing.
* `Published3.Links.PatternedComplex.gluing_ofGluing`, `ofGluing_gluing`: the two constructions are
  inverse to each other.
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness

/-- The gluing of polyhedra given by a patterned cell complex: the regions are the faces, and the
darts are their sides. -/
def gluing (C : PatternedComplex) : PolyhedralGluing (Fin C.size) where
  next := C.next
  flip := C.flip
  glue := C.glue
  flip_flip := C.flip_flip
  flip_ne := C.flip_ne
  glue_glue := C.glue_glue
  next_glue_next d h := C.next_glue_next d ((C.glue_ne_iff d).1 h)
  not_sameCycle_glue d h := C.glue_not_sameCycle d ((C.glue_ne_iff d).1 h)

/-- Three edges meet at every vertex of the polyhedra of `G`, the set `cap` consists of the sides of
some of the faces that are not glued (the others are the lakes of the complex), and the set `mark`
of the sides of edges that are on no face of `cap`. -/
structure IsPatterned {D : Type*} [Finite D] (G : PolyhedralGluing D) (cap mark : Set D) :
    Prop where
  next_flip_three (d : D) : G.next (G.flip (G.next (G.flip (G.next (G.flip d))))) = d
  next_flip_ne (d : D) : G.next (G.flip d) ≠ d
  next_mem_cap_iff (d : D) : G.next d ∈ cap ↔ d ∈ cap
  glue_eq_self {d : D} : d ∈ cap → G.glue d = d
  flip_mem_mark_iff (d : D) : G.flip d ∈ mark ↔ d ∈ mark
  glue_mem_mark_iff (d : D) : G.glue d ∈ mark ↔ d ∈ mark
  notMem_cap {d : D} : d ∈ mark → d ∉ cap

/-- The caps and the marks of a patterned cell complex. -/
theorem isPatterned_gluing (C : PatternedComplex) :
    IsPatterned (gluing C) {d | C.kind d = .cap} {d | C.mark d = true} where
  next_flip_three d := by simpa [gluing, C.flip_flip] using C.rot_rot_rot d
  next_flip_ne d := by simpa [gluing, C.flip_flip] using C.rot_ne d
  next_mem_cap_iff d := by simp [gluing, C.kind_next]
  glue_eq_self {d} h := C.glue_eq_self fun h' => by cases h.symm.trans h'
  flip_mem_mark_iff d := by simp [gluing, C.mark_flip]
  glue_mem_mark_iff d := by simp [gluing, C.mark_glue]
  notMem_cap {d} h := C.kind_ne_cap_of_mark d h

/-- A side is glued if and only if the next side of its face is. -/
theorem glue_next_eq_self_iff {D : Type*} [Finite D] (G : PolyhedralGluing D) (d : D) :
    G.glue (G.next d) = G.next d ↔ G.glue d = d := by
  constructor
  · intro h
    by_contra hd
    refine G.not_sameCycle_glue d hd ⟨2, ?_⟩
    rw [← G.next_glue_next d hd, h]
    rfl
  · intro h
    by_contra hd
    have h1 := G.next_glue_next (G.glue (G.next d)) (by rw [G.glue_glue]; exact Ne.symm hd)
    rw [G.glue_glue] at h1
    have h2 : G.next (G.glue (G.next d)) = d := by
      rw [← G.glue_glue (G.next (G.glue (G.next d))), G.next.injective h1, h]
    refine G.not_sameCycle_glue (G.next d) hd ⟨-2, ?_⟩
    rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]
    exact congrArg G.next h2.symm

open Classical in
/-- The kind of the region of a side: a cap, a lake or a glued region. -/
noncomputable def regionKind {D : Type*} [Finite D] (G : PolyhedralGluing D) (cap : Set D) (d : D) :
    RegionKind :=
  if d ∈ cap then .cap else if G.glue d = d then .lake else .glued

theorem regionKind_eq_cap_iff {D : Type*} [Finite D] (G : PolyhedralGluing D) (cap : Set D)
    (d : D) : regionKind G cap d = .cap ↔ d ∈ cap := by
  unfold regionKind
  split_ifs <;> simp_all

section

variable {n : ℕ} {G : PolyhedralGluing (Fin n)} {cap mark : Set (Fin n)}

theorem IsPatterned.regionKind_eq_glued_iff (h : IsPatterned G cap mark) (d : Fin n) :
    regionKind G cap d = .glued ↔ G.glue d ≠ d := by
  have := h.glue_eq_self (d := d)
  unfold regionKind
  split_ifs <;> simp_all

open Classical in
/-- The patterned cell complex of a gluing of polyhedra with given caps and marks. -/
noncomputable def ofGluing (h : IsPatterned G cap mark) : PatternedComplex where
  size := n
  rot := G.next * G.flip
  flip := G.flip
  kind := regionKind G cap
  glue := G.glue
  mark d := decide (d ∈ mark)
  rot_rot_rot := h.next_flip_three
  rot_ne := h.next_flip_ne
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  kind_next d := by
    have h1 := h.next_mem_cap_iff d
    have h2 := glue_next_eq_self_iff G d
    rw [Equiv.Perm.mul_apply, G.flip_flip]
    unfold regionKind
    split_ifs <;> simp_all
  glue_glue := G.glue_glue
  glue_ne_iff d := (h.regionKind_eq_glued_iff d).symm
  kind_glue d := by
    by_cases hd : G.glue d = d
    · rw [hd]
    · rw [(h.regionKind_eq_glued_iff d).2 hd, h.regionKind_eq_glued_iff, G.glue_glue]
      exact Ne.symm hd
  next_glue_next d hd := by
    simpa [G.flip_flip] using G.next_glue_next d ((h.regionKind_eq_glued_iff d).1 hd)
  glue_not_sameCycle d hd := by
    rw [mul_assoc, show G.flip * G.flip = 1 from Equiv.ext G.flip_flip, mul_one]
    exact G.not_sameCycle_glue d ((h.regionKind_eq_glued_iff d).1 hd)
  mark_flip d := by simp [h.flip_mem_mark_iff]
  mark_glue d := by simp [h.glue_mem_mark_iff]
  kind_ne_cap_of_mark d hd := by
    rw [Ne, regionKind_eq_cap_iff]
    exact h.notMem_cap (of_decide_eq_true hd)

/-- Every gluing of polyhedra with suitable caps and marks is that of a patterned cell complex. -/
theorem gluing_ofGluing (h : IsPatterned G cap mark) : gluing (ofGluing h) = G ∧
    {d | (ofGluing h).kind d = .cap} = cap ∧ {d | (ofGluing h).mark d = true} = mark := by
  refine ⟨?_, Set.ext (regionKind_eq_cap_iff G cap), Set.ext fun d => by simp [ofGluing]⟩
  have h1 : (ofGluing h).next = G.next := by
    change G.next * G.flip * G.flip = G.next
    rw [mul_assoc, show G.flip * G.flip = 1 from Equiv.ext G.flip_flip, mul_one]
  cases G
  simp only [gluing]
  congr

end

/-- A patterned cell complex is determined by its gluing of polyhedra, its caps and its marks. -/
theorem ofGluing_gluing (C : PatternedComplex) : ofGluing (isPatterned_gluing C) = C := by
  have h1 : C.next * C.flip = C.rot := Equiv.ext fun d => by simp [C.flip_flip]
  have h2 : regionKind (gluing C) {d | C.kind d = .cap} = C.kind := funext fun d => by
    have h3 := C.glue_ne_iff d
    cases h : C.kind d <;> simp_all [regionKind, gluing]
  cases C
  simp only [ofGluing, gluing] at h1 h2 ⊢
  congr
  simp

end Published3.Links.PatternedComplex
