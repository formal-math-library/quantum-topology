/-
Gluings of triangles along their sides.
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gluings of triangles

The links of the vertices of a gluing of tetrahedra are gluings of triangles along sides.  Here a
triangle has corners `0, 1, 2` and the side `a` is the one opposite the corner `a`.  A gluing is a
sphere when it is connected and twice its number of vertices exceeds the number of triangles by
four, which says that its Euler characteristic is two.
-/

open Equiv

/-- A pairing of the sides of a family of triangles, each pair with a bijection of the corners. -/
structure ClosedTriangleGluing (α : Type) where
  /-- The side glued to a side. -/
  partner : α × Fin 3 → α × Fin 3
  /-- The bijection of the corners by which a side is glued. -/
  map : α × Fin 3 → Perm (Fin 3)
  /-- Gluing is an involution. -/
  partner_partner : ∀ s, partner (partner s) = s
  /-- No side is glued to itself. -/
  partner_ne : ∀ s, partner s ≠ s
  /-- The bijection carries the corner opposite a side to that opposite its partner. -/
  map_self : ∀ s, map s s.2 = (partner s).2
  /-- The partner is glued back by the inverse. -/
  map_partner : ∀ s, map (partner s) = (map s)⁻¹

namespace ClosedTriangleGluing

variable {α β : Type} (L : ClosedTriangleGluing α)

/-- Two corners are identified across a side. -/
def CornerGlued (c d : α × Fin 3) : Prop :=
  ∃ a, a ≠ c.2 ∧ ((L.partner (c.1, a)).1, L.map (c.1, a) c.2) = d

/-- The vertices of a gluing of triangles: the classes of its corners. -/
def Vertex : Type :=
  Quot L.CornerGlued

/-- The vertex at a corner. -/
def vertexAt (c : α × Fin 3) : L.Vertex :=
  Quot.mk _ c

/-- Corners identified across a side give one vertex. -/
theorem vertexAt_map {t : α} {a b : Fin 3} (h : a ≠ b) :
    L.vertexAt ((L.partner (t, a)).1, L.map (t, a) b) = L.vertexAt (t, b) :=
  (Quot.sound (show L.CornerGlued (t, b) ((L.partner (t, a)).1, L.map (t, a) b) from
    ⟨a, h, rfl⟩)).symm

/-- Every vertex is at some corner. -/
theorem exists_vertexAt (v : L.Vertex) : ∃ c, L.vertexAt c = v :=
  Quot.exists_rep v

instance [Finite α] : Finite L.Vertex :=
  Finite.of_surjective L.vertexAt fun v => L.exists_vertexAt v

/-- The number of corners at a vertex. -/
noncomputable def degree (v : L.Vertex) : ℕ :=
  Nat.card {c // L.vertexAt c = v}

/-- No triangle has two corners at the vertex. -/
def IsLoopFree (v : L.Vertex) : Prop :=
  ∀ t b b', L.vertexAt (t, b) = v → L.vertexAt (t, b') = v → b = b'

/-- Two triangles share a side. -/
def Adjacent (t t' : α) : Prop :=
  ∃ a, (L.partner (t, a)).1 = t'

/-- A connected gluing with Euler characteristic two. -/
structure IsSphere : Prop where
  /-- Any two triangles are joined through shared sides. -/
  connected : ∀ t t', Relation.ReflTransGen L.Adjacent t t'
  /-- The Euler characteristic is two. -/
  euler : 2 * Nat.card L.Vertex = Nat.card α + 4

variable {L} in
/-- Adjacency of triangles is symmetric. -/
theorem Adjacent.symm {t t' : α} (h : L.Adjacent t t') : L.Adjacent t' t := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨(L.partner (t, a)).2, by rw [Prod.mk.eta, L.partner_partner]⟩

/-- A triangle is not adjacent through a side to that same side. -/
theorem map_ne {t : α} {a b : Fin 3} (h : a ≠ b) : (L.partner (t, a)).2 ≠ L.map (t, a) b := by
  rw [← L.map_self]
  exact fun he => h ((L.map (t, a)).injective he)

/-- The gluing with its triangles renamed along `e` and the corners of each renamed by `π`. -/
def relabel (e : β ≃ α) (π : β → Perm (Fin 3)) : ClosedTriangleGluing β where
  partner s :=
    (e.symm (L.partner (e s.1, π s.1 s.2)).1,
      (π (e.symm (L.partner (e s.1, π s.1 s.2)).1))⁻¹ (L.partner (e s.1, π s.1 s.2)).2)
  map s :=
    (π (e.symm (L.partner (e s.1, π s.1 s.2)).1))⁻¹ * L.map (e s.1, π s.1 s.2) * π s.1
  partner_partner s := by simp [L.partner_partner]
  partner_ne s h := by
    simp only [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    refine L.partner_ne (e s.1, π s.1 s.2) (Prod.ext (e.symm_apply_eq.1 h1) ?_)
    rw [h1] at h2
    exact Perm.inv_eq_iff_eq.1 h2
  map_self s := by simp [L.map_self]
  map_partner s := by simp [L.partner_partner, L.map_partner, mul_assoc]

/-- The corner of the original gluing that a relabelled corner is. -/
def oldCorner (e : β ≃ α) (π : β → Perm (Fin 3)) : β × Fin 3 ≃ α × Fin 3 where
  toFun c := (e c.1, π c.1 c.2)
  invFun c := (e.symm c.1, (π (e.symm c.1))⁻¹ c.2)
  left_inv c := by simp
  right_inv c := by simp

/-- Identified corners stay so under relabelling. -/
theorem cornerGlued_relabel (e : β ≃ α) (π : β → Perm (Fin 3)) (c d : β × Fin 3) :
    (L.relabel e π).CornerGlued c d ↔
      L.CornerGlued (oldCorner e π c) (oldCorner e π d) := by
  simp only [CornerGlued, relabel, oldCorner, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨π c.1 a, fun h => ha ((π c.1).injective h), by simp⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨(π c.1)⁻¹ a, fun hh => ha (Perm.inv_eq_iff_eq.1 hh), ?_⟩
    simp only [Perm.coe_inv, Equiv.apply_symm_apply]
    rw [Prod.ext_iff] at h ⊢
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    simp [h1, h2]

/-- The vertices of a relabelled gluing are those of the gluing. -/
def vertexEquiv (e : β ≃ α) (π : β → Perm (Fin 3)) : (L.relabel e π).Vertex ≃ L.Vertex :=
  Quot.congr (oldCorner e π) (L.cornerGlued_relabel e π)

/-- The vertex at a relabelled corner. -/
theorem vertexEquiv_vertexAt (e : β ≃ α) (π : β → Perm (Fin 3)) (c : β × Fin 3) :
    L.vertexEquiv e π ((L.relabel e π).vertexAt c) = L.vertexAt (e c.1, π c.1 c.2) :=
  rfl

/-- Relabelling keeps the degrees. -/
theorem degree_relabel (e : β ≃ α) (π : β → Perm (Fin 3)) (v : (L.relabel e π).Vertex) :
    (L.relabel e π).degree v = L.degree (L.vertexEquiv e π v) :=
  Nat.card_congr ((oldCorner e π).subtypeEquiv fun _ => ((L.vertexEquiv e π).apply_eq_iff_eq).symm)

variable {L} in
/-- Relabelling keeps loop-free vertices. -/
theorem IsLoopFree.relabel {v : L.Vertex} (h : L.IsLoopFree v) (e : β ≃ α)
    (π : β → Perm (Fin 3)) :
    (L.relabel e π).IsLoopFree ((L.vertexEquiv e π).symm v) := by
  intro t b b' hb hb'
  rw [Equiv.eq_symm_apply] at hb hb'
  exact (π t).injective (h _ _ _ hb hb')

variable {L} in
/-- Relabelling keeps spheres. -/
theorem IsSphere.relabel (h : L.IsSphere) (e : β ≃ α) (π : β → Perm (Fin 3)) :
    (L.relabel e π).IsSphere where
  connected t t' := by
    have key : ∀ {x y : α}, L.Adjacent x y → (L.relabel e π).Adjacent (e.symm x) (e.symm y) := by
      rintro x y ⟨a, rfl⟩
      exact ⟨(π (e.symm x))⁻¹ a, by simp [ClosedTriangleGluing.relabel]⟩
    simpa [Function.onFun] using Relation.ReflTransGen.lift e.symm (fun _ _ hxy => key hxy) _ _
      (h.connected (e t) (e t'))
  euler := by rw [Nat.card_congr (L.vertexEquiv e π), Nat.card_congr e, h.euler]

/-- A marked side with one of its two ends: the side and the corner at that end. -/
abbrev Mark (α : Type) : Type := (α × Fin 3) × Fin 3

/-- The mark names an end of its side. -/
def Mark.Valid (m : Mark α) : Prop :=
  m.2 ≠ m.1.2

/-- The same end of the same edge, seen from the other side. -/
def flipSide (m : Mark α) : Mark α :=
  (L.partner m.1, L.map m.1 m.2)

/-- The mark of a relabelled gluing that a mark is. -/
def newMark (e : β ≃ α) (π : β → Perm (Fin 3)) (m : Mark α) : Mark β :=
  ((e.symm m.1.1, (π (e.symm m.1.1))⁻¹ m.1.2), (π (e.symm m.1.1))⁻¹ m.2)

end ClosedTriangleGluing
