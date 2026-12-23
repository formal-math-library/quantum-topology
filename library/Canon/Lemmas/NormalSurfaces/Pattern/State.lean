/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Points
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Order.CompleteLattice.Basic

/-!
# States on a gluing of tetrahedra

A state of order `N` colours the points of order `N` on the edges of a gluing, corners included,
and divides the coloured points on the rim of each face into regions: classes of an equivalence
that relates neighbours and in which no two chords cross.  It stands for a region of the glued
space in general position to the triangulation, without the circles that lie in single faces.

* `NormalSurfaces.State`: the states, a complete lattice under inclusion and refinement.
* `NormalSurfaces.State.dual`: the other side; it is an involution that reverses the order.
* `NormalSurfaces.State.Conn`: two coloured points of a tetrahedron are joined on its boundary.
* `NormalSurfaces.State.IsClosed`, `NormalSurfaces.State.IsOpen`: no component on the boundary of
  a tetrahedron, on the coloured or on the other side, has a gap on an edge.
* `NormalSurfaces.State.cl`, `NormalSurfaces.State.int`: the least closed state above a state and
  the greatest open state below it.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A state: a colouring of the points on the edges with a division of the coloured points of
each face into regions. -/
@[ext]
structure State (g : TetrahedralGluing τ) (N : ℕ) where
  /-- The coloured points of each tetrahedron. -/
  pts : τ → Set (Point N)
  /-- Two coloured points of a face lie in one region. -/
  rel : τ × Fin 4 → Point N → Point N → Prop
  /-- Glued points have the same colour. -/
  mem_map : ∀ (f : τ × Fin 4) (p : Point N), p.OnFace f.2 →
    (p ∈ pts f.1 ↔ p.map (g.vertexMap f) ∈ pts (g.partner f).1)
  /-- The two sides of a face have the same regions. -/
  rel_map : ∀ f p q, rel f p q →
    rel (g.partner f) (p.map (g.vertexMap f)) (q.map (g.vertexMap f))
  /-- Regions consist of coloured points of their face. -/
  rel_mem : ∀ f p q, rel f p q → p.OnFace f.2 ∧ p ∈ pts f.1
  /-- Each coloured point of a face lies in a region. -/
  rel_refl : ∀ f p, p.OnFace f.2 → p ∈ pts f.1 → rel f p p
  /-- Lying in one region is symmetric. -/
  rel_symm : ∀ f p q, rel f p q → rel f q p
  /-- Lying in one region is transitive. -/
  rel_trans : ∀ f p q r, rel f p q → rel f q r → rel f p r
  /-- Coloured neighbours lie in one region. -/
  rel_adj : ∀ f p q, p.OnFace f.2 → q.OnFace f.2 → p.Adj q → p ∈ pts f.1 → q ∈ pts f.1 →
    rel f p q
  /-- Chords of different regions do not cross. -/
  noncrossing : ∀ f p q r s, rel f p q → rel f r s →
    ¬ SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2) → rel f p r

namespace State

variable (Q : State g N)

/-- Related points are coloured points of the face, on both sides of the relation. -/
theorem rel_mem' {f : τ × Fin 4} {p q : Point N} (h : Q.rel f p q) :
    p.OnFace f.2 ∧ q.OnFace f.2 ∧ p ∈ Q.pts f.1 ∧ q ∈ Q.pts f.1 :=
  ⟨(Q.rel_mem f p q h).1, (Q.rel_mem f q p (Q.rel_symm f p q h)).1, (Q.rel_mem f p q h).2,
    (Q.rel_mem f q p (Q.rel_symm f p q h)).2⟩

/-- The regions of one face, read on the numbers round its rim. -/
theorem isChordSystem (f : τ × Fin 4) :
    IsChordSystem (3 * (N + 1))
      (fun k => ∃ p : Point N, p.OnFace f.2 ∧ p.key f.2 = k ∧ p ∈ Q.pts f.1)
      (fun k l => ∃ p q : Point N, Q.rel f p q ∧ p.key f.2 = k ∧ q.key f.2 = l) where
  mem := by
    rintro k l ⟨p, q, h, rfl, rfl⟩
    exact ⟨Point.key_lt (Q.rel_mem f p q h).1, p, (Q.rel_mem f p q h).1, rfl,
      (Q.rel_mem f p q h).2⟩
  refl := by
    rintro k - ⟨p, hp, rfl, hY⟩
    exact ⟨p, p, Q.rel_refl f p hp hY, rfl, rfl⟩
  symm := by
    rintro k l ⟨p, q, h, hp, hq⟩
    exact ⟨q, p, Q.rel_symm f p q h, hq, hp⟩
  trans := by
    rintro k l m ⟨p, q, h, hp, hq⟩ ⟨q', r, h', hq', hr⟩
    obtain rfl := Point.key_injective (Q.rel_mem' h).2.1 (Q.rel_mem' h').1 (hq.trans hq'.symm)
    exact ⟨p, r, Q.rel_trans f p q r h h', hp, hr⟩
  succ := by
    rintro k - ⟨p, hp, rfl, hY⟩ ⟨q, hq, hk, hY'⟩
    exact ⟨p, q, Q.rel_adj f p q hp hq (Point.adj_of_key hp hq (Or.inl hk)) hY hY', rfl, hk⟩
  wrap := by
    rintro - ⟨p, hp, hk, hY⟩ ⟨q, hq, hl, hY'⟩
    exact ⟨p, q,
      Q.rel_adj f p q hp hq (Point.adj_of_key hp hq (Or.inr ⟨hk, by omega⟩)) hY hY', hk, hl⟩
  noncrossing := by
    rintro k l m n ⟨p, q, h, rfl, rfl⟩ ⟨r, s, h', rfl, rfl⟩ hc
    exact ⟨p, r, Q.noncrossing f p q r s h h' hc, rfl, rfl⟩

/-- Points of the other side of a face in the same region of that side: no chord separates
them. -/
def dualRel (f : τ × Fin 4) (r s : Point N) : Prop :=
  r.OnFace f.2 ∧ s.OnFace f.2 ∧ r ∉ Q.pts f.1 ∧ s ∉ Q.pts f.1 ∧
    ∀ p q, Q.rel f p q → SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2)

/-- A coloured and an uncoloured point of a face have different numbers. -/
theorem key_ne {f : τ × Fin 4} {p r : Point N} (hp : p.OnFace f.2) (hr : r.OnFace f.2)
    (hY : p ∈ Q.pts f.1) (hX : r ∉ Q.pts f.1) : p.key f.2 ≠ r.key f.2 :=
  fun e => hX (Point.key_injective hp hr e ▸ hY)

/-- The other side of a state. -/
def dual : State g N where
  pts t := (Q.pts t)ᶜ
  rel := Q.dualRel
  mem_map f p hp := not_congr (Q.mem_map f p hp)
  rel_map f r s := by
    rintro ⟨hr, hs, hrX, hsX, h⟩
    have hσ := g.vertexMap_self f
    refine ⟨?_, ?_, fun e => hrX ((Q.mem_map f r hr).2 e), fun e => hsX ((Q.mem_map f s hs).2 e),
      fun p q hpq => ?_⟩
    · exact hσ ▸ Point.onFace_map_iff.2 hr
    · exact hσ ▸ Point.onFace_map_iff.2 hs
    have hback := Q.rel_map (g.partner f) p q hpq
    rw [g.partner_partner, g.vertexMap_partner] at hback
    obtain ⟨hp', hq', hpY, hqY⟩ := Q.rel_mem' hback
    have key := (Point.sameSide_map_iff (σ := g.vertexMap f) hp' hq' hr hs
      (fun e => hrX (e ▸ hpY)) (fun e => hsX (e ▸ hpY)) (fun e => hrX (e ▸ hqY))
      (fun e => hsX (e ▸ hqY))).2 (h _ _ hback)
    simpa [hσ, ← Point.map_mul] using key
  rel_mem f r s h := ⟨h.1, h.2.2.1⟩
  rel_refl f r hr hX := ⟨hr, hr, hX, hX, fun p q _ => SameSide.refl _ _ _⟩
  rel_symm f r s h := ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun p q hpq => (h.2.2.2.2 p q hpq).symm⟩
  rel_trans f r s u h h' :=
    ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2.1, fun p q hpq =>
      (h.2.2.2.2 p q hpq).trans (h'.2.2.2.2 p q hpq)⟩
  rel_adj f r s hr hs hadj hrX hsX := by
    refine ⟨hr, hs, hrX, hsX, fun p q hpq => ?_⟩
    obtain ⟨hp, hq, hpY, hqY⟩ := Q.rel_mem' hpq
    have hpr := Q.key_ne hp hr hpY hrX
    have hps := Q.key_ne hp hs hpY hsX
    have hqr := Q.key_ne hq hr hqY hrX
    have hqs := Q.key_ne hq hs hqY hsX
    have hpK := Point.key_lt hp
    have hqK := Point.key_lt hq
    rcases Point.key_of_adj hr hs hadj with e | e | ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e] at hps hqs ⊢
      exact sameSide_succ hpr hqr hps hqs
    · rw [e] at hpr hqr ⊢
      exact (sameSide_succ hps hqs hpr hqr).symm
    · have := sameSide_wrap hpK hqK (by omega) (by omega) (by omega) (by omega)
      rwa [← e', Nat.add_sub_cancel, ← e] at this
    · have := sameSide_wrap hpK hqK (by omega) (by omega) (by omega) (by omega)
      rw [← e', Nat.add_sub_cancel, ← e] at this
      exact this.symm
  noncrossing f r u s v hru hsv hc := by
    refine ⟨hru.1, hsv.1, hru.2.2.1, hsv.2.2.1, fun p q hpq => ?_⟩
    exact sameSide_of_crossing hc (hru.2.2.2.2 p q hpq) (hsv.2.2.2.2 p q hpq)

/-- The coloured points of the other side. -/
@[simp]
theorem mem_dual_pts {t : τ} {p : Point N} : p ∈ Q.dual.pts t ↔ p ∉ Q.pts t :=
  Iff.rfl

/-- The regions of the other side. -/
theorem dual_rel : Q.dual.rel = Q.dualRel := rfl

/-- The other side of the other side is the state itself. -/
@[simp]
theorem dual_dual : Q.dual.dual = Q := by
  refine State.ext (funext fun t => compl_compl _) (funext fun f => funext fun p =>
    funext fun q => propext ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨hp, hq, hpX, hqX, hsep⟩ := h
    have hpY := not_not.1 hpX
    have hqY := not_not.1 hqX
    by_contra hne
    obtain ⟨k, l, hk, hl, hkX, hlX, hu, hs⟩ :=
      (Q.isChordSystem f).exists_dual_chord (Point.key_lt hp) (Point.key_lt hq)
        ⟨p, hp, rfl, hpY⟩ ⟨q, hq, rfl, hqY⟩ (by
          rintro ⟨p', q', h', hp', hq'⟩
          rw [Point.key_injective (Q.rel_mem' h').1 hp hp',
            Point.key_injective (Q.rel_mem' h').2.1 hq hq'] at h'
          exact hne h')
    obtain ⟨r, hr, rfl⟩ := Point.exists_key_eq f.2 hk
    obtain ⟨s, hs', rfl⟩ := Point.exists_key_eq f.2 hl
    exact hs (hsep r s ⟨hr, hs', fun e => hkX ⟨r, hr, rfl, e⟩, fun e => hlX ⟨s, hs', rfl, e⟩,
      fun a b hab => hu _ _ ⟨a, b, hab, rfl, rfl⟩⟩)
  · obtain ⟨hp, hq, hpY, hqY⟩ := Q.rel_mem' h
    refine ⟨hp, hq, not_not.2 hpY, not_not.2 hqY, fun r s hrs => ?_⟩
    by_contra hc
    obtain ⟨hr, hs, hrX, hsX, hsep⟩ := hrs
    have h1 := Q.key_ne hp hr hpY hrX
    have h2 := Q.key_ne hp hs hpY hsX
    have h3 := Q.key_ne hq hr hqY hrX
    have h4 := Q.key_ne hq hs hqY hsX
    have h5 := hsep p q h
    unfold SameSide at hc h5
    omega

/-- States are ordered by inclusion of the coloured points and refinement of the regions. -/
instance instPartialOrder : PartialOrder (State g N) where
  le Q Q' := (∀ t, Q.pts t ⊆ Q'.pts t) ∧ ∀ f p q, Q.rel f p q → Q'.rel f p q
  le_refl Q := ⟨fun _ => subset_rfl, fun _ _ _ => id⟩
  le_trans Q Q' Q'' h h' :=
    ⟨fun t => (h.1 t).trans (h'.1 t), fun f p q e => h'.2 f p q (h.2 f p q e)⟩
  le_antisymm Q Q' h h' := State.ext (funext fun t => (h.1 t).antisymm (h'.1 t))
    (funext fun f => funext fun p => funext fun q => propext ⟨h.2 f p q, h'.2 f p q⟩)

/-- The order, written out. -/
theorem le_iff {Q Q' : State g N} :
    Q ≤ Q' ↔ (∀ t, Q.pts t ⊆ Q'.pts t) ∧ ∀ f p q, Q.rel f p q → Q'.rel f p q :=
  Iff.rfl

/-- Passing to the other side reverses the order. -/
theorem dual_anti {Q Q' : State g N} (h : Q ≤ Q') : Q'.dual ≤ Q.dual :=
  ⟨fun t => Set.compl_subset_compl.2 (h.1 t), fun f _ _ hrs =>
    ⟨hrs.1, hrs.2.1, fun e => hrs.2.2.1 (h.1 _ e), fun e => hrs.2.2.2.1 (h.1 _ e),
      fun p q hpq => hrs.2.2.2.2 p q (h.2 f p q hpq)⟩⟩

/-- The common part of a set of states. -/
instance instInfSet : InfSet (State g N) where
  sInf 𝒮 :=
    { pts := fun t => {p | ∀ Q ∈ 𝒮, p ∈ Q.pts t}
      rel := fun f p q => p.OnFace f.2 ∧ q.OnFace f.2 ∧ ∀ Q ∈ 𝒮, Q.rel f p q
      mem_map := fun f p hp =>
        ⟨fun h Q hQ => (Q.mem_map f p hp).1 (h Q hQ), fun h Q hQ => (Q.mem_map f p hp).2 (h Q hQ)⟩
      rel_map := fun f p q h => ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 h.1,
        g.vertexMap_self f ▸ Point.onFace_map_iff.2 h.2.1,
        fun Q hQ => Q.rel_map f p q (h.2.2 Q hQ)⟩
      rel_mem := fun f p q h => ⟨h.1, fun Q hQ => (Q.rel_mem f p q (h.2.2 Q hQ)).2⟩
      rel_refl := fun f p hp h => ⟨hp, hp, fun Q hQ => Q.rel_refl f p hp (h Q hQ)⟩
      rel_symm := fun f p q h => ⟨h.2.1, h.1, fun Q hQ => Q.rel_symm f p q (h.2.2 Q hQ)⟩
      rel_trans := fun f p q r h h' =>
        ⟨h.1, h'.2.1, fun Q hQ => Q.rel_trans f p q r (h.2.2 Q hQ) (h'.2.2 Q hQ)⟩
      rel_adj := fun f p q hp hq ha h h' =>
        ⟨hp, hq, fun Q hQ => Q.rel_adj f p q hp hq ha (h Q hQ) (h' Q hQ)⟩
      noncrossing := fun f p q r s h h' hc =>
        ⟨h.1, h'.1, fun Q hQ => Q.noncrossing f p q r s (h.2.2 Q hQ) (h'.2.2 Q hQ) hc⟩ }

/-- The common part is the greatest lower bound. -/
theorem isGLB_sInf (𝒮 : Set (State g N)) : IsGLB 𝒮 (sInf 𝒮) :=
  ⟨fun Q hQ => ⟨fun _ _ hp => hp Q hQ, fun _ _ _ h => h.2.2 Q hQ⟩, fun Q h =>
    ⟨fun t _ hp _ hR => (h hR).1 t hp, fun f p q e =>
      ⟨(Q.rel_mem' e).1, (Q.rel_mem' e).2.1, fun _ hR => (h hR).2 f p q e⟩⟩⟩

/-- The states form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (State g N) :=
  completeLatticeOfInf _ isGLB_sInf

/-- Two coloured points of the tetrahedron `t` are joined through regions of its four faces. -/
def Conn (t : τ) (p q : Point N) : Prop :=
  p ∈ Q.pts t ∧ q ∈ Q.pts t ∧ Relation.EqvGen (fun x y => ∃ a, Q.rel (t, a) x y) p q

/-- Points of one region are joined. -/
theorem conn_of_rel {t : τ} {a : Fin 4} {p q : Point N} (h : Q.rel (t, a) p q) : Q.Conn t p q :=
  ⟨(Q.rel_mem' h).2.2.1, (Q.rel_mem' h).2.2.2, Relation.EqvGen.rel _ _ ⟨a, h⟩⟩

/-- A coloured point is joined to itself. -/
theorem conn_refl {t : τ} {p : Point N} (h : p ∈ Q.pts t) : Q.Conn t p p :=
  ⟨h, h, Relation.EqvGen.refl _⟩

/-- Being joined is symmetric. -/
theorem Conn.symm {Q : State g N} {t : τ} {p q : Point N} (h : Q.Conn t p q) : Q.Conn t q p :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

/-- Being joined is transitive. -/
theorem Conn.trans {Q : State g N} {t : τ} {p q r : Point N} (h : Q.Conn t p q)
    (h' : Q.Conn t q r) : Q.Conn t p r :=
  ⟨h.1, h'.2.1, Relation.EqvGen.trans _ _ _ h.2.2 h'.2.2⟩

/-- A larger state joins more. -/
theorem Conn.mono {Q Q' : State g N} (hle : Q ≤ Q') {t : τ} {p q : Point N} (h : Q.Conn t p q) :
    Q'.Conn t p q :=
  ⟨hle.1 t h.1, hle.1 t h.2.1,
    Relation.EqvGen.mono (fun _ _ ⟨a, ha⟩ => ⟨a, hle.2 _ _ _ ha⟩) p q h.2.2⟩

/-- Closed: on each edge of each tetrahedron the coloured points of one component are one
interval. -/
def IsClosed : Prop :=
  ∀ t p q r, Q.Conn t p r → Point.Between p q r → q ∈ Q.pts t

/-- Open: the other side is closed. -/
def IsOpen : Prop :=
  Q.dual.IsClosed

/-- The other side of a state is open when the state is closed, and conversely. -/
theorem isOpen_dual_iff : Q.dual.IsOpen ↔ Q.IsClosed := by
  rw [IsOpen, dual_dual]

/-- A common part of closed states is closed. -/
theorem isClosed_sInf {𝒮 : Set (State g N)} (h : ∀ R ∈ 𝒮, R.IsClosed) : (sInf 𝒮).IsClosed :=
  fun t p q r hc hb R hR => h R hR t p q r (hc.mono ((isGLB_sInf 𝒮).1 hR)) hb

/-- The least closed state above a state. -/
def cl : State g N :=
  sInf {R | R.IsClosed ∧ Q ≤ R}

/-- The greatest open state below a state. -/
def int : State g N :=
  Q.dual.cl.dual

/-- A state lies below its closure. -/
theorem le_cl : Q ≤ Q.cl :=
  (isGLB_sInf _).2 fun _ hR => hR.2

/-- The closure is closed. -/
theorem isClosed_cl : Q.cl.IsClosed :=
  isClosed_sInf fun _ hR => hR.1

/-- The closure lies below every closed state above the state. -/
theorem cl_le {Q R : State g N} (hR : R.IsClosed) (h : Q ≤ R) : Q.cl ≤ R :=
  (isGLB_sInf _).1 ⟨hR, h⟩

/-- The interior lies below the state. -/
theorem int_le : Q.int ≤ Q := by
  have := dual_anti Q.dual.le_cl
  rwa [dual_dual] at this

/-- The interior is open. -/
theorem isOpen_int : Q.int.IsOpen :=
  (isOpen_dual_iff _).2 Q.dual.isClosed_cl

/-- The interior lies above every open state below the state. -/
theorem le_int {Q R : State g N} (hR : R.IsOpen) (h : R ≤ Q) : R ≤ Q.int := by
  have := dual_anti (cl_le hR (dual_anti h))
  rwa [dual_dual] at this

end State

end NormalSurfaces
