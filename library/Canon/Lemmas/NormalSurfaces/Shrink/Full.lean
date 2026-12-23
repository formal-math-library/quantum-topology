/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Edges
import Mathlib.Topology.LocallyConstant.Basic

/-!
# When the closure of a connected state fills everything but the corner zones

The closure of a connected state is connected.  So if every component of the closure on the
boundary of a tetrahedron either stays at one corner or is the middle one, and the state itself
has a point of a component that stays at no corner, the closure is the middle component of every
tetrahedron: the other side is left with the zones at some of the corners.

## Main definitions

* `NormalSurfaces.State.Linked`, `NormalSurfaces.State.IsConnected`: connectedness in the gluing.
* `NormalSurfaces.State.IsCentral`: a point whose component stays at no corner.
* `NormalSurfaces.State.IsLinkLike`: only corner components and middle ones.
* `NormalSurfaces.State.IsFull`: one component in each tetrahedron, on all six edges.

## Main results

* `NormalSurfaces.State.isFull_cl`: the closure of a connected state is full.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- In a connected glued space, what holds of one tetrahedron and passes across every face holds
of all. -/
theorem forall_of_connectedSpace [ConnectedSpace g.space] {P : τ → Prop} {t₀ : τ} (h₀ : P t₀)
    (h : ∀ t a, P t → P (g.partner (t, a)).1) (t : τ) : P t := by
  classical
  let f : g.space → Bool := Quot.lift (fun p => decide (P p.1)) fun p q ⟨a, _, hq, _⟩ => by
    refine decide_eq_decide.2 ⟨fun hp => hq ▸ h p.1 a hp, fun hp => ?_⟩
    have h' := h (g.partner (p.1, a)).1 (g.partner (p.1, a)).2 (hq.symm ▸ hp)
    rwa [g.partner_partner] at h'
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_continuous _).2 (continuous_quot_lift _ ?_)
    exact continuous_sigma fun t => (continuous_const : Continuous fun _ => decide (P t))
  have : decide (P t) = decide (P t₀) := hf.apply_eq_of_preconnectedSpace (g.vertex t 0)
      (g.vertex t₀ 0)
  exact (decide_eq_decide.1 this).2 h₀

namespace State

variable (Q : State g N)

/-- Two coloured points are linked when joined in the tetrahedra and through the gluing. -/
def Linked (x y : τ × Point N) : Prop :=
  Relation.EqvGen (fun u w : τ × Point N => u.1 = w.1 ∧ Q.Conn u.1 u.2 w.2 ∨ PointGlued g u w) x y

/-- All coloured points are linked. -/
def IsConnected : Prop :=
  ∀ x y : τ × Point N, x.2 ∈ Q.pts x.1 → y.2 ∈ Q.pts y.1 → Q.Linked x y

/-- A coloured point is central when its component on the boundary of the tetrahedron stays at
no corner. -/
def IsCentral (t : τ) (p : Point N) : Prop :=
  p ∈ Q.pts t ∧ ∀ a, ∃ q, Q.Conn t p q ∧ q.1 a = 0

/-- Only corner components and middle ones: central points of a tetrahedron are joined, lie
on every edge, and make one region on each face. -/
def IsLinkLike : Prop :=
  ∀ t, (∃ p, Q.IsCentral t p) →
    (∀ a b, a ≠ b → ∃ p, Q.IsCentral t p ∧ ∀ c, c ≠ a → c ≠ b → p.1 c = 0) ∧
      (∀ p q, Q.IsCentral t p → Q.IsCentral t q → Q.Conn t p q) ∧
      ∀ a p q, p.OnFace a → q.OnFace a → Q.IsCentral t p → Q.IsCentral t q →
        Q.rel (t, a) p q

/-- One component in each tetrahedron, on all six edges, in a closed state: what is left on the
other side are zones at some of the corners. -/
def IsFull : Prop :=
  Q.IsClosed ∧ ∀ t, (∀ p q, p ∈ Q.pts t → q ∈ Q.pts t → Q.Conn t p q) ∧
    ∀ a b, a ≠ b → ∃ p ∈ Q.pts t, ∀ c, c ≠ a → c ≠ b → p.1 c = 0

/-- Being central depends on the component only. -/
theorem IsCentral.of_conn {Q : State g N} {t : τ} {p q : Point N} (hp : Q.IsCentral t p)
    (h : Q.Conn t p q) : Q.IsCentral t q :=
  ⟨h.2.1, fun a => let ⟨r, hr, hr0⟩ := hp.2 a; ⟨r, h.symm.trans hr, hr0⟩⟩

/-- Centrality persists in a larger state. -/
theorem IsCentral.mono {Q Q' : State g N} (hle : Q ≤ Q') {t : τ} {p : Point N}
    (hp : Q.IsCentral t p) : Q'.IsCentral t p :=
  ⟨hle.1 t hp.1, fun a => let ⟨r, hr, hr0⟩ := hp.2 a; ⟨r, hr.mono hle, hr0⟩⟩

/-- In a link-like state central points go to central points across a face. -/
theorem IsLinkLike.isCentral_map {Q : State g N} (hQ : Q.IsLinkLike) {f : τ × Fin 4}
    {p : Point N} (hpf : p.OnFace f.2) (hp : Q.IsCentral f.1 p) :
    Q.IsCentral (g.partner f).1 (p.map (g.vertexMap f)) := by
  obtain ⟨hedge, -, hface⟩ := hQ f.1 ⟨p, hp⟩
  refine ⟨(Q.mem_map f p hpf).1 hp.1, fun a' => ?_⟩
  let a := (g.vertexMap f).symm a'
  obtain ⟨x, y, hxy, hxf, hxa, hyf, hya⟩ :=
    (by decide : ∀ f a : Fin 4, ∃ x y, x ≠ y ∧ x ≠ f ∧ x ≠ a ∧ y ≠ f ∧ y ≠ a) f.2 a
  obtain ⟨q, hq, hz⟩ := hedge x y hxy
  have hqf : q.OnFace f.2 := hz _ hxf.symm hyf.symm
  refine ⟨q.map (g.vertexMap f), ?_, hz _ hxa.symm hya.symm⟩
  exact Q.conn_of_rel (t := (g.partner f).1) (a := (g.partner f).2)
    (Q.rel_map f p q (hface f.2 p q hpf hqf hp hq))

/-- **The closure of a connected state is full** when it has only corner components and middle
ones and the state has a central point. -/
theorem isFull_cl [ConnectedSpace g.space] (hconn : Q.IsConnected) (hlink : Q.cl.IsLinkLike)
    {t₀ : τ} {p₀ : Point N} (hp₀ : Q.IsCentral t₀ p₀) : Q.cl.IsFull := by
  have hback : ∀ (f : τ × Fin 4) (p : Point N), p.OnFace f.2 →
      Q.cl.IsCentral (g.partner f).1 (p.map (g.vertexMap f)) → Q.cl.IsCentral f.1 p := by
    intro f p hp hc
    have := hlink.isCentral_map (f := g.partner f)
      (g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp) hc
    simpa [g.partner_partner, g.vertexMap_partner] using this
  have hP : IsGlueInvariant g fun t => {p | ¬ Q.cl.IsCentral t p} := fun f p hp =>
    not_congr ⟨hlink.isCentral_map hp, hback f p hp⟩
  have hclosed : (Q.cl.restrict _ hP).IsClosed := by
    intro t p q r hpr hb
    have h := hpr.mono (Q.cl.restrict_le hP)
    exact ⟨Q.isClosed_cl t p q r h hb, not_not.2
      ((not_not.1 hpr.1.2).of_conn (Q.isClosed_cl.conn_of_between h hb))⟩
  have key : ∀ x y, Q.Linked x y →
      (Q.cl.IsCentral x.1 x.2 ↔ Q.cl.IsCentral y.1 y.2) := by
    intro x y h
    induction h with
    | rel u w huw =>
      rcases huw with ⟨he, hc⟩ | ⟨a, ha, rfl⟩
      · rw [← he]
        exact ⟨fun h => h.of_conn (hc.mono Q.le_cl), fun h => h.of_conn (hc.mono Q.le_cl).symm⟩
      · exact ⟨fun h => hlink.isCentral_map (f := (u.1, a)) ha h, hback (u.1, a) u.2 ha⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hle : Q.cl ≤ Q.cl.restrict _ hP :=
    cl_le hclosed ((le_restrict_iff _ hP).2 ⟨Q.le_cl, fun t => Set.disjoint_left.2 fun p hp =>
      not_not.2 ((key (t₀, p₀) (t, p) (hconn _ _ hp₀.1 hp)).1 (hp₀.mono Q.le_cl))⟩)
  have hall : ∀ t p, p ∈ Q.cl.pts t → Q.cl.IsCentral t p := fun t p hp => not_not.1 (hle.1 t hp).2
  have hex : ∀ t, ∃ p, Q.cl.IsCentral t p := by
    refine forall_of_connectedSpace (g := g) (t₀ := t₀) ⟨p₀, hp₀.mono Q.le_cl⟩ ?_
    rintro t a ⟨p, hp⟩
    obtain ⟨x, y, hxy, hxa, hya⟩ :=
      (by decide : ∀ a : Fin 4, ∃ x y, x ≠ y ∧ x ≠ a ∧ y ≠ a) a
    obtain ⟨q, hq, hz⟩ := (hlink t ⟨p, hp⟩).1 x y hxy
    have hqa : q.OnFace a := hz a hxa.symm hya.symm
    exact ⟨_, hlink.isCentral_map (f := (t, a)) hqa hq⟩
  refine ⟨Q.isClosed_cl, fun t => ⟨fun p q hp hq => ?_, fun a b hab => ?_⟩⟩
  · exact (hlink t (hex t)).2.1 p q (hall t p hp) (hall t q hq)
  · obtain ⟨p, hp, h⟩ := (hlink t (hex t)).1 a b hab
    exact ⟨p, hp.1, h⟩

end State

end NormalSurfaces
