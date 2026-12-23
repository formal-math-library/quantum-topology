/-
The darts of an oriented triangulated 3-manifold.
-/
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.TuraevViro.CellMoves.Darts
import Mathlib.Data.Sym.Sym2

/-!
# The darts of a triangulation

An oriented triangulated 3-manifold is given by the positive orders `P a b c d` of the vertices of
its tetrahedra.  When it has a boundary, there is one more vertex `p`, the apex of a cone over it.
The dart `(a, b, c)` runs from `a` to `b` on the triangle `abc`, seen from the tetrahedron `abcd`
with `P a b c d`.

## Main definitions

* `TuraevViro.IsPositiveOrder`: the positive orders of a closed triangulation.
* `TuraevViro.OrderedTriangle`: the triangles without the apex, with an order of their vertices.
* `TuraevViro.IsPositiveOrder.darts`: they are the darts of a complex of 3-cells, and those outside
  belong to the triangles that make a tetrahedron with the apex.
-/

open Function Equiv CombinatorialMapB

namespace TuraevViro

variable {V : Type}

/-- The positive orders `P a b c d` of the tetrahedra of a closed oriented complex, in which the
links of the edges are circles. -/
structure IsPositiveOrder (P : V → V → V → V → Prop) : Prop where
  ne : ∀ {a b c d}, P a b c d → a ≠ b
  flip : ∀ {a b c d}, P a b c d → P b a d c
  step : ∀ {a b c d}, P a b c d → P b c a d
  eq : ∀ {a b c d d'}, P a b c d → P a b c d' → d = d'
  exists_glue : ∀ {a b c d}, P a b c d → ∃ d', d' ≠ d ∧ P b a c d'
  /-- The link of an edge is connected. -/
  connected : ∀ {a b} (S : Set V), (∀ c d, P a b c d → (c ∈ S ↔ d ∈ S)) →
    ∀ {c d c' d'}, P a b c d → P a b c' d' → c ∈ S → c' ∈ S

/-- Around the edge from `a` to `b` the triangle `abc` is followed by the triangle `abd`, when the
simplices with the vertex `p` are left out. -/
def Follows (P : V → V → V → V → Prop) (p a b c d : V) : Prop :=
  P a b c d ∧ d ≠ p ∨ P a b c p ∧ P a b p d

/-- The triangles without the vertex `p`, with an order of their vertices. -/
abbrev OrderedTriangle (P : V → V → V → V → Prop) (p : V) : Type :=
  {t : V × V × V // t.1 ≠ p ∧ t.2.1 ≠ p ∧ t.2.2 ≠ p ∧ ∃ d, P t.1 t.2.1 t.2.2 d}

namespace IsPositiveOrder

variable {P : V → V → V → V → Prop} (h : IsPositiveOrder P) {p a b c d d' : V}
include h

theorem flip_iff : P a b c d ↔ P b a d c := ⟨h.flip, h.flip⟩

theorem step_iff : P a b c d ↔ P b c a d := ⟨h.step, fun hP => h.step (h.step hP)⟩

/-- The last three vertices may be turned. -/
theorem turn_iff : P a b c d ↔ P a c d b := by
  rw [h.flip_iff, h.step_iff, h.flip_iff, h.step_iff]

/-- An odd order of a tetrahedron is not positive. -/
theorem not_swap (hP : P a b c d) : ¬ P b a c d := fun hP' =>
  have ⟨_, he, hP''⟩ := h.exists_glue hP
  he (h.eq hP'' hP')

theorem nodup (hP : P a b c d) : [a, b, c, d].Nodup := by
  have h₁ := h.ne hP
  have h₂ := h.ne (h.step hP)
  have h₃ := h.ne (h.step (h.step hP))
  have h₄ := h.ne (h.step (h.step (h.flip hP)))
  have h₅ := h.ne (h.step (h.flip hP))
  have h₆ := h.ne (h.flip (h.step (h.step hP)))
  have h₇ := h.ne (h.step (h.flip (h.step (h.step hP))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  grind

theorem ne₂₃ (hP : P a b c d) : b ≠ c := h.ne (h.step hP)

theorem ne₃₄ (hP : P a b c d) : c ≠ d :=
  (h.ne₂₃ (h.flip (h.step (h.step (h.flip hP))))).symm

theorem follows_eq (hd : Follows P p a b c d) (hd' : Follows P p a b c d') : d = d' := by
  rcases hd with ⟨hd, hp⟩ | ⟨hp, hd⟩ <;> rcases hd' with ⟨hd', hp'⟩ | ⟨hp', hd'⟩
  exacts [h.eq hd hd', absurd (h.eq hd hp') hp, absurd (h.eq hd' hp) hp', h.eq hd hd']

theorem follows_symm (hc : c ≠ p) (hd : Follows P p a b c d) : Follows P p b a d c := by
  rcases hd with ⟨hd, hp⟩ | ⟨hp, hd⟩
  exacts [.inl ⟨h.flip hd, hc⟩, .inr ⟨h.flip hd, h.flip hp⟩]

theorem exists_follows (t : OrderedTriangle P p) : ∃ d, Follows P p t.1.1 t.1.2.1 t.1.2.2 d := by
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ := t
  by_cases hp : d = p
  · obtain ⟨e, -, he⟩ := h.exists_glue (h.flip (hp ▸ hd))
    exact ⟨e, .inr ⟨hp ▸ hd, he⟩⟩
  · exact ⟨d, .inl ⟨hd, hp⟩⟩

theorem mem_of_follows (ha : a ≠ p) (hb : b ≠ p) (hd : Follows P p a b c d) :
    b ≠ p ∧ a ≠ p ∧ d ≠ p ∧ ∃ c, P b a d c := by
  refine ⟨hb, ha, ?_⟩
  rcases hd with ⟨hd, hp⟩ | ⟨-, hd⟩
  exacts [⟨hp, _, h.flip hd⟩, ⟨(h.ne₃₄ hd).symm, _, h.flip hd⟩]

/-- The triangle that follows around the first edge, seen from the same side. -/
noncomputable def flipTriangle (t : OrderedTriangle P p) : OrderedTriangle P p :=
  ⟨(t.1.2.1, t.1.1, (h.exists_follows t).choose),
    h.mem_of_follows t.2.1 t.2.2.1 (h.exists_follows t).choose_spec⟩

theorem flipTriangle_eq {t t' : OrderedTriangle P p} (h₁ : t'.1.1 = t.1.2.1) (h₂ : t'.1.2.1 = t.1.1)
    (hd : Follows P p t.1.1 t.1.2.1 t.1.2.2 t'.1.2.2) : h.flipTriangle t = t' :=
  Subtype.ext (Prod.ext h₁.symm (Prod.ext h₂.symm
    (h.follows_eq (h.exists_follows t).choose_spec hd)))

theorem follows_flipTriangle (t : OrderedTriangle P p) :
    Follows P p t.1.1 t.1.2.1 t.1.2.2 (h.flipTriangle t).1.2.2 :=
  (h.exists_follows t).choose_spec

theorem flipTriangle_flipTriangle (t : OrderedTriangle P p) :
    h.flipTriangle (h.flipTriangle t) = t :=
  h.flipTriangle_eq rfl rfl (h.follows_symm t.2.2.2.1 (h.follows_flipTriangle t))

/-- The darts of a triangulation. -/
noncomputable def darts (p : V) : DartComplex (OrderedTriangle P p) where
  flip := Involutive.toPerm h.flipTriangle h.flipTriangle_flipTriangle
  step :=
    { toFun := fun t => ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2.2.1, t.2.2.2.1, t.2.1,
        t.2.2.2.2.imp fun _ => h.step⟩
      invFun := fun t => ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2.2.2.1, t.2.1, t.2.2.1,
        t.2.2.2.2.imp fun _ hd => h.step (h.step hd)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  glue := Involutive.toPerm (fun t => ⟨(t.1.2.1, t.1.1, t.1.2.2), t.2.2.1, t.2.1, t.2.2.2.1,
      t.2.2.2.2.elim fun _ hd => (h.exists_glue hd).imp fun _ => And.right⟩) fun _ => rfl
  outer := {t | P t.1.1 t.1.2.1 t.1.2.2 p}
  flip_flip := h.flipTriangle_flipTriangle
  flip_ne t e := t.2.2.2.2.elim fun _ hd => h.ne hd (congrArg (·.1.2.1) e)
  glue_glue _ := rfl
  glue_ne t e := t.2.2.2.2.elim fun _ hd => h.ne hd (congrArg (·.1.2.1) e)
  step_glue_step _ := rfl
  step_glue_ne t e := t.2.2.2.2.elim fun _ hd => h.ne₂₃ hd (congrArg (·.1.2.2) e)
  flip_mem_iff t := by
    rcases h.follows_flipTriangle t with ⟨hd, hp⟩ | ⟨hp, hd⟩
    · exact iff_of_false (fun e => t.2.2.2.1 (h.eq (h.flip hd) e)) fun e => hp (h.eq hd e)
    · exact iff_of_true (h.flip hd) hp
  step_mem_iff t := ⟨fun ht => h.step (h.step ht), h.step⟩
  glue_notMem t ht ht' := by
    obtain ⟨e, he, hP⟩ := h.exists_glue ht
    exact he (h.eq hP ht')

theorem val_flip_darts {t : OrderedTriangle P p} (hd : Follows P p t.1.1 t.1.2.1 t.1.2.2 d) :
    ((h.darts p).flip t).1 = (t.1.2.1, t.1.1, d) :=
  congrArg (fun d => (t.1.2.1, t.1.1, d)) (h.follows_eq (h.follows_flipTriangle t) hd)

theorem fst_eq_of_vertex_eq {t t' : OrderedTriangle P p}
    (e : (h.darts p).vertex t = (h.darts p).vertex t') : t.1.1 = t'.1.1 :=
  DartComplex.apply_eq_of_vertex_eq (φ := fun t : OrderedTriangle P p => t.1.1) (fun _ => rfl)
    (fun _ => rfl) e

theorem mk_eq_of_edge_eq {t t' : OrderedTriangle P p}
    (e : (h.darts p).edge t = (h.darts p).edge t') : s(t.1.1, t.1.2.1) = s(t'.1.1, t'.1.2.1) :=
  DartComplex.apply_eq_of_edge_eq (φ := fun t : OrderedTriangle P p => s(t.1.1, t.1.2.1))
    (fun _ => Sym2.eq_swap) (fun _ => Sym2.eq_swap) e

theorem eq_or_eq_of_sameCycle {t t' : OrderedTriangle P p} (e : (h.darts p).step.SameCycle t t') :
    t'.1 = t.1 ∨ t'.1 = (t.1.2.1, t.1.2.2, t.1.1) ∨ t'.1 = (t.1.2.2, t.1.1, t.1.2.1) := by
  refine (eq_of_sameCycle (o := fun t' : OrderedTriangle P p => t'.1 = t.1 ∨
    t'.1 = (t.1.2.1, t.1.2.2, t.1.1) ∨ t'.1 = (t.1.2.2, t.1.1, t.1.2.1)) (fun t' => propext ?_)
    e).mp (.inl rfl)
  obtain ⟨⟨a, b, c⟩, ht⟩ := t
  obtain ⟨⟨a', b', c'⟩, ht'⟩ := t'
  change (b', c', a') = _ ∨ (b', c', a') = _ ∨ (b', c', a') = _ ↔ _
  simp only [Prod.mk.injEq]
  tauto

/-- The vertices of a triangle are different. -/
theorem injOn_vertex (t : OrderedTriangle P p) :
    Set.InjOn (h.darts p).vertex {t' | (h.darts p).step.SameCycle t t'} := by
  intro x hx y hy e
  have e' := h.fst_eq_of_vertex_eq e
  obtain ⟨d, hd⟩ := t.2.2.2.2
  have h₁ := h.ne hd
  have h₂ := h.ne₂₃ hd
  have h₃ := h.ne₂₃ (h.step hd)
  rcases h.eq_or_eq_of_sameCycle hx with hx | hx | hx <;>
    rcases h.eq_or_eq_of_sameCycle hy with hy | hy | hy <;> rw [hx, hy] at e' <;>
    first | exact Subtype.ext (hx.trans hy.symm) | exact absurd e' ‹_› | exact absurd e'.symm ‹_›

/-- The edges of a triangle are different. -/
theorem injOn_edge (t : OrderedTriangle P p) :
    Set.InjOn (h.darts p).edge {t' | (h.darts p).step.SameCycle t t'} := by
  intro x hx y hy e
  have e' := h.mk_eq_of_edge_eq e
  obtain ⟨d, hd⟩ := t.2.2.2.2
  have h₁ := h.ne hd
  have h₂ := h.ne₂₃ hd
  have h₃ := h.ne₂₃ (h.step hd)
  rcases h.eq_or_eq_of_sameCycle hx with hx | hx | hx <;>
    rcases h.eq_or_eq_of_sameCycle hy with hy | hy | hy <;> rw [hx, hy] at e' <;>
    first | exact Subtype.ext (hx.trans hy.symm) | (simp only [Sym2.eq_iff] at e'; grind)

/-- The triangles of one tetrahedron have the same four vertices. -/
theorem iff_of_cell_eq {t t' : OrderedTriangle P p} (e : (h.darts p).cell t = (h.darts p).cell t')
    (z : V) : ¬ P t.1.1 t.1.2.1 t.1.2.2 p ∧ (z = t.1.1 ∨ z = t.1.2.1 ∨ z = t.1.2.2 ∨
      P t.1.1 t.1.2.1 t.1.2.2 z) ↔ ¬ P t'.1.1 t'.1.2.1 t'.1.2.2 p ∧ (z = t'.1.1 ∨ z = t'.1.2.1 ∨
      z = t'.1.2.2 ∨ P t'.1.1 t'.1.2.1 t'.1.2.2 z) := by
  refine iff_of_eq (DartComplex.apply_eq_of_cell_eq (φ := fun t : OrderedTriangle P p =>
    ¬ P t.1.1 t.1.2.1 t.1.2.2 p ∧ (z = t.1.1 ∨ z = t.1.2.1 ∨ z = t.1.2.2 ∨
      P t.1.1 t.1.2.1 t.1.2.2 z)) (fun t => propext ?_) (fun t => propext ?_) e)
  · refine (and_congr_left' (not_congr ((h.darts p).flip_mem_iff t))).trans
      (and_congr_right fun hp => ?_)
    rcases h.follows_flipTriangle t with ⟨hd, -⟩ | ⟨hd, -⟩
    · have h₁ : P t.1.1 t.1.2.1 t.1.2.2 z ↔ z = (h.flipTriangle t).1.2.2 :=
        ⟨fun hz => h.eq hz hd, fun hz => hz ▸ hd⟩
      have h₂ : P t.1.2.1 t.1.1 (h.flipTriangle t).1.2.2 z ↔ z = t.1.2.2 :=
        ⟨fun hz => h.eq hz (h.flip hd), fun hz => hz ▸ h.flip hd⟩
      change z = t.1.2.1 ∨ z = t.1.1 ∨ z = (h.flipTriangle t).1.2.2 ∨
        P t.1.2.1 t.1.1 (h.flipTriangle t).1.2.2 z ↔ _
      rw [h₁, h₂]
      tauto
    · exact absurd hd hp
  · have h₁ : P t.1.2.1 t.1.2.2 t.1.1 z ↔ P t.1.1 t.1.2.1 t.1.2.2 z :=
      ⟨fun ht => h.step (h.step ht), h.step⟩
    refine and_congr (not_congr ((h.darts p).step_mem_iff t)) ?_
    change z = t.1.2.1 ∨ z = t.1.2.2 ∨ z = t.1.1 ∨ P t.1.2.1 t.1.2.2 t.1.1 z ↔ _
    rw [h₁]
    tauto

/-- A triangle of a tetrahedron lies on it once. -/
theorem sameCycle_of_cell_eq {t t' : OrderedTriangle P p} (hd : P t.1.1 t.1.2.1 t.1.2.2 d)
    (hdp : d ≠ p) (hd' : d ∉ [t'.1.1, t'.1.2.1, t'.1.2.2])
    (e : (h.darts p).cell t = (h.darts p).cell t') : (h.darts p).step.SameCycle t t' := by
  have he := h.iff_of_cell_eq e
  have hp : ¬ P t.1.1 t.1.2.1 t.1.2.2 p := fun hp => hdp (h.eq hd hp)
  have hn := h.nodup hd
  have h₀ := (he d).1 ⟨hp, .inr (.inr (.inr hd))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd'
  have h₁ : P t'.1.1 t'.1.2.1 t'.1.2.2 d := by tauto
  have h₂ {z : V} (hz : z ∈ [t.1.1, t.1.2.1, t.1.2.2]) : z ∈ [t'.1.1, t'.1.2.1, t'.1.2.2] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hn hz ⊢
    have h₃ := ((he z).1 ⟨hp, by tauto⟩).2
    have h₄ (hP : P t'.1.1 t'.1.2.1 t'.1.2.2 z) := h.eq hP h₁
    grind
  have h₃ := h₂ (z := t.1.1) (by simp)
  have h₄ := h₂ (z := t.1.2.1) (by simp)
  have h₅ := h₂ (z := t.1.2.2) (by simp)
  have h₆ := h.not_swap hd
  have h₇ := h.not_swap (h.step hd)
  have h₈ := h.not_swap (h.step (h.step hd))
  obtain ⟨⟨a, b, c⟩, ht⟩ := t
  obtain ⟨⟨a', b', c'⟩, ht'⟩ := t'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at *
  have h₉ : (a', b', c') = (a, b, c) ∨ (a', b', c') = (b, c, a) ∨ (a', b', c') = (c, a, b) := by
    simp only [Prod.mk.injEq]
    grind
  rcases h₉ with h₉ | h₉ | h₉ <;> cases h₉
  · exact .refl _ _
  · exact Perm.sameCycle_apply_right.2 (.refl _ _)
  · exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (.refl _ _))

theorem edge_eq_of_eq {t t' : OrderedTriangle P p} (h₁ : t'.1.1 = t.1.1)
    (h₂ : t'.1.2.1 = t.1.2.1) : (h.darts p).edge t' = (h.darts p).edge t := by
  obtain ⟨⟨a, b, c⟩, ha, hb, hc, d, hd⟩ := t
  obtain ⟨⟨a', b', c'⟩, ha', hb', hc', d', hd'⟩ := t'
  obtain rfl : a' = a := h₁
  obtain rfl : b' = b := h₂
  -- the third vertices of the triangles that belong to the edge of the first triangle
  let E (x : V) : Prop := ∃ t : OrderedTriangle P p, t.1 = (a', b', x) ∧
    (h.darts p).edge t = (h.darts p).edge ⟨(a', b', c), ha, hb, hc, d, hd⟩
  have key {x y : V} (hx : x ≠ p) (hxy : Follows P p a' b' x y) : E x ↔ E y := by
    constructor
    · rintro ⟨t, ht, e⟩
      refine ⟨(h.darts p).glue ((h.darts p).flip t), ?_, ?_⟩
      · change (((h.darts p).flip t).1.2.1, ((h.darts p).flip t).1.1, _) = _
        rw [h.val_flip_darts (t := t) (d := y) (ht ▸ hxy), ht]
      · rw [(h.darts p).edge_glue, (h.darts p).edge_flip, e]
    · rintro ⟨t, ht, e⟩
      have hg : ((h.darts p).glue t).1 = (b', a', y) :=
        congrArg (fun t : V × V × V => (t.2.1, t.1, t.2.2)) ht
      refine ⟨(h.darts p).flip ((h.darts p).glue t), ?_, ?_⟩
      · rw [h.val_flip_darts (t := (h.darts p).glue t) (d := x) (hg ▸ h.follows_symm hx hxy), hg]
      · rw [(h.darts p).edge_flip, (h.darts p).edge_glue, e]
  have hE : ¬ E p := fun ⟨t, ht, _⟩ => t.2.2.2.1 (congrArg (·.2.2) ht)
  have := h.connected {x | E x ∨ x = p ∧ ∃ y, P a' b' y p ∧ E y} (fun x y hP => ?_) hd hd'
    (.inl ⟨_, rfl, rfl⟩)
  · obtain ⟨t, ht, e⟩ := this.resolve_right fun hp => hc' hp.1
    exact (congrArg _ (Subtype.ext ht.symm)).trans e
  · change E x ∨ _ ↔ E y ∨ _
    by_cases hx : x = p
    · subst hx
      have hy := (h.ne₃₄ hP).symm
      simp only [hE, hy, false_or, true_and, false_and, or_false]
      constructor
      · rintro ⟨z, hz, hz'⟩
        exact (key (h.ne₃₄ hz) (.inr ⟨hz, hP⟩)).1 hz'
      · intro hy'
        obtain ⟨z, -, hz⟩ := h.exists_glue hP
        exact ⟨z, h.flip hz, (key (h.ne₃₄ (h.flip hz)) (.inr ⟨h.flip hz, hP⟩)).2 hy'⟩
    · simp only [hx, false_and, or_false]
      by_cases hy : y = p
      · subst hy
        simp only [hE, false_or, true_and]
        refine ⟨fun hx' => ⟨x, hP, hx'⟩, ?_⟩
        rintro ⟨z, hz, hz'⟩
        rwa [h.eq (h.flip hP) (h.flip hz)]
      · simp only [hy, false_and, or_false]
        exact key hx (.inl ⟨hP, hy⟩)

/-- An edge is determined by its ends. -/
theorem edge_eq_iff {t t' : OrderedTriangle P p} : (h.darts p).edge t = (h.darts p).edge t' ↔
    s(t.1.1, t.1.2.1) = s(t'.1.1, t'.1.2.1) := by
  refine ⟨h.mk_eq_of_edge_eq, fun e => ?_⟩
  rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.edge_eq_of_eq h₁ h₂
  · rw [← (h.darts p).edge_glue t']
    exact h.edge_eq_of_eq h₁ h₂

end IsPositiveOrder

end TuraevViro
