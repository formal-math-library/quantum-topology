/-
The triangles around a vertex, and normal forms for flips and removals.
-/
import Canon.Lemmas.Topology.TriangleGluing.Flip
import Canon.Lemmas.Topology.TriangleGluing.Merge
import Mathlib.Data.Set.Card

/-!
# The star of a vertex

Sides through a loop-free vertex lead to other triangles, or the vertex has degree one; a vertex
of degree three can be removed, and two triangles with a common side can be renamed so that the
side can be flipped.
-/

open Equiv

namespace ClosedTriangleGluing

variable {α β : Type} {L : ClosedTriangleGluing α}

/-- The side is one of the two sides of the edge of `s`. -/
def OnEdge (L : ClosedTriangleGluing α) (s f : α × Fin 3) : Prop :=
  f = s ∨ f = L.partner s

/-- Lying on one edge is symmetric. -/
theorem OnEdge.symm {s f : α × Fin 3} (h : L.OnEdge s f) : L.OnEdge f s := by
  rcases h with rfl | rfl
  exacts [Or.inl rfl, Or.inr (L.partner_partner s).symm]

/-- Glued sides lie on the same edges. -/
theorem onEdge_partner {s f : α × Fin 3} : L.OnEdge s (L.partner f) ↔ L.OnEdge s f := by
  constructor <;> rintro (h | h)
  · exact Or.inr (by rw [← h, L.partner_partner])
  · exact Or.inl (by rw [← L.partner_partner f, h, L.partner_partner])
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, L.partner_partner])

/-- The vertex is an end of the side. -/
def IsEnd (L : ClosedTriangleGluing α) (v : L.Vertex) (s : α × Fin 3) : Prop :=
  ∃ b, s.2 ≠ b ∧ L.vertexAt (s.1, b) = v

/-- Glued sides have the same ends. -/
theorem isEnd_partner {v : L.Vertex} {s : α × Fin 3} : L.IsEnd v (L.partner s) ↔ L.IsEnd v s := by
  suffices h : ∀ s, L.IsEnd v s → L.IsEnd v (L.partner s) from
    ⟨fun hh => L.partner_partner s ▸ h _ hh, h s⟩
  rintro ⟨t, a⟩ ⟨b, hb, rfl⟩
  exact ⟨L.map (t, a) b, L.map_ne hb, L.vertexAt_map hb⟩

/-- A side on the edge has the same ends. -/
theorem OnEdge.isEnd_iff {v : L.Vertex} {s f : α × Fin 3} (h : L.OnEdge s f) :
    L.IsEnd v f ↔ L.IsEnd v s := by
  rcases h with rfl | rfl
  exacts [Iff.rfl, isEnd_partner]

/-- A set of triangles closed under crossing sides is everything. -/
theorem IsSphere.eq_univ_of_closed (hL : L.IsSphere) {S : Set α} {t : α} (ht : t ∈ S)
    (h : ∀ f : α × Fin 3, f.1 ∈ S → (L.partner f).1 ∈ S) : ∀ u, u ∈ S := by
  intro u
  induction hL.connected t u with
  | refl => exact ht
  | @tail x y _ hxy ih =>
    obtain ⟨a, rfl⟩ := hxy
    exact h (x, a) ih

/-- The vertices of corners identified by repeated steps are equal, and a set of corners closed
under the steps holds every corner of the vertex. -/
theorem mem_of_vertexAt_eq {P : α × Fin 3 → Prop}
    (h : ∀ c a, a ≠ c.2 → (P c ↔ P ((L.partner (c.1, a)).1, L.map (c.1, a) c.2)))
    {c d : α × Fin 3} (hcd : L.vertexAt c = L.vertexAt d) : P c ↔ P d := by
  have hwd : ∀ c d, L.CornerGlued c d → P c = P d := by
    rintro c _ ⟨a, ha, rfl⟩
    exact propext (h c a ha)
  exact (congrArg (Quot.lift P hwd) hcd).to_iff

/-- A side through a loop-free vertex leads to another triangle unless the vertex has degree
one. -/
theorem IsLoopFree.partner_ne_self [Finite α] {v : L.Vertex} (hv : L.IsLoopFree v) {t : α}
    {a b : Fin 3} (hab : a ≠ b) (hb : L.vertexAt (t, b) = v) (hdeg : L.degree v ≠ 1) :
    (L.partner (t, a)).1 ≠ t := by
  intro he
  refine hdeg ?_
  have hfix : L.map (t, a) b = b := by
    refine hv t _ _ ?_ hb
    have := L.vertexAt_map (t := t) hab
    rwa [he, hb] at this
  have ha' : (L.partner (t, a)).2 ≠ b := by
    have := L.map_ne (t := t) hab
    rwa [hfix] at this
  have hne : (L.partner (t, a)).2 ≠ a := fun h => L.partner_ne (t, a) (Prod.ext he h)
  have hall : ∀ x, x ≠ b → x = a ∨ x = (L.partner (t, a)).2 := by
    generalize (L.partner (t, a)).2 = y at ha' hne ⊢
    have k : ∀ a b y : Fin 3, a ≠ b → y ≠ b → y ≠ a → ∀ x, x ≠ b → x = a ∨ x = y := by decide
    exact k a b y hab ha' hne
  have key : ∀ c, c = (t, b) ↔ L.vertexAt c = v := by
    intro c
    refine ⟨fun h => by rw [h, hb], fun hc => ?_⟩
    refine (mem_of_vertexAt_eq (P := fun d => d = (t, b)) ?_ (hb.trans hc.symm)).1 rfl
    intro d x hx
    constructor
    · rintro rfl
      rcases hall x hx with rfl | rfl
      · exact Prod.ext he hfix
      · have hp : (t, (L.partner (t, a)).2) = L.partner (t, a) := Prod.ext he.symm rfl
        rw [hp, L.partner_partner, L.map_partner]
        exact Prod.ext rfl (Perm.inv_eq_iff_eq.2 hfix.symm)
    · intro hd
      obtain ⟨hd1, hd2⟩ := Prod.ext_iff.1 hd
      simp only at hd1 hd2
      have hxb : (L.partner (d.1, x)).2 ≠ b := hd2 ▸ L.map_ne hx
      have hback : L.partner (t, (L.partner (d.1, x)).2) = (d.1, x) := by
        rw [← hd1, Prod.mk.eta, L.partner_partner]
      rcases hall _ hxb with h | h <;> rw [h] at hback
      · have h1 : d.1 = t := by rw [← congrArg Prod.fst hback, he]
        refine Prod.ext h1 ?_
        have hh : L.map (L.partner (d.1, x)) b = d.2 := by
          rw [L.map_partner, Perm.inv_eq_iff_eq, hd2]
        rwa [show L.partner (d.1, x) = (t, a) from Prod.ext hd1 h, hfix, eq_comm] at hh
      · have hp : (t, (L.partner (t, a)).2) = L.partner (t, a) := Prod.ext he.symm rfl
        rw [hp, L.partner_partner] at hback
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hback
        simp only at h1 h2
        refine Prod.ext h1.symm ?_
        refine (L.map (t, a)).injective ?_
        rw [hfix, ← hd2, ← h1, ← h2]
  rw [degree]
  have hu : ∀ p : {c // L.vertexAt c = v}, p = ⟨(t, b), hb⟩ :=
    fun p => Subtype.ext ((key p.1).2 p.2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun p q => (hu p).trans (hu q).symm⟩, ⟨⟨(t, b), hb⟩⟩⟩

/-- Two triangles with a common side can be renamed so that the side can be flipped, the first
being renamed by a given bijection that sends `2` to the common side. -/
theorem exists_canFlip [Finite α] {t : α} {σ : Perm (Fin 3)}
    (hne : (L.partner (t, σ 2)).1 ≠ t) :
    ∃ (τ : Type) (_ : Finite τ) (e : τ ⊕ Fin 2 ≃ α) (π : τ ⊕ Fin 2 → Perm (Fin 3)),
      (L.relabel e π).CanFlip ∧ e (.inr 0) = t ∧ π (.inr 0) = σ ∧
        e (.inr 1) = (L.partner (t, σ 2)).1 ∧ π (.inr 1) = L.map (t, σ 2) * σ := by
  classical
  set u := (L.partner (t, σ 2)).1 with hu
  let e : {x // x ≠ t ∧ x ≠ u} ⊕ Fin 2 ≃ α :=
    Equiv.ofBijective (Sum.elim Subtype.val ![t, u]) ⟨by
        intro p q h
        rcases p with p | i <;> rcases q with q | j
        · exact congrArg Sum.inl (Subtype.ext h)
        · fin_cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h
          exacts [absurd h p.2.1, absurd h p.2.2]
        · fin_cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h
          exacts [absurd h.symm q.2.1, absurd h.symm q.2.2]
        · fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne] at h ⊢,
      fun x => by
        by_cases h1 : x = t
        · exact ⟨.inr 0, h1.symm⟩
        by_cases h2 : x = u
        · exact ⟨.inr 1, h2.symm⟩
        exact ⟨.inl ⟨x, h1, h2⟩, rfl⟩⟩
  refine ⟨_, Subtype.finite, e, Sum.elim (fun _ => 1) ![σ, L.map (t, σ 2) * σ],
    ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · have h1 : e.symm u = .inr 1 := e.symm_apply_eq.2 rfl
    simp only [relabel]
    refine Prod.ext ?_ ?_
    · have he0 : e (.inr 0) = t := rfl
      simpa [he0, ← hu] using h1
    · have he0 : e (.inr 0) = t := rfl
      simp [he0, ← hu, h1, ← L.map_self, Perm.inv_def]
  · have h1 : e.symm u = .inr 1 := e.symm_apply_eq.2 rfl
    have he0 : e (.inr 0) = t := rfl
    simp [relabel, he0, ← hu, h1, mul_assoc]

end ClosedTriangleGluing
