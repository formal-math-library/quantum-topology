/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Edges

/-!
# Closures of open states

In a closed state each component on the boundary of a tetrahedron meets each edge in one interval
of joined points.  Filling points keeps a state open when it takes, with an uncoloured point, its
uncoloured neighbours.  So the closure of an open state is open.

* `NormalSurfaces.State.IsOpen.fill`: filling whole runs keeps a state open.
* `NormalSurfaces.State.IsOpen.cl`: the closure of an open state is open.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q : State g N}

/-- **Filling whole runs keeps a state open**: with a filled point the uncoloured neighbours are
filled as well. -/
theorem IsOpen.fill (hQ : Q.IsOpen) {P : τ → Set (Point N)} (hP : IsGlueInvariant g P)
    (hrun : ∀ t p q, Point.Adj p q → p ∉ Q.pts t → q ∉ Q.pts t → p ∈ P t → q ∈ P t) :
    (Q.fill P hP).IsOpen := by
  have hle : (Q.fill P hP).dual ≤ Q.dual := dual_anti (Q.le_fill hP)
  intro t p q r hc hb
  have hc' : Q.dual.Conn t p r := hc.mono hle
  have hq : q ∉ Q.pts t := hQ t p q r hc' hb
  show q ∉ (Q.fill P hP).pts t
  rw [mem_fill_pts]
  rintro (e | e)
  · exact hq e
  obtain ⟨a, b, hab, h0, hle₁, hle₂⟩ := hb
  suffices ∀ n, ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → q.1 b ≤ x.1 b →
      r.1 b = x.1 b + n → x ∈ P t → x ∉ Q.pts t → r ∈ P t from
    hc.2.1 ((mem_fill_pts Q hP).2 (Or.inr
      (this (r.1 b - q.1 b) q (fun c h h' => (h0 c h h').2.1) le_rfl (by omega) e hq)))
  intro n
  induction n with
  | zero =>
    intro x hx _ hn hxP _
    rwa [Point.eq_of_edge hab (fun c h h' => (h0 c h h').2.2) hx hn]
  | succ n ih =>
    intro x hx hqx hn hxP hxQ
    obtain ⟨s, hadj, hs0, hsb⟩ := Point.exists_adj_of_lt hab hx
      (by have := r.le_succ b; omega)
    have hs : s ∉ Q.pts t := hQ t p s r hc'
      ⟨a, b, hab, fun c h h' => ⟨(h0 c h h').1, hs0 c h h', (h0 c h h').2.2⟩, by omega, by omega⟩
    exact ih s hs0 (by omega) (by omega) (hrun t x s hadj hxQ hs hxP) hs

/-- Glued points have the same colour. -/
theorem mem_pts_iff_of_eqvGen (R : State g N) {x y : τ × Point N}
    (h : Relation.EqvGen (PointGlued g) x y) : x.2 ∈ R.pts x.1 ↔ y.2 ∈ R.pts y.1 := by
  induction h with
  | rel x y e =>
    obtain ⟨a, ha, rfl⟩ := e
    exact R.mem_map (x.1, a) x.2 ha
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end State

/-- Neighbours of a point inside an edge are glued along with it. -/
theorem exists_adj_of_eqvGen {x y : τ × Point N} (h : Relation.EqvGen (PointGlued g) x y) :
    ((∀ a, x.2.1 a ≠ N + 1) ↔ ∀ a, y.2.1 a ≠ N + 1) ∧ ((∀ a, x.2.1 a ≠ N + 1) →
      (∀ z, x.2.Adj z → ∃ w, y.2.Adj w ∧ Relation.EqvGen (PointGlued g) (x.1, z) (y.1, w)) ∧
        ∀ w, y.2.Adj w → ∃ z, x.2.Adj z ∧ Relation.EqvGen (PointGlued g) (x.1, z) (y.1, w)) := by
  induction h with
  | rel x y e =>
    obtain ⟨c, hc, rfl⟩ := e
    set σ := g.vertexMap (x.1, c)
    refine ⟨⟨fun h a => ?_, fun h a => ?_⟩, fun hin => ⟨fun z hz => ?_, fun w hw => ?_⟩⟩
    · exact h (σ.symm a)
    · simpa using h (σ a)
    · exact ⟨z.map σ, hz.map σ, Relation.EqvGen.rel _ _ ⟨c, hc.of_adj hz hin, rfl⟩⟩
    · have hz := hw.map σ⁻¹
      rw [Point.map_inv_map] at hz
      have hback : (w.map σ⁻¹).map σ = w := by
        rw [← Point.map_mul]; simp
      exact ⟨w.map σ⁻¹, hz,
        Relation.EqvGen.rel _ _ ⟨c, hc.of_adj hz hin, Prod.ext rfl hback.symm⟩⟩
  | refl x => exact ⟨Iff.rfl, fun _ => ⟨fun z hz => ⟨z, hz, Relation.EqvGen.refl _⟩,
      fun z hz => ⟨z, hz, Relation.EqvGen.refl _⟩⟩⟩
  | symm x y _ ih =>
    refine ⟨ih.1.symm, fun hin => ?_⟩
    obtain ⟨h1, h2⟩ := ih.2 (ih.1.2 hin)
    exact ⟨fun z hz => (h2 z hz).imp fun w hw => ⟨hw.1, Relation.EqvGen.symm _ _ hw.2⟩,
      fun z hz => (h1 z hz).imp fun w hw => ⟨hw.1, Relation.EqvGen.symm _ _ hw.2⟩⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hin => ?_⟩
    obtain ⟨h1, h2⟩ := ih.2 hin
    obtain ⟨h3, h4⟩ := ih'.2 (ih.1.1 hin)
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨v, hv, e⟩ := h1 u hu
      obtain ⟨w, hw, e'⟩ := h3 v hv
      exact ⟨w, hw, Relation.EqvGen.trans _ _ _ e e'⟩
    · obtain ⟨v, hv, e⟩ := h4 u hu
      obtain ⟨w, hw, e'⟩ := h2 v hv
      exact ⟨w, hw, Relation.EqvGen.trans _ _ _ e' e⟩

namespace State

variable {Q : State g N}

/-- **The closure of an open state is open.**  It is the interior of the closure: a gap there
could be filled in without leaving either the closure or the open states. -/
theorem IsOpen.cl (hQ : Q.IsOpen) : Q.cl.IsOpen := by
  set R := Q.cl.int with hR
  have hRo : R.IsOpen := Q.cl.isOpen_int
  have hRle : R ≤ Q.cl := Q.cl.int_le
  have hQR : Q ≤ R := le_int hQ Q.le_cl
  suffices hc : R.IsClosed by
    rw [show Q.cl = R from (cl_le hc hQR).antisymm hRle]
    exact hRo
  intro t₀ p q r hc hb
  by_contra hq
  let S : Set (Point N) := {x | x ∉ R.pts t₀ ∧ Point.Between p x r}
  let P : τ → Set (Point N) := fun t => ⋃ x : S, pointClass g (t₀, x.1) t
  have hP : IsGlueInvariant g P :=
    IsGlueInvariant.iUnion fun x : S => isGlueInvariant_pointClass (g := g) (t₀, x.1)
  have hrun : ∀ t u v, Point.Adj u v → u ∉ R.pts t → v ∉ R.pts t → u ∈ P t → v ∈ P t := by
    intro t u v huv _ hv hu
    obtain ⟨⟨x, hxR, hxb⟩, hxu⟩ := Set.mem_iUnion.1 hu
    have hx : ∀ a, x.1 a ≠ N + 1 :=
      hxb.inner (fun e => hxR (e ▸ hc.1)) fun e => hxR (e ▸ hc.2.1)
    obtain ⟨y, hy, e⟩ := ((exists_adj_of_eqvGen hxu).2 hx).2 v huv
    have hyR : y ∉ R.pts t₀ := fun hy' => hv ((R.mem_pts_iff_of_eqvGen e).1 hy')
    refine Set.mem_iUnion.2 ⟨⟨y, hyR, ?_⟩, e⟩
    obtain ⟨a, b, hab, h0, hle, hle'⟩ := hxb
    obtain ⟨a', b', -, h0', ha', hb'⟩ := hy
    have hne : x.1 b ≠ 0 ∧ x.1 a ≠ 0 := by
      have hsum := Point.weight_add hab fun c h h' => (h0 c h h').2.1
      exact ⟨fun e => hx a (by omega), fun e => hx b (by omega)⟩
    have hA : a' = a ∨ a' = b := by
      by_contra hn
      rw [not_or] at hn
      rw [(h0 a' hn.1 hn.2).2.1] at ha'
      omega
    have hset : a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
      have hab'' : ∀ c, x.1 c ≠ 0 → c = a' ∨ c = b' := fun c hc => by
        by_contra hn
        rw [not_or] at hn
        exact hc (h0' c hn.1 hn.2).1
      rcases hA with rfl | rfl
      · exact Or.inl ⟨rfl, ((hab'' b hne.1).resolve_left hab.symm).symm⟩
      · exact Or.inr ⟨rfl, ((hab'' a hne.2).resolve_left hab).symm⟩
    have hy0 : ∀ c, c ≠ a → c ≠ b → y.1 c = 0 := fun c hca hcb => by
      rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(h0' c hca hcb).2, (h0' c hcb hca).2]
    have hpx : p.1 b ≠ x.1 b := fun e => hxR (by
      rw [← Point.eq_of_edge hab (fun c h h' => (h0 c h h').1) (fun c h h' => (h0 c h h').2.1) e]
      exact hc.1)
    have hrx : r.1 b ≠ x.1 b := fun e => hxR (by
      rw [← Point.eq_of_edge hab (fun c h h' => (h0 c h h').2.2) (fun c h h' => (h0 c h h').2.1) e]
      exact hc.2.1)
    refine ⟨a, b, hab, fun c h h' => ⟨(h0 c h h').1, hy0 c h h', (h0 c h h').2.2⟩, ?_⟩
    dsimp only at ha' hb'
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hPcl : ∀ t, P t ⊆ Q.cl.pts t := by
    intro t u hu
    obtain ⟨⟨x, _, hxb⟩, hxu⟩ := Set.mem_iUnion.1 hu
    exact (Q.cl.mem_pts_iff_of_eqvGen hxu).1 (Q.isClosed_cl t₀ p x r (hc.mono hRle) hxb)
  have hfill : R.fill P hP ≤ R :=
    le_int (hRo.fill hP hrun) ((R.fill_le_iff hP).2 ⟨hRle, hPcl⟩)
  exact hq (((R.fill_le_iff hP).1 hfill).2 t₀
    (Set.mem_iUnion.2 ⟨⟨q, hq, hb⟩, mem_pointClass_self (g := g) (t₀, q)⟩))

end State

end NormalSurfaces
