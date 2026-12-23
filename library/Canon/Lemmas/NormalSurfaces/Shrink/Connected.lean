/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Canon.Lemmas.NormalSurfaces.Shrink.Full

/-!
# Connected sides of a connected surface

When the surface of a state is connected, so is each side, as the glued space is connected: every
point of a side is joined to a crossing, or else its side would be the whole space.

## Main results

* `NormalSurfaces.Point.iff_of_forall_adj`: neighbours join all points of a tetrahedron.
* `NormalSurfaces.State.isConnected_of_componentSetoid`: a connected surface has connected sides.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- What passes between neighbours is the same at all points of a tetrahedron. -/
theorem Point.iff_of_forall_adj {S : Point N → Prop} (h : ∀ x y : Point N, x.Adj y → (S x ↔ S y))
    (p q : Point N) : S p ↔ S q := by
  have walk : ∀ (a b : Fin 4) (x : Point N), a ≠ b → (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
      (S x ↔ S (Point.corner N b)) := by
    intro a b x hab hx
    suffices ∀ n, ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → x.1 b + n = N + 1 →
        (S x ↔ S (Point.corner N b)) from
      this (N + 1 - x.1 b) x hx (by have := x.le_succ b; omega)
    intro n
    induction n with
    | zero =>
      intro x hx hn
      rw [Point.eq_of_edge hab hx (fun c _ hc => by simp [Point.corner, hc])
        (show x.1 b = (Point.corner N b).1 b by simp [Point.corner]; omega)]
    | succ n ih =>
      intro x hx hn
      obtain ⟨s, hadj, hs, hsb⟩ := Point.exists_adj_of_lt hab hx (by omega)
      exact (h x s hadj).trans (ih s hs (by omega))
  have hcor : ∀ b c : Fin 4, S (Point.corner N b) ↔ S (Point.corner N c) := fun b c => by
    rcases eq_or_ne b c with rfl | hbc
    · rfl
    · exact walk b c _ hbc fun d hd _ => by simp [Point.corner, hd]
  have all : ∀ x : Point N, S x ↔ S (Point.corner N 0) := fun x => by
    obtain ⟨a, b, hx⟩ := x.2.2
    obtain ⟨a', b', hab, hx'⟩ : ∃ a' b', a' ≠ b' ∧ ∀ c, c ≠ a' → c ≠ b' → x.1 c = 0 := by
      rcases eq_or_ne a b with rfl | hab
      · obtain ⟨d, hd⟩ := exists_ne a
        exact ⟨d, a, hd, fun c _ hc => hx c hc hc⟩
      · exact ⟨a, b, hab, hx⟩
    exact (walk a' b' x hab hx').trans (hcor b' 0)
  exact (all p).trans (all q).symm

namespace State

variable (Q : State g N)

/-- The coloured ends of the crossings of one component are linked. -/
theorem linked_of_componentSetoid {φ ψ : Q.Crossing} (h : Q.componentSetoid φ ψ) :
    Q.Linked (φ.tetrahedron, φ.near) (ψ.tetrahedron, ψ.near) := by
  refine (FlagSurface.flagSetoid_le (r := Setoid.comap
    (fun χ : Q.Crossing => (χ.tetrahedron, χ.near)) ⟨Q.Linked, ⟨Relation.EqvGen.refl,
      fun h => Relation.EqvGen.symm _ _ h, fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩⟩)
    (fun χ => ?_) (fun χ => ?_) fun χ => ?_) h
  · obtain ⟨-, ht, -, hrel, -⟩ := χ.isOtherEnd_endFlip
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨ht.symm, Q.conn_of_rel hrel⟩)
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨χ.face, χ.onFace_near, rfl⟩)

/-- **A connected surface has connected sides.** -/
theorem isConnected_of_componentSetoid [ConnectedSpace g.space]
    (h : ∀ φ ψ, Q.componentSetoid φ ψ) [hne : Nonempty Q.Crossing] : Q.IsConnected := by
  obtain ⟨φ₀⟩ := hne
  -- the points of the side that reach no crossing
  let B : τ → Point N → Prop := fun t p =>
    p ∈ Q.pts t ∧ ¬ Q.Linked (φ₀.tetrahedron, φ₀.near) (t, p)
  have hlink : ∀ {t : τ} {p q : Point N}, Q.Conn t p q →
      Q.Linked (t, p) (t, q) := fun h => Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, h⟩)
  have step : ∀ t (p q : Point N), p.Adj q → B t p → B t q := by
    rintro t p q hpq ⟨hp, hn⟩
    obtain ⟨c, hpc, hqc⟩ := hpq.exists_onFace
    by_cases hq : q ∈ Q.pts t
    · exact ⟨hq, fun e => hn (Relation.EqvGen.trans _ _ _ e
        (hlink (Q.conn_of_adj hpq hp hq).symm))⟩
    · exact absurd (Q.linked_of_componentSetoid
        (h φ₀ ⟨t, c, p, q, hpc, hqc, hpq, hp, hq⟩)) hn
  have hB : ∀ t p, ¬ B t p := by
    intro t p hp
    have hall : ∀ s q, B s q := fun s => forall_of_connectedSpace (g := g) (t₀ := t)
      (P := fun s => ∀ q, B s q)
      (fun q => (Point.iff_of_forall_adj
        (fun x y hxy => ⟨step t x y hxy, step t y x hxy.symm⟩) p q).1 hp)
      (fun s a hs q => by
        obtain ⟨x, hx⟩ := exists_ne a
        have hxa : (Point.corner N x).OnFace a := by simp [Point.OnFace, Point.corner, hx.symm]
        obtain ⟨hm, hn⟩ := hs (Point.corner N x)
        refine (Point.iff_of_forall_adj
          (fun u v huv => ⟨step _ u v huv, step _ v u huv.symm⟩) _ q).1
          ⟨(Q.mem_map (s, a) _ hxa).1 hm, fun e => hn (Relation.EqvGen.trans _ _ _ e
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨a, hxa, rfl⟩))))⟩) s
    exact (hall φ₀.tetrahedron φ₀.near).2 (Relation.EqvGen.refl _)
  intro x y hx hy
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (not_not.1 fun e => hB x.1 x.2 ⟨hx, e⟩))
    (not_not.1 fun e => hB y.1 y.2 ⟨hy, e⟩)

end State

end NormalSurfaces
