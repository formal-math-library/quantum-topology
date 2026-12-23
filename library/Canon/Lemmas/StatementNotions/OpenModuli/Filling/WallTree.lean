/-
The regions cut out by a tree of walls and the polygons cut out by their ends.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Visible
import Mathlib.Data.Set.Card

/-!
# Trees of walls

Disjoint arcs between cusps cut the universal cover of a surface into regions, which form a tree:
every arc has two sides, and a side of one arc that does not contain another arc lies on one side of
the latter. The points of `C` that see three given ones are the vertices of one polygon, and there
is one region at all these vertices.

## Main definitions

* `StatementNotions.OpenModuli.IsWallTree`: trees of walls, with the points next to the walls and the
  points from which a cusp can be reached without crossing a wall.

## Main results

* `StatementNotions.OpenModuli.IsWallTree.exists_region`: the region of a polygon.
-/

open FareySet

namespace StatementNotions.OpenModuli

variable {Λ V C : Type*} [CircularOrder C]

/-- The walls `l` run from `a l` to `b l`. The side of `l` on which a point or a cusp lies is given
by `τ l` and `c l`, the points `n l ε` are next to the wall `l` on its two sides, and the cusp `x`
is reached from the point `v` without crossing a wall if `A x v`. -/
structure IsWallTree (a b : Λ → C) (τ : Λ → V → Bool) (c : Λ → C → Bool) (n : Λ → Bool → V)
    (A : C → V → Prop) : Prop where
  /-- Finitely many walls separate two points. -/
  finite : ∀ v w, {l | τ l v ≠ τ l w}.Finite
  self : ∀ l ε, τ l (n l ε) = ε
  /-- A wall lies on one side of the others. -/
  next : ∀ l m, l ≠ m → ∀ ε, τ m (n l ε) = τ m (n l true)
  /-- The side of `m` without `l` is on one side of `l`. -/
  tree : ∀ l m, l ≠ m → ∀ v w, τ m v = τ m w → τ m v ≠ τ m (n l true) → τ l v = τ l w
  /-- Two cusps are on different sides if and only if they cross the ends. -/
  crosses : ∀ l x y, x ≠ a l → x ≠ b l → y ≠ a l → y ≠ b l →
    (Crosses s(a l, b l) s(x, y) ↔ c l x ≠ c l y)
  eq_of_access : ∀ l x v, A x v → x ≠ a l → x ≠ b l → τ l v = c l x
  access_left : ∀ l ε, A (a l) (n l ε)
  access_right : ∀ l ε, A (b l) (n l ε)
  exists_access : ∀ x, ∃ v, A x v

namespace IsWallTree

variable {a b : Λ → C} {τ : Λ → V → Bool} {c : Λ → C → Bool} {n : Λ → Bool → V}
  {A : C → V → Prop} (h : IsWallTree a b τ c n A)

include h

/-- Crossing a wall towards the sides `σ` leaves fewer walls to cross. -/
theorem step {σ : Λ → Bool} (hσ : ∀ l m, ∃ u, τ l u = σ l ∧ τ m u = σ m) {v : V} {l : Λ}
    (hl : τ l v ≠ σ l) : {m | τ m (n l (σ l)) ≠ σ m} ⊂ {m | τ m v ≠ σ m} := by
  refine ⟨fun m (hm : _ ≠ _) hmv => ?_, fun hsub => hsub hl (h.self l _)⟩
  have hlm : l ≠ m := by
    rintro rfl
    exact hm (h.self l _)
  obtain ⟨u, hu, hu'⟩ := hσ l m
  rw [h.next l m hlm] at hm
  exact hl ((h.tree l m hlm v u (hmv.trans hu'.symm) (by rwa [hmv, ne_comm])).trans hu)

/-- Points from which one can go on towards the sides `σ` lead to a point on all these sides. -/
theorem exists_forall_eq {σ : Λ → Bool} (hσ : ∀ l m, ∃ u, τ l u = σ l ∧ τ m u = σ m) {v : V}
    (hv : {l | τ l v ≠ σ l}.Finite) {P : V → Prop} (hP : P v)
    (hstep : ∀ v l, P v → τ l v ≠ σ l → P (n l (σ l))) : ∃ w, P w ∧ ∀ l, τ l w = σ l := by
  induction hN : {l | τ l v ≠ σ l}.ncard using Nat.strong_induction_on generalizing v with
  | _ N ih =>
    subst hN
    by_cases hall : ∀ l, τ l v = σ l
    · exact ⟨v, hP, hall⟩
    push Not at hall
    obtain ⟨l, hl⟩ := hall
    have hs := h.step hσ hl
    exact ih _ (Set.ncard_lt_ncard hs hv) (hv.subset hs.subset) (hstep v l hP hl) rfl

/-- **The region of a polygon**: all cusps that see three different cusps, which see one another,
are reached from points on the same sides of all walls. -/
theorem exists_region {x y z : C} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h₁ : ∀ l, ¬ Crosses s(a l, b l) s(x, y)) (h₂ : ∀ l, ¬ Crosses s(a l, b l) s(y, z))
    (h₃ : ∀ l, ¬ Crosses s(a l, b l) s(z, x)) :
    ∃ σ : Λ → Bool, ∀ q, (∀ l, ¬ Crosses s(a l, b l) s(x, q)) →
      (∀ l, ¬ Crosses s(a l, b l) s(y, q)) → (∀ l, ¬ Crosses s(a l, b l) s(z, q)) →
      ∃ v, A q v ∧ ∀ l, τ l v = σ l := by
  -- one of the three cusps is not an end of a given wall
  have hfree : ∀ l, ∃ q, (q = x ∨ q = y ∨ q = z) ∧ q ≠ a l ∧ q ≠ b l := by
    intro l
    by_contra hc
    push Not at hc
    have h1 := hc x (by simp)
    have h2 := hc y (by simp)
    have h3 := hc z (by simp)
    by_cases e1 : x = a l <;> by_cases e2 : y = a l <;> by_cases e3 : z = a l
    · exact hxy (e1.trans e2.symm)
    · exact hxy (e1.trans e2.symm)
    · exact hzx (e3.trans e1.symm)
    · exact hyz ((h2 e2).trans (h3 e3).symm)
    · exact hyz (e2.trans e3.symm)
    · exact hzx ((h3 e3).trans (h1 e1).symm)
    · exact hxy ((h1 e1).trans (h2 e2).symm)
    · exact hxy ((h1 e1).trans (h2 e2).symm)
  choose r hr hra hrb using hfree
  -- every cusp of the polygon is on the side of the chosen one
  have hside : ∀ q, (∀ l, ¬ Crosses s(a l, b l) s(x, q)) → (∀ l, ¬ Crosses s(a l, b l) s(y, q)) →
      (∀ l, ¬ Crosses s(a l, b l) s(z, q)) → ∀ l, q ≠ a l → q ≠ b l → c l q = c l (r l) := by
    intro q hqx hqy hqz l hqa hqb
    by_contra hne
    have h4 := (h.crosses l (r l) q (hra l) (hrb l) hqa hqb).2 (Ne.symm hne)
    rcases hr l with e | e | e <;> rw [e] at h4
    exacts [hqx l h4, hqy l h4, hqz l h4]
  have hself : ∀ q l, ¬ Crosses s(a l, b l) s(q, q) := fun q l hc => hc.not_isDiag_right (by simp)
  have hsee : ∀ q, (q = x ∨ q = y ∨ q = z) → (∀ l, ¬ Crosses s(a l, b l) s(x, q)) ∧
      (∀ l, ¬ Crosses s(a l, b l) s(y, q)) ∧ ∀ l, ¬ Crosses s(a l, b l) s(z, q) := by
    rintro q (rfl | rfl | rfl)
    · exact ⟨hself _, fun l => by rw [Sym2.eq_swap (a := y)]; exact h₁ l, h₃⟩
    · exact ⟨h₁, hself _, fun l => by rw [Sym2.eq_swap (a := z)]; exact h₂ l⟩
    · exact ⟨fun l => by rw [Sym2.eq_swap (a := x)]; exact h₃ l, h₂, hself _⟩
  have hmeet : ∀ l m, ∃ u, τ l u = c l (r l) ∧ τ m u = c m (r m) := by
    intro l m
    by_cases ha : r l = a m
    · exact ⟨n m (c m (r m)), h.eq_of_access l _ _ (ha ▸ h.access_left m _) (hra l) (hrb l),
        h.self m _⟩
    by_cases hb : r l = b m
    · exact ⟨n m (c m (r m)), h.eq_of_access l _ _ (hb ▸ h.access_right m _) (hra l) (hrb l),
        h.self m _⟩
    obtain ⟨u, hu⟩ := h.exists_access (r l)
    obtain ⟨s1, s2, s3⟩ := hsee _ (hr l)
    exact ⟨u, h.eq_of_access l _ _ hu (hra l) (hrb l),
      (h.eq_of_access m _ _ hu ha hb).trans (hside _ s1 s2 s3 m ha hb)⟩
  refine ⟨fun l => c l (r l), fun q hqx hqy hqz => ?_⟩
  obtain ⟨v, hv⟩ := h.exists_access q
  refine h.exists_forall_eq hmeet (v := v) ?_ hv fun w l hw hl => ?_
  · -- finitely many walls separate the point from the polygon
    obtain ⟨ux, hux⟩ := h.exists_access x
    obtain ⟨uy, huy⟩ := h.exists_access y
    obtain ⟨uz, huz⟩ := h.exists_access z
    refine (((h.finite v ux).union (h.finite v uy)).union (h.finite v uz)).subset
      fun l (hl : _ ≠ _) => ?_
    have key : ∀ u, A (r l) u → τ l v ≠ τ l u := fun u hu e =>
      hl (e.trans (h.eq_of_access l _ _ hu (hra l) (hrb l)))
    rcases hr l with e | e | e
    · exact Or.inl (Or.inl (key ux (e ▸ hux)))
    · exact Or.inl (Or.inr (key uy (e ▸ huy)))
    · exact Or.inr (key uz (e ▸ huz))
  · by_cases ha : q = a l
    · exact ha ▸ h.access_left l _
    by_cases hb : q = b l
    · exact hb ▸ h.access_right l _
    exact (hl ((h.eq_of_access l _ _ hw ha hb).trans (hside _ hqx hqy hqz l ha hb))).elim

end IsWallTree

end StatementNotions.OpenModuli
