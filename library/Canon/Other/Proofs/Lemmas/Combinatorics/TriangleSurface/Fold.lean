import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic

/-!
# Folded discs

A disc with a vertex map that identifies some of its edges in pairs, the pairs running along
properly embedded curves: the combinatorial form of a singular disc whose singularities are
double curves.
-/

namespace Canon.TriangleSurface

open Finset

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ]

/-- The edges which an involution of the vertices carries to other edges of the set. -/
def partners (σ : α → α) (T : Finset (Finset α)) : Finset (Finset α) :=
  (edges T).filter fun e => e.image σ ∈ edges T ∧ e.image σ ≠ e

/-- Below the edge `ε` the triangles with images `s` and `t` lie side by side in `T₀`: when they
lie on a common edge of another folded disc, the sheets cross there as in `T₀`. -/
def Crosses (g : α → γ) (T₀ : Finset (Finset α)) (ε s t : Finset γ) : Prop :=
  ∃ f ∈ edges T₀, ∃ a ∈ T₀, ∃ b ∈ T₀, a ≠ b ∧ f ⊆ a ∧ f ⊆ b ∧
    f.image g = ε ∧ a.image g = s ∧ b.image g = t

/-- A disc folded by `g` along double curves, `σ` exchanging the two preimages of a double
vertex. -/
structure IsFolded (T : Finset (Finset α)) (g : α → γ) (σ : α → α) : Prop extends IsDisc T where
  involutive : Function.Involutive σ
  map_eq : ∀ v, g (σ v) = g v
  injOn_triangle : ∀ t ∈ T, Set.InjOn g t
  injOn_image : Set.InjOn (Finset.image g) (T : Set (Finset α))
  vertex_eq : ∀ v ∈ vertices T, ∀ w ∈ vertices T, g v = g w → w = v ∨ w = σ v
  edge_eq : ∀ e ∈ edges T, ∀ f ∈ edges T, e.image g = f.image g → f = e ∨ f = e.image σ
  partners_interior : ∀ e ∈ partners σ T, e ∉ boundary T
  ne_self : ∀ v ∈ vertices (partners σ T), σ v ≠ v
  card_at : ∀ v ∈ vertices (partners σ T),
    ((partners σ T).filter (v ∈ ·)).card = if v ∈ vertices (boundary T) then 1 else 2
  mem_partners : ∀ v ∈ vertices T, σ v ∈ vertices T → σ v ≠ v → v ∈ vertices (partners σ T)

end Canon.TriangleSurface
