import Mathlib.Logic.Relation

/-!
# Contracting an edge of a graph given by the ends of its edges

A graph is given by the map `endPoint : E × Bool → V` sending the two ends of each edge to their
vertices. Contracting an edge that is no loop keeps the graph connected.
-/

open Relation

namespace Canon.EdgeContraction

variable {V E : Type*}

/-- Two vertices are joined by an edge. -/
def EdgeStep (endPoint : E × Bool → V) (a b : V) : Prop :=
  ∃ e s, endPoint (e, s) = a ∧ endPoint (e, !s) = b

variable [DecidableEq V] (endPoint : E × Bool → V) (e₀ : E)

/-- Contracting the edge `e₀`: its second end is renamed to its first one. -/
def contract (hne : endPoint (e₀, false) ≠ endPoint (e₀, true))
    (x : {e // e ≠ e₀} × Bool) : {v // v ≠ endPoint (e₀, true)} :=
  if h : endPoint (x.1, x.2) = endPoint (e₀, true) then ⟨endPoint (e₀, false), hne⟩
  else ⟨endPoint (x.1, x.2), h⟩

variable {endPoint e₀}

/-- Contraction keeps a graph connected. -/
theorem reflTransGen_contract (hne : endPoint (e₀, false) ≠ endPoint (e₀, true))
    (hc : ∀ v v', ReflTransGen (EdgeStep endPoint) v v') :
    ∀ v v', ReflTransGen (EdgeStep (contract endPoint e₀ hne)) v v' := by
  classical
  let p : V → {v // v ≠ endPoint (e₀, true)} := fun v =>
    if h : v = endPoint (e₀, true) then ⟨endPoint (e₀, false), hne⟩ else ⟨v, h⟩
  have key : ∀ a b, ReflTransGen (EdgeStep endPoint) a b →
      ReflTransGen (EdgeStep (contract endPoint e₀ hne)) (p a) (p b) := by
    intro a b h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨e, s, rfl, rfl⟩ := hbc
      by_cases he : e = e₀
      · subst he
        have : p (endPoint (e, s)) = p (endPoint (e, !s)) := by
          cases s <;> simp [p, hne]
        exact this ▸ ih
      · exact ih.tail ⟨⟨e, he⟩, s, rfl, rfl⟩
  intro v v'
  have := key v v' (hc _ _)
  simpa [p, v.2, v'.2] using this

end Canon.EdgeContraction
