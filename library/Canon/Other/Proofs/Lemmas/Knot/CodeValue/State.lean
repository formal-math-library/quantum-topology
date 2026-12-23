import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Classes
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Real.Basic

/-!
# States of a contracted code

A state is a multiset of vertices up to turning, together with a pairing of their slots by edges.
An edge between two vertices is contracted by joining them along it, one from a vertex to itself
between neighbouring slots by closing it. When no slot is left the diagrams of the vertices, put
side by side, form the value.

Planarity of a state is read on circulations: each of them has a potential.
-/

namespace Canon.CodeValue

variable {κ X : Type} {e : X → End κ}

/-- The edges between slots: an involution without fixed points that reverses the ends. -/
structure Edges (e : X → End κ) where
  /-- The other end of the edge at a slot. -/
  partner : Equiv.Perm X
  partner_partner : ∀ x, partner (partner x) = x
  partner_ne : ∀ x, partner x ≠ x
  flip : ∀ x, e (partner x) = (e x).flip

/-- A multiset of vertices up to turning. -/
abbrev State (e : X → End κ) : Type := Multiset (Quotient (rotSetoid e))

/-- The slots of a class of vertices. -/
def classSlots : Quotient (rotSetoid e) → Multiset X :=
  Quotient.lift (fun v => (↑v.slots : Multiset X)) fun _ _ h =>
    Multiset.coe_eq_coe.2 (Vertex.Rot.isRotated h).perm

/-- All slots of a state. -/
def stateSlots (S : State e) : Multiset X := S.bind classSlots

/-- The vertex `v`, whose first slot is `y`, joined to `u` along the edge from `x` to `y`. -/
def Vertex.graft (u v : Vertex e) (A : List X) (x y : X) (B C : List X)
    (hu : u.slots = (A ++ [x]) ++ B) (hv : v.slots = y :: C) (hxy : e y = (e x).flip) : Vertex e :=
  (u.insert v (A ++ [x]) B hu).close A x y (C ++ B) (by simp [Vertex.insert, hv]) hxy

variable (G : Edges e)

/-- The contraction of the edge at `x`, which is the slot on the left when the edge is closed. -/
inductive Contract (x : X) : State e → State e → Prop
  | join (u v : Vertex e) (A B C : List X) (hu : u.slots = (A ++ [x]) ++ B)
      (hv : v.slots = G.partner x :: C) (S : State e) :
      Contract x (⟦u⟧ ::ₘ ⟦v⟧ ::ₘ S)
        (⟦u.graft v A x (G.partner x) B C hu hv (G.flip x)⟧ ::ₘ S)
  | close (v : Vertex e) (A B : List X) (hv : v.slots = A ++ x :: G.partner x :: B)
      (S : State e) :
      Contract x (⟦v⟧ ::ₘ S) (⟦v.close A x (G.partner x) B hv (G.flip x)⟧ ::ₘ S)

/-- The word `w` is a value of the state: it is reached by contracting all edges. -/
inductive Value : State e → Word κ → Prop
  | done (l : List (Vertex e)) (h : ∀ v ∈ l, v.slots = []) :
      Value (↑(l.map fun v => (⟦v⟧ : Quotient (rotSetoid e)))) (l.flatMap Vertex.word)
  | step (x : X) {S T : State e} {w : Word κ} (h : Contract G x S T) (h' : Value T w) : Value S w

/-- On a cyclic list of slots, `ψ` grows by the flow `z` from each slot to the one before it,
where it takes the value at the other end of the edge. -/
def HasPotentialOn (z ψ : X → ℝ) (l : List X) : Prop :=
  ∀ a b R, l ~r (a :: R) → (R ++ [a]).head? = some b → z b = ψ a - ψ b ∧ ψ a = ψ (G.partner b)

/-- Every circulation of the state has a potential. -/
def IsPlanarState (S : State e) : Prop :=
  ∀ z : X → ℝ, (∀ x, z (G.partner x) = -z x) →
    (∀ v : Vertex e, ⟦v⟧ ∈ S → (v.slots.map z).sum = 0) →
    ∃ ψ : X → ℝ, ∀ v : Vertex e, ⟦v⟧ ∈ S → HasPotentialOn G z ψ v.slots

/-- The slots of the state are distinct and closed under the edges, and it is planar. -/
structure IsGood (S : State e) : Prop where
  nodup : (stateSlots S).Nodup
  closed : ∀ x ∈ stateSlots S, G.partner x ∈ stateSlots S
  planar : IsPlanarState G S

end Canon.CodeValue
