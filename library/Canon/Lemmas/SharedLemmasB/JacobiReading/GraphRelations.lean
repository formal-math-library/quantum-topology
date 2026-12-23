/-
Consequences of the relations AS and IHX for functions on uni-trivalent graphs.
-/
import Canon.Lemmas.Jacobi.Kirchhoff

/-!
# Functions on graphs that respect the relation AS

A function on the uni-trivalent graphs with given vertices and legs that changes sign when two
half-edges at a vertex are exchanged depends only on the cyclic orders at the vertices.  If it does
not depend on the names of the vertices either, then the terms of the relation IHX can be written
with a cyclic permutation of three half-edges.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

section turn

variable {V : Type*} (L : Type*)

/-- The half-edges at every vertex `v` are turned by `r v`. -/
def turnPerm (r : V → Fin 3) : Equiv.Perm (HalfEdge V L) where
  toFun := Sum.map (fun p => (p.1, p.2 + r p.1)) id
  invFun := Sum.map (fun p => (p.1, p.2 - r p.1)) id
  left_inv := by rintro (⟨v, i⟩ | l) <;> simp
  right_inv := by rintro (⟨v, i⟩ | l) <;> simp

/-- Turning by zero at each vertex changes nothing. -/
theorem turnPerm_zero : turnPerm L (0 : V → Fin 3) = 1 := by
  ext (⟨v, i⟩ | l) <;> simp [turnPerm]

/-- Turning by a sum is turning twice. -/
theorem turnPerm_add (r r' : V → Fin 3) : turnPerm L (r + r') = turnPerm L r' * turnPerm L r := by
  ext (⟨v, i⟩ | l)
  · simp [turnPerm, add_assoc]
  · rfl

/-- Turning the half-edges at one vertex by one step is the composite of two exchanges. -/
theorem turnPerm_single [DecidableEq V] [DecidableEq L] (v : V) : turnPerm L (Pi.single v 1) =
    Equiv.swap (.inl (v, 0)) (.inl (v, 1)) * Equiv.swap (.inl (v, 1)) (.inl (v, 2)) := by
  ext1 (⟨w, i⟩ | l)
  · by_cases h : w = v
    · subst h
      fin_cases i <;> simp [turnPerm, Equiv.swap_apply_def]
    · simp [turnPerm, Equiv.swap_apply_def, h]
  · simp [turnPerm, Equiv.swap_apply_def]

end turn

variable {V L M : Type*} [DecidableEq V] [DecidableEq L] [AddCommGroup M] {c : Diagram V L → M}

/-- The function changes sign when two half-edges at a trivalent vertex exchange their partners. -/
def IsAlternating (c : Diagram V L → M) : Prop :=
  ∀ G v (i j : Fin 3), i ≠ j → c (G.conj (Equiv.swap (.inl (v, i)) (.inl (v, j)))) = -c G

namespace IsAlternating

/-- A function that changes sign under the exchange of two half-edges at a vertex depends only on
the cyclic orders at the vertices. -/
theorem conj_turnPerm [Fintype V] (hc : IsAlternating c) (G : Diagram V L) (r : V → Fin 3) :
    c (G.conj (turnPerm L r)) = c G := by
  let P : AddSubmonoid (V → Fin 3) :=
    { carrier := {r | ∀ G, c (G.conj (turnPerm L r)) = c G}
      zero_mem' := fun G => by rw [turnPerm_zero, Diagram.conj_one]
      add_mem' := fun {r r'} h h' G => by rw [turnPerm_add, Diagram.conj_mul, h', h] }
  have h1 (v : V) : Pi.single v 1 ∈ P := fun G => by
    rw [turnPerm_single, Diagram.conj_mul, hc _ _ _ _ (by decide), hc _ _ _ _ (by decide), neg_neg]
  have h (v : V) (k : Fin 3) : Pi.single v k ∈ P := by
    match k with
    | 0 => rw [Pi.single_zero]; exact P.zero_mem
    | 1 => exact h1 v
    | 2 =>
      rw [show (2 : Fin 3) = 1 + 1 from rfl, Pi.single_add]
      exact P.add_mem (h1 v) (h1 v)
  rw [← Finset.univ_sum_single r]
  exact P.sum_mem (fun v _ => h v _) G

/-- The cyclic permutation of three of the half-edges next to the edge between `v` and `w`. -/
def ihxPerm (v w : V) : Equiv.Perm (HalfEdge V L) :=
  Equiv.swap (.inl (v, 1)) (.inl (v, 2)) * Equiv.swap (.inl (v, 2)) (.inl (w, 1))

/-- The cyclic permutation next to an edge changes the function as an exchange does, with the other
sign. -/
theorem conj_ihxPerm (hc : IsAlternating c) (G : Diagram V L) (v w : V) :
    c (G.conj (ihxPerm v w)) = -c (G.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 1)))) := by
  rw [ihxPerm, Diagram.conj_mul, hc _ _ _ _ (by decide)]

/-- An exchange of half-edges at two vertices, as a composite of exchanges and of two cyclic
permutations next to the edge. -/
theorem swap_inl_eq {v w : V} (hvw : v ≠ w) : (Equiv.swap (.inl (v, 2)) (.inl (w, 2)) :
    Equiv.Perm (HalfEdge V L)) = Equiv.swap (.inl (w, 1)) (.inl (w, 2)) *
      (Equiv.swap (.inl (v, 0)) (.inl (w, 0)) * (Diagram.vertexEquiv L (Equiv.swap v w) *
        (ihxPerm v w * ihxPerm v w))) := by
  ext1 (⟨u, i⟩ | l)
  · by_cases h : u = v
    · subst h
      fin_cases i <;> simp [ihxPerm, Equiv.swap_apply_def, hvw, hvw.symm]
    · by_cases h' : u = w
      · subst h'
        fin_cases i <;> simp [ihxPerm, Equiv.swap_apply_def, hvw, hvw.symm]
      · simp [ihxPerm, Equiv.swap_apply_def, h, h']
  · simp [ihxPerm, Equiv.swap_apply_def]

/-- If the function does not depend on the names of the vertices, the other term of the relation IHX
has the square of the cyclic permutation. -/
theorem conj_ihxPerm_sq (hc : IsAlternating c)
    (hV : ∀ G (f : Equiv.Perm V), c (G.conj (Diagram.vertexEquiv L f)) = c G) (G : Diagram V L)
    {v w : V} (hvw : v ≠ w) (hG : G.pair (.inl (v, 0)) = .inl (w, 0)) :
    c ((G.conj (ihxPerm v w)).conj (ihxPerm v w)) =
      -c (G.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 2)))) := by
  have h0 (u : V) : ihxPerm v w (.inl (u, 0) : HalfEdge V L) = .inl (u, 0) := by
    simp [ihxPerm, Equiv.swap_apply_def]
  have step {G' : Diagram V L} (h : G'.pair (.inl (v, 0)) = .inl (w, 0)) :
      (G'.conj (ihxPerm v w)).pair (.inl (v, 0)) = .inl (w, 0) := by
    rw [← h0 v, Diagram.map_pair_apply, h, h0]
  have h := Diagram.map_pair_apply (Diagram.vertexEquiv L (Equiv.swap v w))
    ((G.conj (ihxPerm v w)).conj (ihxPerm v w)) (.inl (v, 0))
  rw [step (step hG), Diagram.vertexEquiv_inl, Diagram.vertexEquiv_inl, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h
  have e := Diagram.conj_swap_self_pair (((G.conj (ihxPerm v w)).conj (ihxPerm v w)).conj
    (Diagram.vertexEquiv L (Equiv.swap v w))) (.inl (w, 0))
  rw [h, Equiv.swap_comm] at e
  rw [swap_inl_eq hvw, Diagram.conj_mul, Diagram.conj_mul, Diagram.conj_mul, Diagram.conj_mul,
    hc _ _ _ _ (by decide), neg_neg, e, hV]

end IsAlternating

end SharedLemmasB.JacobiReading
