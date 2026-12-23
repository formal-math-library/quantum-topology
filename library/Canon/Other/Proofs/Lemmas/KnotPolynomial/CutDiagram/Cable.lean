import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxSum

/-!
# Cables of a knot diagram cut at one place

A knot diagram cut open on an edge is a code with two ends, in which following the edges and
going straight through the crossings passes through everything. Its `N`-fold cable has an
`N × N` grid for each crossing and a box with `N` bottom and `N` top ends at the cut, and its
state sum is a linear function of what fills the box.
-/

noncomputable section

namespace Canon

open Finset CategoryTheory

/-- A knot diagram cut open on an edge: a code with two ends in which following the edges and
passing straight through the crossings leads from every slot to an end. -/
structure CutDiagram where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The edges, as an involution of the slots and the two ends. -/
  edge : Equiv.Perm ((Fin numCrossings × Fin 4) ⊕ Fin 2)
  edge_edge : ∀ x, edge (edge x) = x
  edge_ne : ∀ x, edge x ≠ x
  connected : ∀ x, generatedSetoid edge
    (Sum.map (fun y : Fin numCrossings × Fin 4 => (y.1, y.2 + 2)) id) (.inr 0) x ∨
      generatedSetoid edge
        (Sum.map (fun y : Fin numCrossings × Fin 4 => (y.1, y.2 + 2)) id) (.inr 1) x

namespace CutDiagram

/-- A quarter turn of a square grid. -/
def quarterTurn (N : ℕ) : Equiv.Perm (Fin N × Fin N) :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm (Equiv.refl _))

/-- The point of a grid at depth `j` on the parallel `p` that enters through the side `r`. -/
def gridPos {N : ℕ} (r : Fin 4) : Equiv.Perm (Fin N × Fin N) := quarterTurn N ^ (r : ℕ)

variable {N : ℕ}

theorem gridPos_eq (r : Fin 4) (p j : Fin N) :
    gridPos r (p, j) = ![(p, j), (j.rev, p), (p.rev, j.rev), (j, p.rev)] r := by
  fin_cases r <;> simp [gridPos, quarterTurn, pow_succ, Equiv.Perm.mul_apply]

theorem gridPos_add_one (r : Fin 4) (p j : Fin N) :
    gridPos (r + 1) (p, j) = gridPos r (j.rev, p) := by
  fin_cases r <;> simp [gridPos_eq]

theorem gridPos_add_two (r : Fin 4) (p j : Fin N) :
    gridPos (r + 2) (p, j) = gridPos r (p.rev, j.rev) := by
  fin_cases r <;> simp [gridPos_eq]

theorem gridPos_add_three (r : Fin 4) (p j : Fin N) :
    gridPos (r + 3) (p, j) = gridPos r (j, p.rev) := by
  fin_cases r <;> simp [gridPos_eq]

variable (K : CutDiagram)

/-- The points of the cable: the slots of the grids and the ends of the box. -/
abbrev CablePoint (N : ℕ) : Type :=
  (((Fin K.numCrossings × Fin N × Fin N) × Fin 4) ⊕ Empty) ⊕ (Fin N ⊕ Fin N)

/-- The grid point of the parallel `p` on the side of a slot, or the box end of an end. -/
def port (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (p : Fin N) : K.CablePoint N :=
  match x with
  | .inl x => .inl (.inl ((x.1, gridPos x.2 (p, ⟨0, p.pos⟩)), x.2))
  | .inr e => .inr (if e = 0 then .inl p else .inr p.rev)

/-- The edges of the cable, as a map. -/
def cableStep (N : ℕ) : K.CablePoint N → K.CablePoint N
  | .inl (.inl ((c, ab), s)) =>
    let u := (gridPos s).symm ab
    if (u.2 : ℕ) = 0 then K.port (K.edge (.inl (c, s))) u.1.rev
    else .inl (.inl ((c, gridPos s (u.1, ⟨(u.2 : ℕ) - 1, by omega⟩)), s + 2))
  | .inl (.inr e) => e.elim
  | .inr (.inl p) => K.port (K.edge (.inr 0)) p.rev
  | .inr (.inr p) => K.port (K.edge (.inr 1)) p

theorem cableStep_port (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (p : Fin N) :
    K.cableStep N (K.port x p) = K.port (K.edge x) p.rev := by
  rcases x with ⟨c, s⟩ | e
  · simp [port, cableStep]
  · match e with
    | 0 => simp [port, cableStep]
    | 1 => simp [port, cableStep]

theorem cableStep_inner (c : Fin K.numCrossings) (s : Fin 4) (p j j' : Fin N)
    (h : (j : ℕ) + 1 = j') :
    K.cableStep N (.inl (.inl ((c, gridPos s (p, j')), s))) =
      .inl (.inl ((c, gridPos s (p, j)), s + 2)) := by
  simp only [cableStep, Equiv.symm_apply_apply]
  rw [if_neg (by omega)]
  congr 6
  exact Fin.ext (by simp; omega)

theorem cableStep_inner' (c : Fin K.numCrossings) (s : Fin 4) (p j j' : Fin N)
    (h : (j : ℕ) + 1 = j') :
    K.cableStep N (.inl (.inl ((c, gridPos s (p, j)), s + 2))) =
      .inl (.inl ((c, gridPos s (p, j')), s)) := by
  have h2 : s + 2 + 2 = s := by clear * -; revert s; decide
  have := K.cableStep_inner c (s + 2) p.rev j'.rev j.rev (by simp [Fin.val_rev]; omega)
  rwa [gridPos_add_two, gridPos_add_two, Fin.rev_rev, Fin.rev_rev, Fin.rev_rev, h2] at this

/-- Every point is a port or lies inside a grid, next to another one. -/
theorem cases_cablePoint (z : K.CablePoint N) :
    (∃ x p, z = K.port x p) ∨ ∃ (c : Fin K.numCrossings) (s : Fin 4) (p j j' : Fin N),
      (j : ℕ) + 1 = j' ∧ z = .inl (.inl ((c, gridPos s (p, j')), s)) := by
  rcases z with (⟨⟨c, ab⟩, s⟩ | e) | (p | p)
  · obtain ⟨⟨p, j⟩, rfl⟩ := (gridPos s).surjective ab
    by_cases hj : (j : ℕ) = 0
    · exact .inl ⟨.inl (c, s), p, by simp [port, show j = ⟨0, p.pos⟩ from Fin.ext hj]⟩
    · exact .inr ⟨c, s, p, ⟨(j : ℕ) - 1, by omega⟩, j, by simp; omega, rfl⟩
  · exact e.elim
  · exact .inl ⟨.inr 0, p, by simp [port]⟩
  · exact .inl ⟨.inr 1, p.rev, by simp [port]⟩

theorem cableStep_involutive : Function.Involutive (K.cableStep N) := fun z => by
  rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', h, rfl⟩
  · rw [cableStep_port, cableStep_port, K.edge_edge, Fin.rev_rev]
  · rw [K.cableStep_inner c s p j j' h, K.cableStep_inner' c s p j j' h]

theorem port_injective {x y : (Fin K.numCrossings × Fin 4) ⊕ Fin 2} {p q : Fin N}
    (h : K.port x p = K.port y q) : x = y ∧ p = q := by
  rcases x with ⟨c, s⟩ | e <;> rcases y with ⟨d, t⟩ | e'
  · simp only [port, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    exact ⟨rfl, congrArg Prod.fst ((gridPos s).injective h)⟩
  · simp [port] at h
  · simp [port] at h
  · fin_cases e <;> fin_cases e' <;> simp [port] at h ⊢ <;> exact h

theorem cableStep_ne (z : K.CablePoint N) : K.cableStep N z ≠ z := fun hz => by
  rcases K.cases_cablePoint z with ⟨x, p, rfl⟩ | ⟨c, s, p, j, j', h, rfl⟩
  · rw [cableStep_port] at hz
    exact K.edge_ne x (K.port_injective hz).1
  · rw [K.cableStep_inner c s p j j' h] at hz
    simp at hz

/-- The edges of the cable. -/
def cableEdge (N : ℕ) : Equiv.Perm (K.CablePoint N) :=
  (K.cableStep_involutive).toPerm

@[simp]
theorem cableEdge_apply (z : K.CablePoint N) : K.cableEdge N z = K.cableStep N z := rfl

variable {R : Type*} [CommRing R] (a b d : R)

/-- The state sum of the cable as a linear function of what fills the box at the cut. -/
def eval (N : ℕ) : (TLCat.of d N ⟶ TLCat.of d N) →ₗ[R] R :=
  BoxSum.boxEval a b d (K.cableEdge N) ∅ id

end CutDiagram

end Canon
