/-
Small trivalent ribbon graphs: the two theta graphs, the dumbbell, the tetrahedron and a
disconnected graph, with their numbers of vertices and of holes.
-/
import Canon.FockGoncharov.RibbonGraph
import Canon.Lemmas.FockGoncharov.Cycles
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Small trivalent ribbon graphs

This file contains the trivalent ribbon graphs with two vertices and one with four vertices, as
examples for the theory of 3-graphs, and two general facts used to handle them.

## Main results

* `FockGoncharov.card_quotient_sameCycle_eq_of_semiconj`: a bijection that intertwines two
  permutations matches their cycles.
* `FockGoncharov.TrivalentRibbonGraph.isConnected_of_forall_exists_pow`: a criterion for
  connectedness that can be checked by enumeration.
* `FockGoncharov.TrivalentRibbonGraph.planarTheta`, `twistedTheta`, `dumbbell`, `tetrahedron`,
  `twoThetas`: the examples, with `*_isConnected`, `*_card_vertex` and `*_card_hole`.
* `FockGoncharov.TrivalentRibbonGraph.exists_equiv_of_fin_three`: a trivalent ribbon graph with
  three edges is the planar theta graph, the twisted theta graph or the dumbbell, up to a
  bijection of the half-edges that respects the edges and the rotations.
-/

namespace FockGoncharov

section Semiconj

variable {α β : Type*}

/-- A bijection `f` with `f ∘ σ = τ ∘ f` intertwines all powers of the two permutations. -/
theorem apply_zpow_of_semiconj (f : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ a, f (σ a) = τ (f a)) (i : ℤ) (a : α) : f ((σ ^ i) a) = (τ ^ i) (f a) := by
  have hτ : τ = f.permCongr σ := by
    ext b
    rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
  have hpow : τ ^ i = f.permCongr (σ ^ i) := by
    rw [hτ]
    exact (map_zpow (Equiv.permCongrHom f) σ i).symm
  rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- A bijection `f` with `f ∘ σ = τ ∘ f` carries the cycles of `σ` to the cycles of `τ`. -/
theorem sameCycle_iff_of_semiconj (f : α ≃ β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ a, f (σ a) = τ (f a)) (a b : α) : τ.SameCycle (f a) (f b) ↔ σ.SameCycle a b := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, f.injective (by rw [apply_zpow_of_semiconj f σ τ h, hi])⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (apply_zpow_of_semiconj f σ τ h i a).symm⟩

/-- Two permutations that are intertwined by a bijection have the same number of cycles. -/
theorem card_quotient_sameCycle_eq_of_semiconj (f : α ≃ β) (σ : Equiv.Perm α)
    (τ : Equiv.Perm β) (h : ∀ a, f (σ a) = τ (f a)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) :=
  Nat.card_congr (Quotient.congr f fun a b => (sameCycle_iff_of_semiconj f σ τ h a b).symm)

end Semiconj

namespace TrivalentRibbonGraph

section Connected

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- A step of the relation that defines connectedness can be undone by steps of the relation. -/
theorem reflTransGen_symm {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d' d := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | rfl
    · exact .tail (.single (.inl rfl)) (.inl (Γ.rot_rot_rot b).symm)
    · refine .single (.inr ?_)
      rcases b with ⟨e, _ | _⟩ <;> rfl

/-- A trivalent ribbon graph is connected when each of its half-edges is obtained from one
half-edge `d₀` by rotating at the vertex of `d₀`, passing or not to the other half-edge of the
edge, and rotating again: the vertex of `d₀` is then joined by an edge to every other vertex. -/
theorem isConnected_of_forall_exists_pow (d₀ : E × Bool)
    (h : ∀ d, ∃ i j k : ℕ, (Γ.rot ^ k) ((otherEnd ^ j) ((Γ.rot ^ i) d₀)) = d) :
    Γ.IsConnected := by
  have hrot : ∀ (n : ℕ) (d : E × Bool),
      Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((Γ.rot ^ n) d) := by
    intro n
    induction n with
    | zero => exact fun d => .refl
    | succ n ih => exact fun d => (ih d).tail (.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))
  have hend : ∀ (n : ℕ) (d : E × Bool),
      Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((otherEnd ^ n) d) := by
    intro n
    induction n with
    | zero => exact fun d => .refl
    | succ n ih => exact fun d => (ih d).tail (.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))
  have key : ∀ d, Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d₀ d := by
    intro d
    obtain ⟨i, j, k, rfl⟩ := h d
    exact ((hrot i d₀).trans (hend j _)).trans (hrot k _)
  exact ⟨⟨d₀.1⟩, fun d d' => (Γ.reflTransGen_symm (key d)).trans (key d')⟩

end Connected

/-! ### The theta graphs -/

/-- The theta graph drawn in the plane: three edges `0, 1, 2` join two vertices, the half-edges
`(e, false)` lie at one vertex with the cyclic order `0, 1, 2` and the half-edges `(e, true)` at
the other vertex with the opposite cyclic order `0, 2, 1`. -/
def planarTheta : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := fun d => (if d.2 then d.1 - 1 else d.1 + 1, d.2)
      invFun := fun d => (if d.2 then d.1 + 1 else d.1 - 1, d.2)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The twisted theta graph: three edges `0, 1, 2` join two vertices, with the same cyclic order
`0, 1, 2` of the edges at both vertices. It is the planar theta graph with the cyclic order at
one vertex reversed, and it cannot be drawn in the plane with counterclockwise cyclic orders. -/
def twistedTheta : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := fun d => (d.1 + 1, d.2)
      invFun := fun d => (d.1 - 1, d.2)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The rotation of the dumbbell graph. -/
def dumbbellRot : Fin 3 × Bool → Fin 3 × Bool
  | (0, false) => (0, true)
  | (0, true) => (1, false)
  | (1, false) => (0, false)
  | (2, false) => (2, true)
  | (2, true) => (1, true)
  | (1, true) => (2, false)

/-- The dumbbell graph: the edges `0` and `2` are loops at the two vertices, and the edge `1`
joins the two vertices. The half-edges at the vertices are, in their cyclic order,
`(0, false), (0, true), (1, false)` and `(2, false), (2, true), (1, true)`. -/
def dumbbell : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := dumbbellRot
      invFun := fun d => dumbbellRot (dumbbellRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The rotation of the tetrahedron graph. -/
def tetrahedronRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (1, false)
  | (1, false) => (2, false)
  | (2, false) => (0, false)
  | (3, false) => (0, true)
  | (0, true) => (5, true)
  | (5, true) => (3, false)
  | (4, false) => (1, true)
  | (1, true) => (3, true)
  | (3, true) => (4, false)
  | (5, false) => (2, true)
  | (2, true) => (4, true)
  | (4, true) => (5, false)

/-- The tetrahedron graph drawn in the plane, the complete graph on four vertices: the edges
`0, 1, 2` join a central vertex to the corners `1, 2, 3` of a triangle around it, and the edges
`3, 4, 5` are the sides of the triangle from corner `1` to `2`, from `2` to `3` and from `3` to
`1`. The half-edge `(e, false)` lies at the first named vertex of the edge `e` and `(e, true)`
at the second; the cyclic orders are counterclockwise. -/
def tetrahedron : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := tetrahedronRot
      invFun := fun d => tetrahedronRot (tetrahedronRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The vertex of each half-edge of the tetrahedron graph, `0` being the central vertex. -/
def tetrahedronVertex : Fin 6 × Bool → Fin 4
  | (0, false) => 0
  | (1, false) => 0
  | (2, false) => 0
  | (3, false) => 1
  | (0, true) => 1
  | (5, true) => 1
  | (4, false) => 2
  | (1, true) => 2
  | (3, true) => 2
  | (5, false) => 3
  | (2, true) => 3
  | (4, true) => 3

/-- The disjoint union of two twisted theta graphs, on the edges `0, 1, 2` and `3, 4, 5`. -/
def twoThetas : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := fun d => (if d.1 = 2 then 0 else if d.1 = 5 then 3 else d.1 + 1, d.2)
      invFun := fun d => (if d.1 = 0 then 2 else if d.1 = 3 then 5 else d.1 - 1, d.2)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-! ### Connectedness -/

/-- The planar theta graph is connected. -/
theorem planarTheta_isConnected : planarTheta.IsConnected := by
  refine isConnected_of_forall_exists_pow planarTheta (0, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
      (planarTheta.rot ^ k) ((otherEnd ^ j) ((planarTheta.rot ^ i) (0, false))) = d := by decide
  obtain ⟨i, -, j, -, k, -, h⟩ := h d
  exact ⟨i, j, k, h⟩

/-- The twisted theta graph is connected. -/
theorem twistedTheta_isConnected : twistedTheta.IsConnected := by
  refine isConnected_of_forall_exists_pow twistedTheta (0, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
      (twistedTheta.rot ^ k) ((otherEnd ^ j) ((twistedTheta.rot ^ i) (0, false))) = d := by
    decide
  obtain ⟨i, -, j, -, k, -, h⟩ := h d
  exact ⟨i, j, k, h⟩

/-- The dumbbell graph is connected. -/
theorem dumbbell_isConnected : dumbbell.IsConnected := by
  refine isConnected_of_forall_exists_pow dumbbell (1, false) fun d => ?_
  have h : ∀ d : Fin 3 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
      (dumbbell.rot ^ k) ((otherEnd ^ j) ((dumbbell.rot ^ i) (1, false))) = d := by decide
  obtain ⟨i, -, j, -, k, -, h⟩ := h d
  exact ⟨i, j, k, h⟩

/-- The tetrahedron graph is connected. -/
theorem tetrahedron_isConnected : tetrahedron.IsConnected := by
  refine isConnected_of_forall_exists_pow tetrahedron (0, false) fun d => ?_
  have h : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
      (tetrahedron.rot ^ k) ((otherEnd ^ j) ((tetrahedron.rot ^ i) (0, false))) = d := by decide
  obtain ⟨i, -, j, -, k, -, h⟩ := h d
  exact ⟨i, j, k, h⟩

/-- The disjoint union of two theta graphs is not connected: the half-edges of the edges
`0, 1, 2` are closed under the rotation and under passing to the other half-edge of an edge. -/
theorem not_twoThetas_isConnected : ¬twoThetas.IsConnected := by
  intro h
  have key : ∀ d d' : Fin 6 × Bool,
      Relation.ReflTransGen (fun a b => b = twoThetas.rot a ∨ b = otherEnd a) d d' →
        d.1 < 3 → d'.1 < 3 := by
    intro d d' hdd'
    induction hdd' with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hd
      have hb := ih hd
      have hstep : ∀ b : Fin 6 × Bool, b.1 < 3 →
          (twoThetas.rot b).1 < 3 ∧ (otherEnd b).1 < 3 := by decide
      rcases hbc with rfl | rfl
      · exact (hstep b hb).1
      · exact (hstep b hb).2
  exact absurd (key (0, false) (3, false) (h.2 _ _) (by decide)) (by decide)

/-! ### Vertices and holes -/

/-- The planar theta graph has two vertices. -/
theorem planarTheta_card_vertex :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid planarTheta.rot)) = 2 :=
  card_quotient_sameCycle planarTheta.rot (fun d => if d.2 then 1 else 0) (by decide)
    (by decide) fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then (1 : Fin 2) else 0) = (if b.2 then (1 : Fin 2) else 0) →
            ∃ m, m < 3 ∧ (planarTheta.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩

/-- The twisted theta graph has two vertices. -/
theorem twistedTheta_card_vertex :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid twistedTheta.rot)) = 2 :=
  card_quotient_sameCycle twistedTheta.rot (fun d => if d.2 then 1 else 0) (by decide)
    (by decide) fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then (1 : Fin 2) else 0) = (if b.2 then (1 : Fin 2) else 0) →
            ∃ m, m < 3 ∧ (twistedTheta.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩

/-- The dumbbell graph has two vertices. -/
theorem dumbbell_card_vertex :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid dumbbell.rot)) = 2 :=
  card_quotient_sameCycle dumbbell.rot
    (fun d => if d = (0, false) ∨ d = (0, true) ∨ d = (1, false) then 0 else 1) (by decide)
    (by decide) fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a = (0, false) ∨ a = (0, true) ∨ a = (1, false) then (0 : Fin 2) else 1) =
              (if b = (0, false) ∨ b = (0, true) ∨ b = (1, false) then (0 : Fin 2) else 1) →
            ∃ m, m < 3 ∧ (dumbbell.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩

/-- The tetrahedron graph has four vertices. -/
theorem tetrahedron_card_vertex :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid tetrahedron.rot)) = 4 :=
  card_quotient_sameCycle tetrahedron.rot tetrahedronVertex (by decide) (by decide)
    fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, tetrahedronVertex a = tetrahedronVertex b →
          ∃ m, m < 3 ∧ (tetrahedron.rot ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩

/-- The planar theta graph has three holes: its surface is the sphere with three holes. -/
theorem planarTheta_card_hole : Nat.card planarTheta.Hole = 3 :=
  card_quotient_sameCycle planarTheta.left (fun d => if d.2 then d.1 - 1 else d.1) (by decide)
    (by decide) fun a b hab => by
      have h : ∀ a b : Fin 3 × Bool,
          (if a.2 then a.1 - 1 else a.1) = (if b.2 then b.1 - 1 else b.1) →
            ∃ m, m < 2 ∧ (planarTheta.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩

/-- The twisted theta graph has one hole: its surface is the torus with one hole. -/
theorem twistedTheta_card_hole : Nat.card twistedTheta.Hole = 1 :=
  card_quotient_sameCycle twistedTheta.left (fun _ => 0) (fun _ => rfl)
    (fun i => ⟨(0, false), Subsingleton.elim _ _⟩) fun a b _ => by
      have h : ∀ a b : Fin 3 × Bool, ∃ m, m < 6 ∧ (twistedTheta.left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b
      exact ⟨m, hm⟩

/-! ### The trivalent ribbon graphs with three edges -/

/-- The bijection of the half-edges of three edges that permutes the edges by `π` and exchanges
the two half-edges of each edge `e` with `ε e = true`. -/
def halfEdgeEquiv (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) : Equiv.Perm (Fin 3 × Bool) where
  toFun d := (π d.1, xor d.2 (ε d.1))
  invFun d := (π.symm d.1, xor d.2 (ε (π.symm d.1)))
  left_inv d := by
    rcases d with ⟨e, b⟩
    simp
  right_inv d := by
    rcases d with ⟨e, b⟩
    simp

/-- The bijection `halfEdgeEquiv π ε` sends the two half-edges of an edge to the two half-edges
of an edge. -/
theorem halfEdgeEquiv_otherEnd (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (d : Fin 3 × Bool) :
    halfEdgeEquiv π ε (otherEnd d) = otherEnd (halfEdgeEquiv π ε d) := by
  rcases d with ⟨e, b⟩
  change (π e, xor (!b) (ε e)) = (π e, !(xor b (ε e)))
  cases b <;> cases ε e <;> rfl

set_option maxRecDepth 100000 in
/-- The trivalent ribbon graphs with three edges, by enumeration: a permutation of the six
half-edges of order three without fixed points is carried to the rotation of the planar theta
graph, of the twisted theta graph or of the dumbbell by a bijection `halfEdgeEquiv π ε`. -/
theorem exists_halfEdgeEquiv_semiconj : ∀ σ : Equiv.Perm (Fin 3 × Bool),
    (∀ d, σ (σ (σ d)) = d) → (∀ d, σ d ≠ d) →
    ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
      (∀ d : Fin 3 × Bool, (π (σ d).1, xor (σ d).2 (ε (σ d).1)) =
        planarTheta.rot (π d.1, xor d.2 (ε d.1))) ∨
      (∀ d : Fin 3 × Bool, (π (σ d).1, xor (σ d).2 (ε (σ d).1)) =
        twistedTheta.rot (π d.1, xor d.2 (ε d.1))) ∨
      (∀ d : Fin 3 × Bool, (π (σ d).1, xor (σ d).2 (ε (σ d).1)) =
        dumbbell.rot (π d.1, xor d.2 (ε d.1))) := by
  decide +kernel

/-- Every trivalent ribbon graph with three edges is the planar theta graph, the twisted theta
graph or the dumbbell, up to a bijection of the half-edges that respects the edges and the
rotations. -/
theorem exists_equiv_of_fin_three (Γ : TrivalentRibbonGraph (Fin 3)) :
    ∃ f : Equiv.Perm (Fin 3 × Bool), (∀ d, f (otherEnd d) = otherEnd (f d)) ∧
      ((∀ d, f (Γ.rot d) = planarTheta.rot (f d)) ∨ (∀ d, f (Γ.rot d) = twistedTheta.rot (f d)) ∨
        ∀ d, f (Γ.rot d) = dumbbell.rot (f d)) := by
  obtain ⟨π, ε, h⟩ := exists_halfEdgeEquiv_semiconj Γ.rot Γ.rot_rot_rot Γ.rot_ne
  exact ⟨halfEdgeEquiv π ε, halfEdgeEquiv_otherEnd π ε, h⟩

end TrivalentRibbonGraph

end FockGoncharov
