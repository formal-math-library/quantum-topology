/-
The graphs obtained from two tetrahedron graphs by deleting a vertex of each and joining the
free ends, and the rotations of the tetrahedron graph.
-/
import Canon.Lemmas.RibbonThreeGraph.ThetaGluing

/-!
# Joining two tetrahedron graphs at a vertex

Deleting the central vertex from each of two tetrahedron graphs leaves two triangles with a free
end at each corner. Joining the free ends through a permutation `σ` of `Fin 3` gives a graph
with six vertices and nine edges, `tetrahedronGluing σ`, a prism over a triangle.

## Main results

* `FockGoncharov.TrivalentRibbonGraph.tetrahedronGluing`, `tetrahedronGluingMap`: the graph and
  the map from its half-edges to the half-edges of the two tetrahedron graphs, with the
  properties that make it a joining at the two central vertices.
* `FockGoncharov.TrivalentRibbonGraph.tetrahedronGluing_isConnected`,
  `tetrahedronGluing_card_vertex`: the graph is connected and has six vertices.
* `FockGoncharov.TrivalentRibbonGraph.tetrahedronTurn`, `tetrahedronFlip`: two rotations of the
  tetrahedron graph, which carry the central vertex to every vertex.
-/

namespace FockGoncharov.TrivalentRibbonGraph

section Connected

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- Rotating at a vertex is a path in the graph. -/
theorem reflTransGen_rot_pow (n : ℕ) (d : E × Bool) :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((Γ.rot ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- Passing to the other half-edge of an edge, or not, is a path in the graph. -/
theorem reflTransGen_otherEnd_pow (n : ℕ) (d : E × Bool) :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((otherEnd ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- A trivalent ribbon graph is connected when each of its half-edges is obtained from one
half-edge `d₀` by rotating, passing or not to the other half-edge of the edge, rotating, passing
or not to the other half-edge of the edge, and rotating again: every vertex is then joined to
the vertex of `d₀` by a path of at most two edges. -/
theorem isConnected_of_forall_exists_pow_pow (d₀ : E × Bool)
    (h : ∀ d, ∃ i j k l m : ℕ,
      (Γ.rot ^ m) ((otherEnd ^ l) ((Γ.rot ^ k) ((otherEnd ^ j) ((Γ.rot ^ i) d₀)))) = d) :
    Γ.IsConnected := by
  have key : ∀ d, Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d₀ d := by
    intro d
    obtain ⟨i, j, k, l, m, rfl⟩ := h d
    exact ((((Γ.reflTransGen_rot_pow i d₀).trans (Γ.reflTransGen_otherEnd_pow j _)).trans
      (Γ.reflTransGen_rot_pow k _)).trans (Γ.reflTransGen_otherEnd_pow l _)).trans
      (Γ.reflTransGen_rot_pow m _)
  exact ⟨⟨d₀.1⟩, fun d d' => (Γ.reflTransGen_symm (key d)).trans (key d')⟩

end Connected

/-! ### The joined graph -/

/-- The map from the half-edges of the graph obtained by joining two tetrahedron graphs through
`σ` to the half-edges of the two tetrahedron graphs. The edges `0, 1, 2` are the sides `3, 4, 5`
of the triangle of the first graph, the edges `3, 4, 5` are the sides of the triangle of the
second graph, and the edge `6 + i` joins the free end `(i, true)` of the first graph to the free
end `(σ i, true)` of the second. -/
def tetrahedronGluingMap (σ : Equiv.Perm (Fin 3)) (h : Fin 9 × Bool) :
    (Fin 6 × Bool) ⊕ (Fin 6 × Bool) :=
  if h3 : h.1.val < 3 then .inl (⟨h.1.val + 3, by omega⟩, h.2)
  else if h6 : h.1.val < 6 then .inr (⟨h.1.val, h6⟩, h.2)
  else if h.2 then .inr (Fin.castLE (by decide) (σ ⟨h.1.val - 6, by omega⟩), true)
  else .inl (⟨h.1.val - 6, by omega⟩, true)

/-- A left inverse of `tetrahedronGluingMap σ`. -/
def tetrahedronGluingInv (σ : Equiv.Perm (Fin 3)) :
    (Fin 6 × Bool) ⊕ (Fin 6 × Bool) → Fin 9 × Bool
  | .inl (e, b) =>
    if h : e.val < 3 then (⟨e.val + 6, by omega⟩, false) else (⟨e.val - 3, by omega⟩, b)
  | .inr (e, b) =>
    if h : e.val < 3 then (⟨(σ.symm ⟨e.val, h⟩).val + 6, by omega⟩, true)
    else (⟨e.val, by omega⟩, b)

/-- The rotation of the graph obtained by joining two tetrahedron graphs through `σ`: the
rotations of the two tetrahedron graphs, carried over by `tetrahedronGluingMap σ`. -/
def tetrahedronGluingRot (σ : Equiv.Perm (Fin 3)) (h : Fin 9 × Bool) : Fin 9 × Bool :=
  tetrahedronGluingInv σ (Sum.map tetrahedronRot tetrahedronRot (tetrahedronGluingMap σ h))

/-- Applying the rotation of the joined graph three times gives the identity. -/
theorem tetrahedronGluingRot_cube : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 9 × Bool),
    tetrahedronGluingRot σ (tetrahedronGluingRot σ (tetrahedronGluingRot σ d)) = d := by
  decide +kernel

/-- The rotation of the joined graph fixes no half-edge. -/
theorem tetrahedronGluingRot_ne : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 9 × Bool),
    tetrahedronGluingRot σ d ≠ d := by
  decide +kernel

/-- The graph obtained from two tetrahedron graphs by deleting the central vertex of each and
joining the free ends through the permutation `σ`: two triangles, with edges `0, 1, 2` and
`3, 4, 5`, and three edges `6, 7, 8` from the corners of the first triangle to the corners of
the second, the edge `6 + i` joining the free end `i` of the first graph to the free end `σ i`
of the second. -/
def tetrahedronGluing (σ : Equiv.Perm (Fin 3)) : TrivalentRibbonGraph (Fin 9) where
  rot :=
    { toFun := tetrahedronGluingRot σ
      invFun := fun d => tetrahedronGluingRot σ (tetrahedronGluingRot σ d)
      left_inv := fun d => tetrahedronGluingRot_cube σ d
      right_inv := fun d => tetrahedronGluingRot_cube σ d }
  rot_rot_rot := tetrahedronGluingRot_cube σ
  rot_ne := tetrahedronGluingRot_ne σ

/-- The map from the half-edges of the joined graph to the half-edges of the two tetrahedron
graphs is injective. -/
theorem tetrahedronGluingMap_injective : ∀ σ : Equiv.Perm (Fin 3),
    Function.Injective (tetrahedronGluingMap σ) := by
  decide +kernel

/-- A half-edge of the first tetrahedron graph is in the image of the joining map exactly when
it does not lie at the central vertex. -/
theorem exists_tetrahedronGluingMap_eq_inl : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 6 × Bool),
    (∃ h, tetrahedronGluingMap σ h = .inl a) ↔
      ¬(a = (0, false) ∨ a = tetrahedron.rot (0, false) ∨
        a = tetrahedron.rot (tetrahedron.rot (0, false))) := by
  decide +kernel

/-- A half-edge of the second tetrahedron graph is in the image of the joining map exactly when
it does not lie at the central vertex. -/
theorem exists_tetrahedronGluingMap_eq_inr : ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 6 × Bool),
    (∃ h, tetrahedronGluingMap σ h = .inr b) ↔
      ¬(b = (0, false) ∨ b = tetrahedron.rot (0, false) ∨
        b = tetrahedron.rot (tetrahedron.rot (0, false))) := by
  decide +kernel

/-- The joining map takes the rotation of the joined graph to the rotation of the tetrahedron
graph on each of the two summands. -/
theorem tetrahedronGluingMap_rot : ∀ (σ : Equiv.Perm (Fin 3)) (h : Fin 9 × Bool),
    tetrahedronGluingMap σ ((tetrahedronGluing σ).rot h) =
      Sum.map tetrahedron.rot tetrahedron.rot (tetrahedronGluingMap σ h) := by
  decide +kernel

/-- The joining map takes the two ends of an edge of the joined graph to the two ends of an edge
of one of the two tetrahedron graphs or, for some `i`, to the other ends of the `i`-th half-edge
at the central vertex of the first graph and of the `σ i`-th half-edge at the central vertex of
the second. -/
theorem tetrahedronGluingMap_otherEnd : ∀ (σ : Equiv.Perm (Fin 3)) (h : Fin 9 × Bool),
    (∃ a, tetrahedronGluingMap σ h = .inl a ∧
      tetrahedronGluingMap σ (otherEnd h) = .inl (otherEnd a)) ∨
    (∃ b, tetrahedronGluingMap σ h = .inr b ∧
      tetrahedronGluingMap σ (otherEnd h) = .inr (otherEnd b)) ∨
    (∃ i : Fin 3,
      tetrahedronGluingMap σ h = .inl (otherEnd ((tetrahedron.rot ^ (i : ℕ)) (0, false))) ∧
      tetrahedronGluingMap σ (otherEnd h) =
        .inr (otherEnd ((tetrahedron.rot ^ (σ i : ℕ)) (0, false)))) ∨
    ∃ i : Fin 3,
      tetrahedronGluingMap σ h = .inr (otherEnd ((tetrahedron.rot ^ (σ i : ℕ)) (0, false))) ∧
      tetrahedronGluingMap σ (otherEnd h) =
        .inl (otherEnd ((tetrahedron.rot ^ (i : ℕ)) (0, false))) := by
  decide +kernel

/-- The graph obtained by joining two tetrahedron graphs is connected. -/
theorem tetrahedronGluing_isConnected (σ : Equiv.Perm (Fin 3)) :
    (tetrahedronGluing σ).IsConnected := by
  refine isConnected_of_forall_exists_pow_pow (tetrahedronGluing σ) (0, false) fun d => ?_
  have h : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 9 × Bool), ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
      ∃ l, l < 2 ∧ ∃ m, m < 3 ∧
      ((tetrahedronGluing σ).rot ^ m) ((otherEnd ^ l) (((tetrahedronGluing σ).rot ^ k)
        ((otherEnd ^ j) (((tetrahedronGluing σ).rot ^ i) (0, false))))) = d := by
    decide +kernel
  obtain ⟨i, -, j, -, k, -, l, -, m, -, h⟩ := h σ d
  exact ⟨i, j, k, l, m, h⟩

/-- The vertex of each half-edge of the joined graph: `0, 1, 2` are the corners of the first
triangle and `3, 4, 5` the corners of the second. -/
def tetrahedronGluingVertex (σ : Equiv.Perm (Fin 3)) (h : Fin 9 × Bool) : Fin 6 :=
  match tetrahedronGluingMap σ h with
  | .inl a => ⟨(tetrahedronVertex a).val - 1, by omega⟩
  | .inr b => ⟨(tetrahedronVertex b).val + 2, by omega⟩

/-- The graph obtained by joining two tetrahedron graphs has six vertices. -/
theorem tetrahedronGluing_card_vertex (σ : Equiv.Perm (Fin 3)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (tetrahedronGluing σ).rot)) = 6 := by
  have h1 : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 9 × Bool),
      tetrahedronGluingVertex σ ((tetrahedronGluing σ).rot a) = tetrahedronGluingVertex σ a := by
    decide +kernel
  have h2 : ∀ σ : Equiv.Perm (Fin 3), Function.Surjective (tetrahedronGluingVertex σ) := by
    decide +kernel
  have h3 : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Fin 9 × Bool),
      tetrahedronGluingVertex σ a = tetrahedronGluingVertex σ b →
        ∃ m, m < 3 ∧ ((tetrahedronGluing σ).rot ^ m) a = b := by
    decide +kernel
  refine card_quotient_sameCycle _ (tetrahedronGluingVertex σ) (h1 σ) (h2 σ) fun a b hab => ?_
  obtain ⟨m, -, hm⟩ := h3 σ a b hab
  exact ⟨m, hm⟩

/-! ### Rotations of the tetrahedron graph -/

/-- The turn of the tetrahedron graph about its central vertex: the spokes `0, 1, 2` and the
sides `3, 4, 5` move on by one place. -/
def tetrahedronTurnFun (d : Fin 6 × Bool) : Fin 6 × Bool :=
  (if d.1.val < 3 then ⟨(d.1.val + 1) % 3, by omega⟩ else ⟨(d.1.val - 2) % 3 + 3, by omega⟩, d.2)

/-- The half-turn of the tetrahedron graph that exchanges the two ends of the spoke `0` and the
two ends of the opposite side `4`. -/
def tetrahedronFlipFun : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (0, true)
  | (0, true) => (0, false)
  | (4, false) => (4, true)
  | (4, true) => (4, false)
  | (1, false) => (5, true)
  | (5, true) => (1, false)
  | (1, true) => (5, false)
  | (5, false) => (1, true)
  | (2, false) => (3, false)
  | (3, false) => (2, false)
  | (2, true) => (3, true)
  | (3, true) => (2, true)

/-- The turn of the tetrahedron graph about its central vertex, as a permutation of the
half-edges. -/
def tetrahedronTurn : Equiv.Perm (Fin 6 × Bool) where
  toFun := tetrahedronTurnFun
  invFun := fun d => tetrahedronTurnFun (tetrahedronTurnFun d)
  left_inv := by decide
  right_inv := by decide

/-- The half-turn of the tetrahedron graph about the spoke `0`, as a permutation of the
half-edges. -/
def tetrahedronFlip : Equiv.Perm (Fin 6 × Bool) where
  toFun := tetrahedronFlipFun
  invFun := tetrahedronFlipFun
  left_inv := by decide
  right_inv := by decide

/-- The turn respects the edges and the rotation of the tetrahedron graph. -/
theorem tetrahedronTurn_spec : ∀ d : Fin 6 × Bool,
    tetrahedronTurn (otherEnd d) = otherEnd (tetrahedronTurn d) ∧
      tetrahedronTurn (tetrahedron.rot d) = tetrahedron.rot (tetrahedronTurn d) := by
  decide

/-- The half-turn respects the edges and the rotation of the tetrahedron graph. -/
theorem tetrahedronFlip_spec : ∀ d : Fin 6 × Bool,
    tetrahedronFlip (otherEnd d) = otherEnd (tetrahedronFlip d) ∧
      tetrahedronFlip (tetrahedron.rot d) = tetrahedron.rot (tetrahedronFlip d) := by
  decide

/-- Every half-edge of the tetrahedron graph lies at the vertex to which the central vertex is
carried by the half-turn followed by some number of turns, or at the central vertex. -/
theorem tetrahedron_exists_turn_flip : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧
    (tetrahedron.rot ^ k) ((tetrahedronTurn ^ i) ((tetrahedronFlip ^ j) (0, false))) = d := by
  decide

end FockGoncharov.TrivalentRibbonGraph
