/-
Trivalent ribbon graphs with four vertices made from two theta graphs, as examples for the edge
product of 3-graphs.
-/
import Canon.Lemmas.RibbonThreeGraph.Examples

/-!
# Examples for the edge product of 3-graphs

* `FockGoncharov.TrivalentRibbonGraph.isConnected_of_forall_exists_pow_pow`: a criterion for
  connectedness of a trivalent ribbon graph by paths through two edges.
* `FockGoncharov.TrivalentRibbonGraph.necklace`: the necklace with two bubbles, the planar theta
  graph inserted into an edge of the planar theta graph.
* `FockGoncharov.TrivalentRibbonGraph.bubbleDumbbell`: the dumbbell with a bubble inserted into
  its bridge.
* `FockGoncharov.TrivalentRibbonGraph.thetaThetaEquiv`: a bijection from the half-edges of two
  graphs with three edges onto the half-edges of a graph with six edges.
-/

namespace FockGoncharov.TrivalentRibbonGraph

section Connected

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- Rotating at a vertex stays within the relation that defines connectedness. -/
theorem reflTransGen_rot_pow (n : ℕ) (d : E × Bool) :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((Γ.rot ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- Passing to the other half-edge of an edge stays within the relation that defines
connectedness. -/
theorem reflTransGen_otherEnd_pow (n : ℕ) (d : E × Bool) :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ b = otherEnd a) d ((otherEnd ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inr (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- A trivalent ribbon graph is connected when each of its half-edges is reached from one
half-edge `d₀` by a path through at most two edges: rotate, pass or not to the other half-edge
of the edge, rotate, pass or not to the other half-edge, and rotate. -/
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

/-- The rotation of the necklace with two bubbles. -/
def necklaceRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (1, false)
  | (1, false) => (2, false)
  | (2, false) => (0, false)
  | (3, false) => (2, true)
  | (2, true) => (1, true)
  | (1, true) => (3, false)
  | (0, true) => (4, false)
  | (4, false) => (5, false)
  | (5, false) => (0, true)
  | (3, true) => (5, true)
  | (5, true) => (4, true)
  | (4, true) => (3, true)

/-- The necklace with two bubbles: four vertices on a circle, joined alternately by a double
edge, a bubble, and by a single edge. The edges `1, 2` form one bubble and the edges `4, 5` the
other, the edges `0` and `3` join the two bubbles. It is the planar theta graph with a bubble
inserted into an edge, drawn in the plane. -/
def necklace : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := necklaceRot
      invFun := fun d => necklaceRot (necklaceRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The rotation of the dumbbell with a bubble in its bridge. -/
def bubbleDumbbellRot : Fin 6 × Bool → Fin 6 × Bool
  | (0, false) => (1, false)
  | (1, false) => (2, false)
  | (2, false) => (0, false)
  | (3, false) => (2, true)
  | (2, true) => (1, true)
  | (1, true) => (3, false)
  | (0, true) => (4, false)
  | (4, false) => (4, true)
  | (4, true) => (0, true)
  | (3, true) => (5, false)
  | (5, false) => (5, true)
  | (5, true) => (3, true)

/-- The dumbbell with a bubble inserted into its bridge: the edges `1, 2` form a bubble, the
edges `4` and `5` are loops, the edge `0` joins the first loop to the bubble and the edge `3`
joins the bubble to the second loop. -/
def bubbleDumbbell : TrivalentRibbonGraph (Fin 6) where
  rot :=
    { toFun := bubbleDumbbellRot
      invFun := fun d => bubbleDumbbellRot (bubbleDumbbellRot d)
      left_inv := by decide
      right_inv := by decide }
  rot_rot_rot := by decide
  rot_ne := by decide

/-- The necklace with two bubbles is connected. -/
theorem necklace_isConnected : necklace.IsConnected := by
  refine isConnected_of_forall_exists_pow_pow necklace (0, false) fun d => ?_
  have h : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧ ∃ l, l < 2 ∧ ∃ m, m < 3 ∧
      (necklace.rot ^ m) ((otherEnd ^ l) ((necklace.rot ^ k) ((otherEnd ^ j)
        ((necklace.rot ^ i) (0, false))))) = d := by decide
  obtain ⟨i, -, j, -, k, -, l, -, m, -, h⟩ := h d
  exact ⟨i, j, k, l, m, h⟩

/-- The dumbbell with a bubble in its bridge is connected. -/
theorem bubbleDumbbell_isConnected : bubbleDumbbell.IsConnected := by
  refine isConnected_of_forall_exists_pow_pow bubbleDumbbell (0, false) fun d => ?_
  have h : ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ j, j < 2 ∧ ∃ k, k < 3 ∧ ∃ l, l < 2 ∧ ∃ m, m < 3 ∧
      (bubbleDumbbell.rot ^ m) ((otherEnd ^ l) ((bubbleDumbbell.rot ^ k) ((otherEnd ^ j)
        ((bubbleDumbbell.rot ^ i) (0, false))))) = d := by decide
  obtain ⟨i, -, j, -, k, -, l, -, m, -, h⟩ := h d
  exact ⟨i, j, k, l, m, h⟩

/-- The map underlying `thetaThetaEquiv`. -/
def thetaThetaMap : (Fin 3 × Bool) ⊕ (Fin 3 × Bool) → Fin 6 × Bool
  | .inl (0, false) => (0, false)
  | .inl (0, true) => (3, false)
  | .inl (1, b) => (1, b)
  | .inl (2, b) => (2, b)
  | .inr (0, false) => (0, true)
  | .inr (0, true) => (3, true)
  | .inr (1, b) => (4, b)
  | .inr (2, b) => (5, b)

/-- The inverse of the map underlying `thetaThetaEquiv`. -/
def thetaThetaInv : Fin 6 × Bool → (Fin 3 × Bool) ⊕ (Fin 3 × Bool)
  | (0, false) => .inl (0, false)
  | (3, false) => .inl (0, true)
  | (1, b) => .inl (1, b)
  | (2, b) => .inl (2, b)
  | (0, true) => .inr (0, false)
  | (3, true) => .inr (0, true)
  | (4, b) => .inr (1, b)
  | (5, b) => .inr (2, b)

/-- A bijection from the half-edges of two graphs with three edges onto the half-edges of a
graph with six edges. The edges `1, 2` of the first graph become the edges `1, 2`, the edges
`1, 2` of the second graph become the edges `4, 5`, and the four half-edges of the edges `0` of
the two graphs are regrouped: the new edge `0` consists of the half-edges `(0, false)` of the two
graphs, and the new edge `3` of their half-edges `(0, true)`. -/
def thetaThetaEquiv : (Fin 3 × Bool) ⊕ (Fin 3 × Bool) ≃ Fin 6 × Bool where
  toFun := thetaThetaMap
  invFun := thetaThetaInv
  left_inv := by decide
  right_inv := by decide

end FockGoncharov.TrivalentRibbonGraph
