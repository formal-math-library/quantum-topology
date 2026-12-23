/-
The graphs obtained from two planar theta graphs by deleting a vertex of each and joining the
free ends, and the bridges of the graphs with three edges.
-/
import Canon.Lemmas.RibbonThreeGraph.ThreeEdges

/-!
# Joining two theta graphs at a vertex

Deleting a vertex from each of two planar theta graphs leaves two vertices with three free ends
each. Joining the free ends through a permutation `σ` of `Fin 3` gives a graph with two
vertices and three edges, `thetaGluing σ`: the twisted theta graph if `σ` is a cyclic shift and
the planar theta graph otherwise.

## Main results

* `FockGoncharov.TrivalentRibbonGraph.thetaGluing`, `thetaGluingMap`: the graph and the map from
  its half-edges to the half-edges of the two theta graphs, with the properties that make it a
  joining at the vertices of any two half-edges.
* `FockGoncharov.TrivalentRibbonGraph.penrose_thetaGluing`: its cross product weight.
* `FockGoncharov.TrivalentRibbonGraph.sameCycle_planarTheta_iff`: the vertices of the planar
  theta graph.
* `FockGoncharov.TrivalentRibbonGraph.dumbbell_bridge`, `planarTheta_no_bridge`: the middle edge
  of the dumbbell is a bridge, and the planar theta graph has no bridge.
-/

namespace FockGoncharov.TrivalentRibbonGraph

/-- The rotation of the graph obtained by joining two planar theta graphs through `σ`. -/
def thetaGluingRot (σ : Equiv.Perm (Fin 3)) : Fin 3 × Bool → Fin 3 × Bool
  | (i, false) => (i - 1, false)
  | (i, true) => (σ.symm (σ i - 1), true)

/-- Applying the rotation of the joined graph three times gives the identity. -/
theorem thetaGluingRot_cube : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 × Bool),
    thetaGluingRot σ (thetaGluingRot σ (thetaGluingRot σ d)) = d := by
  decide +kernel

/-- The rotation of the joined graph fixes no half-edge. -/
theorem thetaGluingRot_ne : ∀ (σ : Equiv.Perm (Fin 3)) (d : Fin 3 × Bool),
    thetaGluingRot σ d ≠ d := by
  decide +kernel

/-- The graph obtained from two planar theta graphs by deleting a vertex of each and joining
the free ends through the permutation `σ`: the half-edges `(i, false)` are the free ends of the
first graph, the half-edges `(i, true)` those of the second, and the edge `i` joins the free
end `i` of the first graph to the free end `σ i` of the second. -/
def thetaGluing (σ : Equiv.Perm (Fin 3)) : TrivalentRibbonGraph (Fin 3) where
  rot :=
    { toFun := thetaGluingRot σ
      invFun := fun d => thetaGluingRot σ (thetaGluingRot σ d)
      left_inv := fun d => thetaGluingRot_cube σ d
      right_inv := fun d => thetaGluingRot_cube σ d }
  rot_rot_rot := thetaGluingRot_cube σ
  rot_ne := thetaGluingRot_ne σ

/-- The cross product weight of the graph obtained by joining two planar theta graphs. -/
theorem penrose_thetaGluing : ∀ σ : Equiv.Perm (Fin 3),
    (thetaGluing σ).penrose = if ∃ j : Fin 3, ∀ i, σ i = i + j then 6 else -6 := by
  decide +kernel

/-- The map from the half-edges of `thetaGluing σ` to the half-edges of the two planar theta
graphs, for the vertices of the half-edges `d₁` and `d₂`. -/
def thetaGluingMap (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3)) :
    Fin 3 × Bool → (Fin 3 × Bool) ⊕ (Fin 3 × Bool)
  | (i, false) => .inl (otherEnd ((planarTheta.rot ^ (i : ℕ)) d₁))
  | (i, true) => .inr (otherEnd ((planarTheta.rot ^ (σ i : ℕ)) d₂))

/-- The map from the half-edges of the joined graph to the half-edges of the two theta graphs is
injective. -/
theorem thetaGluingMap_injective : ∀ (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3)),
    Function.Injective (thetaGluingMap d₁ d₂ σ) := by
  decide +kernel

/-- A half-edge `a` of the first theta graph is in the image of the joining map exactly when it does
not lie at the vertex of `d₁`. -/
theorem exists_thetaGluingMap_eq_inl : ∀ (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 × Bool), (∃ h, thetaGluingMap d₁ d₂ σ h = .inl a) ↔ a.2 ≠ d₁.2 := by
  decide +kernel

/-- A half-edge `b` of the second theta graph is in the image of the joining map exactly when it
does not lie at the vertex of `d₂`. -/
theorem exists_thetaGluingMap_eq_inr : ∀ (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3))
    (b : Fin 3 × Bool), (∃ h, thetaGluingMap d₁ d₂ σ h = .inr b) ↔ b.2 ≠ d₂.2 := by
  decide +kernel

/-- The joining map commutes with the rotations: it takes the rotation of the joined graph to the
rotation of the planar theta graph on each of the two summands. -/
theorem thetaGluingMap_rot : ∀ (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3))
    (h : Fin 3 × Bool), thetaGluingMap d₁ d₂ σ ((thetaGluing σ).rot h) =
      Sum.map planarTheta.rot planarTheta.rot (thetaGluingMap d₁ d₂ σ h) := by
  decide +kernel

/-- The joining map takes the two ends of an edge of the joined graph either to the two ends of an
edge of one of the two theta graphs, or, for some `i`, to the other ends of the `i`-th half-edge at
the vertex of `d₁` and of the `σ i`-th half-edge at the vertex of `d₂`. -/
theorem thetaGluingMap_otherEnd : ∀ (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3))
    (h : Fin 3 × Bool),
    (∃ a, thetaGluingMap d₁ d₂ σ h = .inl a ∧
      thetaGluingMap d₁ d₂ σ (otherEnd h) = .inl (otherEnd a)) ∨
    (∃ b, thetaGluingMap d₁ d₂ σ h = .inr b ∧
      thetaGluingMap d₁ d₂ σ (otherEnd h) = .inr (otherEnd b)) ∨
    (∃ i : Fin 3, thetaGluingMap d₁ d₂ σ h = .inl (otherEnd ((planarTheta.rot ^ (i : ℕ)) d₁)) ∧
      thetaGluingMap d₁ d₂ σ (otherEnd h) =
        .inr (otherEnd ((planarTheta.rot ^ (σ i : ℕ)) d₂))) ∨
    ∃ i : Fin 3, thetaGluingMap d₁ d₂ σ h = .inr (otherEnd ((planarTheta.rot ^ (σ i : ℕ)) d₂)) ∧
      thetaGluingMap d₁ d₂ σ (otherEnd h) =
        .inl (otherEnd ((planarTheta.rot ^ (i : ℕ)) d₁)) := by
  rintro d₁ d₂ σ ⟨i, b⟩
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl⟩))

/-- Two half-edges of the planar theta graph lie at the same vertex exactly when their second
components agree. -/
theorem sameCycle_planarTheta_iff : ∀ d a : Fin 3 × Bool,
    planarTheta.rot.SameCycle d a ↔ a.2 = d.2 := by
  decide +kernel

/-! ### Bridges -/

/-- The middle edge of the dumbbell is a bridge: without it, the half-edges at one vertex cannot
be left. -/
theorem dumbbell_bridge : ¬∀ d d' : Fin 3 × Bool, Relation.ReflTransGen
    (fun a b => b = dumbbell.rot a ∨ (b = otherEnd a ∧ a.1 ≠ 1)) d d' := by
  intro h
  have step : ∀ a b : Fin 3 × Bool, (b = dumbbell.rot a ∨ (b = otherEnd a ∧ a.1 ≠ 1)) →
      (a.1 = 0 ∨ a = (1, false)) → (b.1 = 0 ∨ b = (1, false)) := by decide
  have key : ∀ d d' : Fin 3 × Bool, Relation.ReflTransGen
      (fun a b => b = dumbbell.rot a ∨ (b = otherEnd a ∧ a.1 ≠ 1)) d d' →
      (d.1 = 0 ∨ d = (1, false)) → (d'.1 = 0 ∨ d' = (1, false)) := by
    intro d d' hdd'
    induction hdd' with
    | refl => exact id
    | tail _ hbc ih => exact fun hd => step _ _ hbc (ih hd)
  exact absurd (key _ _ (h (0, false) (2, false)) (Or.inl rfl)) (by decide)

section Avoiding

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- Rotating at a vertex stays within the graph without the edge `e`. -/
theorem reflTransGen_avoiding_rot_pow (e : E) (n : ℕ) (d : E × Bool) :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d
      ((Γ.rot ^ n) d) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))

/-- Paths in the graph without the edge `e` can be reversed. -/
theorem reflTransGen_avoiding_symm (e : E) {d d' : E × Bool}
    (h : Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d d') :
    Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d' d := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hbc with rfl | ⟨rfl, hb⟩
    · have h2 := Γ.reflTransGen_avoiding_rot_pow e 2 (Γ.rot b)
      rwa [pow_two, Equiv.Perm.mul_apply, Γ.rot_rot_rot] at h2
    · refine Relation.ReflTransGen.single (.inr ⟨?_, hb⟩)
      rcases b with ⟨e', b'⟩
      cases b' <;> rfl

/-- The edge `e` is not a bridge when every half-edge is reached from one half-edge `d₀` by
rotating, passing or not to the other half-edge of an edge other than `e`, and rotating. -/
theorem reflTransGen_avoiding_of_forall_exists (e : E) (d₀ : E × Bool)
    (h : ∀ d, ∃ i k : ℕ, (Γ.rot ^ i) d₀ = d ∨
      (((Γ.rot ^ i) d₀).1 ≠ e ∧ (Γ.rot ^ k) (otherEnd ((Γ.rot ^ i) d₀)) = d)) :
    ∀ d d', Relation.ReflTransGen (fun a b => b = Γ.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d d' := by
  have key : ∀ d, Relation.ReflTransGen
      (fun a b => b = Γ.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d₀ d := by
    intro d
    obtain ⟨i, k, rfl | ⟨hne, rfl⟩⟩ := h d
    · exact Γ.reflTransGen_avoiding_rot_pow e i d₀
    · exact ((Γ.reflTransGen_avoiding_rot_pow e i d₀).tail (.inr ⟨rfl, hne⟩)).trans
        (Γ.reflTransGen_avoiding_rot_pow e k _)
  exact fun d d' => (Γ.reflTransGen_avoiding_symm e (key d)).trans (key d')

end Avoiding

/-- The planar theta graph has no bridge. -/
theorem planarTheta_no_bridge (e : Fin 3) (d d' : Fin 3 × Bool) :
    Relation.ReflTransGen (fun a b => b = planarTheta.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e)) d d' := by
  have h : ∀ (e : Fin 3) (d : Fin 3 × Bool), ∃ i, i < 3 ∧ ∃ k, k < 3 ∧
      ((planarTheta.rot ^ i) (0, false) = d ∨ (((planarTheta.rot ^ i) (0, false)).1 ≠ e ∧
        (planarTheta.rot ^ k) (otherEnd ((planarTheta.rot ^ i) (0, false))) = d)) := by
    decide
  refine planarTheta.reflTransGen_avoiding_of_forall_exists e (0, false) (fun d => ?_) d d'
  obtain ⟨i, -, k, -, h⟩ := h e d
  exact ⟨i, k, h⟩

end FockGoncharov.TrivalentRibbonGraph

namespace RibbonThreeGraph

open FockGoncharov

/-- A 3-graph with three edges has degree `1`. -/
theorem degree_of_fin_three (G : RibbonThreeGraph (Fin 3)) : G.degree = 1 := by
  have h2 : Nat.card G.Vertex = 2 := by
    change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.toTrivalentRibbonGraph.rot)) = 2
    obtain ⟨f, -, h | h | h⟩ := TrivalentRibbonGraph.exists_equiv_of_fin_three
      G.toTrivalentRibbonGraph
    · rw [card_quotient_sameCycle_eq_of_semiconj f _ _ h,
        TrivalentRibbonGraph.planarTheta_card_vertex]
    · rw [card_quotient_sameCycle_eq_of_semiconj f _ _ h,
        TrivalentRibbonGraph.twistedTheta_card_vertex]
    · rw [card_quotient_sameCycle_eq_of_semiconj f _ _ h,
        TrivalentRibbonGraph.dumbbell_card_vertex]
  unfold degree
  rw [h2]

end RibbonThreeGraph
