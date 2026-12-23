/-
The vertex number of a combinatorial 3-manifold by counting cells.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.CompositeWeights

/-!
# The vertex number by counting cells

The Euler characteristics of the links of the vertices and of the boundaries of the 3-cells
determine the vertex number of a combinatorial 3-manifold from its edges, its 3-cells and the
2-cells on the boundaries of these.

## Main results

* `TuraevViro.CombinatorialThreeManifold.card_orientedEdge`: every edge has two directions.
* `TuraevViro.CombinatorialThreeManifold.two_mul_twiceVertexNumber_add`: the vertex number.
-/

namespace TuraevViro.CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- Every edge has two directions. -/
theorem card_orientedEdge :
    Nat.card M.toCellGluing.OrientedEdge = 2 * Nat.card M.toCellGluing.MEdge := by
  obtain ⟨o⟩ := M.nonempty_edgeOrientation
  let g : M.toCellGluing.OrientedEdge → M.toCellGluing.MEdge × Bool :=
    Quot.lift (fun d => (M.toCellGluing.edgeOf d, o.1 d)) fun d d' h =>
      Prod.ext (M.edgeOf_eq_of_eqvGen (.rel _ _ h)) (o.eq_of_eqvGen (.rel _ _ h))
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨d⟩ ⟨d'⟩ h
      obtain h' | h' := M.eqvGen_or_of_edgeOf_eq (congrArg Prod.fst h)
      · exact Quot.eqvGen_sound h'
      · have h₁ : o.1 d = o.1 d' := congrArg Prod.snd h
        rw [o.eq_of_eqvGen h', o.2.1] at h₁
        exact absurd h₁ (Bool.not_ne_self _)
    · rintro ⟨e, b⟩
      obtain ⟨⟨p, e⟩, rfl⟩ := Quot.exists_rep e
      obtain ⟨d, rfl⟩ := (M.sphere p).edge_surjective e
      by_cases h : o.1 ⟨p, d⟩ = b
      · exact ⟨Quot.mk _ ⟨p, d⟩, Prod.ext rfl h⟩
      · exact ⟨Quot.mk _ (M.toCellGluing.flip ⟨p, d⟩), Prod.ext (M.edgeOf_flip ⟨p, d⟩)
          ((o.2.1 ⟨p, d⟩).trans (Bool.not_eq_eq_eq_not.2 (Bool.eq_not.2 h)))⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

/-- The elements with a property, counted by the values of a function. -/
private theorem sum_ncard_and {α β : Type*} [Finite α] [Fintype β] (f : α → β) (p : α → Prop) :
    ∑ b, {a | f a = b ∧ p a}.ncard = Nat.card {a // p a} := by
  rw [CombinatorialMapB.card_darts_eq_sum fun a : {a // p a} => f a.1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p fun a => f a = b).trans
    (Equiv.subtypeEquivRight fun _ => and_comm)).symm

/-- **The vertex number by counting cells.** -/
theorem two_mul_twiceVertexNumber_add :
    2 * M.twiceVertexNumber + Nat.card M.FreeDart + 2 * Nat.card (Σ p, M.Face p) =
      4 * Nat.card M.toCellGluing.MEdge + 4 * Nat.card M.Cell := by
  classical
  have := @Fintype.ofFinite _ M.finite_mVertex
  have := Fintype.ofFinite M.Cell
  have hV : ∀ p, Finite (M.Vertex p) := fun p => Finite.of_surjective _ (M.sphere p).vert_surjective
  have hlink : ∑ v, M.toCellGluing.twiceLinkEulerChar v = 2 * (M.twiceVertexNumber : ℤ) := by
    rw [M.twiceVertexNumber_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : M.toCellGluing.IsBoundaryVertex v
    · rw [(M.twiceLinkEulerChar_eq v).1 hv, if_pos hv]
      rfl
    · rw [(M.twiceLinkEulerChar_eq v).2 hv, if_neg hv]
      rfl
  have hdir : ∑ v, (Quot.mk M.toCellGluing.SameDirection ''
      {d | M.toCellGluing.vertexOf d = v}).ncard = Nat.card M.toCellGluing.OrientedEdge := by
    let g : M.toCellGluing.OrientedEdge → M.toCellGluing.MVertex :=
      Quot.lift M.toCellGluing.vertexOf fun d d' h => M.vertexOf_eq_of_eqvGen (.rel _ _ h)
    have hfin : Finite M.toCellGluing.OrientedEdge := Finite.of_surjective _ Quot.exists_rep
    rw [CombinatorialMapB.card_darts_eq_sum g]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.setCongr (Set.ext fun x => ⟨?_, fun hx => ?_⟩))
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · obtain ⟨d, rfl⟩ := Quot.exists_rep x
      exact ⟨d, hx, rfl⟩
  have hvert : ∑ v : M.toCellGluing.MVertex,
      {w : Σ p, M.Vertex p | Quot.mk M.toCellGluing.SameVertex w = v}.ncard =
      Nat.card (Σ p, M.Vertex p) := by
    rw [CombinatorialMapB.card_darts_eq_sum (C := M.toCellGluing.MVertex)
      (Quot.mk M.toCellGluing.SameVertex)]
    exact Finset.sum_congr rfl fun v _ => (Nat.card_coe_set_eq _).symm
  have hdart : Nat.card {d // M.toCellGluing.IsInterior d} + Nat.card M.FreeDart =
      Nat.card (Σ p, M.Dart p) := by
    rw [← Nat.card_congr (Equiv.sumCompl M.toCellGluing.IsInterior), Nat.card_sum]
  have hedge : Nat.card (Σ p, M.Dart p) = 2 * Nat.card (Σ p, M.Edge p) := by
    rw [Nat.card_sigma, Nat.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := Fintype.ofFinite (M.Edge p)
    rw [CombinatorialMapB.card_darts_eq_sum (M.sphere p).edge,
      Finset.sum_congr rfl fun e _ => (M.sphere p).card_darts_of_edge e, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  have heuler : (Nat.card (Σ p, M.Vertex p) : ℤ) - Nat.card (Σ p, M.Edge p) +
      Nat.card (Σ p, M.Face p) = 2 * Nat.card M.Cell := by
    rw [Nat.card_sigma, Nat.card_sigma, Nat.card_sigma, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun p _ => (M.hasGenus_sphere p).2.2, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    simp [mul_comm]
  have h : ∑ v, M.toCellGluing.twiceLinkEulerChar v =
      2 * (Nat.card M.toCellGluing.OrientedEdge : ℤ) -
        Nat.card {d // M.toCellGluing.IsInterior d} - 2 * Nat.card M.FreeDart +
          2 * Nat.card (Σ p, M.Vertex p) := by
    rw [← hdir, ← hvert, ← sum_ncard_and M.toCellGluing.vertexOf M.toCellGluing.IsInterior,
      show Nat.card M.FreeDart = _ from
        (sum_ncard_and M.toCellGluing.vertexOf fun d => ¬ M.toCellGluing.IsInterior d).symm]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rfl
  rw [hlink, M.card_orientedEdge] at h
  push_cast at h
  omega

end TuraevViro.CombinatorialThreeManifold
