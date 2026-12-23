/-
Closed marked graphs that are not connected or have another number of loops.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Value

/-!
# Which closed marked graphs have a loop part

A marked graph closed up along a pairing has no loop part when it falls into two sides that
neither an edge nor a pair joins: either a side is all circles, which count zero, or the result is
not connected.  Its Betti number is that of the graph, whatever the numbers of legs of the marks.

## Main results

* `SkeinStructure.LoopExpansion.closedValue_eq_zero_of_split`: two sides.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

variable {k : Type*} [CommRing k] {ℓ : ℕ} {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] {G : Diagram V L} {m : LegPairs L}

/-- A closed term vanishes when the glued graph with the legs of the marks has no loop part. -/
theorem closedTerm_eq_zero (n : HalfEdge V L → ℕ)
    (h : ∀ hM : ∀ x, Sum.map m.1 id (Sum.map m.1 id x) = (x : L ⊕ Bead n),
      (attachGraph G n).GlueProper (Sum.map m.1 id) →
      ((attachGraph G n).glue (Sum.map m.1 id)
        ((attachGraph G n).glueValid_of_involutive hM)).Connected → Fintype.card (V ⊕ Bead n) + 2 =
        Fintype.card {x : L ⊕ Bead n // Sum.map m.1 id x = x} + 2 * ℓ → False) :
    closedTerm k ℓ G m n = 0 := by
  have hM : ∀ x, Sum.map m.1 id (Sum.map m.1 id x) = (x : L ⊕ Bead n) :=
    Sum.rec (fun l => congrArg Sum.inl (m.2 l)) fun _ => rfl
  unfold closedTerm
  by_cases hP : (attachGraph G n).GlueProper (Sum.map m.1 id)
  · rw [show Space.contract k 0 (Sum.map m.1 id) _ ((attachGraph G n).cls k) = _ from
      contract_zero_of_glueProper _ hM hP, openClass_cls, openValue]
    split_ifs
    · rw [colouredOpenAlgebra.toOpenLinear_of, loopComponent_of, if_neg]
      exact fun hD => h hM hP hD.1 hD.2
    · rw [map_zero, map_zero]
  · rw [show Space.contract k 0 (Sum.map m.1 id) _ ((attachGraph G n).cls k) = _ from
      contract_zero_eq_zero _ hM hP, map_zero, map_zero, map_zero]

section Split

variable (side : V ⊕ L → Bool)

/-- The side of a vertex or leg of the graph with the legs of the marks. -/
def placeSide (n : HalfEdge V L → ℕ) : (V ⊕ Bead n) ⊕ (L ⊕ Bead n) → Bool :=
  Sum.elim (Sum.elim (side ∘ Sum.inl) fun β => side (vertexOf β.1))
    (Sum.elim (side ∘ Sum.inr) fun β => side (vertexOf β.1))

variable {side} (hpair : ∀ h, side (vertexOf (G.pair h)) = side (vertexOf h))
  (hm : ∀ l, side (Sum.inr (m.1 l)) = side (Sum.inr l))

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- An old half-edge keeps its side. -/
theorem placeSide_oldHalf (n : HalfEdge V L → ℕ) (h : HalfEdge V L) :
    placeSide side n (vertexOf (oldHalf n h)) = side (vertexOf h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
include hpair in
/-- The edges of the graph with the legs of the marks keep the sides. -/
theorem placeSide_attachFun (n : HalfEdge V L → ℕ) (x : BeadedHalfEdge n) :
    placeSide side n (vertexOf (attachFun G n x)) = placeSide side n (vertexOf x) := by
  have henter : ∀ h, placeSide side n (vertexOf (enter G n h)) = side (vertexOf h) := fun h => by
    unfold enter
    split_ifs
    · rfl
    · exact hpair h
    · exact (placeSide_oldHalf n _).trans (hpair h)
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | β
  · exact henter (Sum.inl (v, j))
  · fin_cases j
    · rfl
    · simp only [attachFun, Fin.isValue, Fin.mk_one, one_ne_zero, if_false, if_true]
      split_ifs
      · rfl
      · unfold beyond
        split_ifs
        · exact hpair h
        · exact (placeSide_oldHalf n _).trans (hpair h)
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false]
      split_ifs
      · rfl
      · exact placeSide_oldHalf n h
  · exact henter (Sum.inr l)
  · rfl

omit [Fintype V] [Fintype L] in
include hpair hm in
/-- The chains through the glued legs keep the sides. -/
theorem placeSide_chase (n : HalfEdge V L → ℕ) (c : ℕ)
    (y : BeadedHalfEdge n) :
    placeSide side n (vertexOf ((attachGraph G n).chase (Sum.map m.1 id) c y)) =
      placeSide side n (vertexOf y) := by
  induction c generalizing y with
  | zero => rfl
  | succ c ih =>
    rw [chase]
    split_ifs
    · rfl
    · rw [ih, attachGraph_pair, placeSide_attachFun hpair]
      rcases y with y | l | β
      · rfl
      · exact hm l
      · rfl

include hpair hm in
/-- **A closed graph with two sides has no loop part.** -/
theorem closedValue_eq_zero_of_split (hboth : ∀ β, ∃ p, side p = β)
    (f : HalfEdge V L → PowerSeries k) (d : ℕ) : closedValue k ℓ G m f d = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [closedTerm_eq_zero n fun hM hP => ?_, smul_zero]
  intro hc _
  set M : L ⊕ Bead n → L ⊕ Bead n := Sum.map m.1 id
  let τ : (V ⊕ Bead n) ⊕ {x : L ⊕ Bead n // M x = x} → Bool :=
    placeSide side n ∘ Sum.map id Subtype.val
  have hτ : ∀ x : HalfEdge (V ⊕ Bead n) {x : L ⊕ Bead n // M x = x},
      τ (vertexOf x) = placeSide side n (vertexOf (glueIncl M x)) := by rintro (x | l) <;> rfl
  have hlink : ∀ a b, ((attachGraph G n).glue M
      ((attachGraph G n).glueValid_of_involutive hM)).Linked a b → τ a = τ b := fun a b h => by
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rw [ih, hτ, hτ, glueIncl_glue_pair, glueEnd, placeSide_chase hpair hm, attachGraph_pair,
        placeSide_attachFun hpair]
  have hex : ∀ β, ∃ a, τ a = β := fun β => by
    obtain ⟨v | l, hp⟩ := hboth β
    · exact ⟨Sum.inl (Sum.inl v), hp⟩
    · refine ⟨vertexOf (glueRestrict M _ (hP (Sum.inl l))), ?_⟩
      rw [hτ, glueIncl_glueRestrict, placeSide_chase hpair hm]
      exact hp
  obtain ⟨a, ha⟩ := hex true
  obtain ⟨b, hb⟩ := hex false
  simpa [ha, hb] using hlink a b (hc.2 a b)

end Split

end SkeinStructure.LoopExpansion

end
