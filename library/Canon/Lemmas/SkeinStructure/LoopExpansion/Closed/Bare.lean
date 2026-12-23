/-
Struts alone have no loop part with two or more loops.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Struts

/-!
# Marked graphs all of whose legs are on struts

When every leg of a graph lies on an edge between two legs, the closed struts form components of
their own, so a part with at least two loops vanishes as soon as there is one.

## Main results

* `SkeinStructure.LoopExpansion.loopComponent_openClass_eq_zero`: the graphs without the loops.
* `SkeinStructure.LoopExpansion.closedTerm_eq_zero_of_struts`: legs on struts only.
* `SkeinStructure.LoopExpansion.strutValue_succ_eq_zero`: struts next to a graph without legs.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

variable {k : Type*} [CommRing k] {ℓ : ℕ} {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L]

/-- A graph that is disconnected or has another number of loops has no loop part. -/
theorem loopComponent_openClass_eq_zero (G : Diagram V L)
    (h : ¬ (G.Connected ∧ Fintype.card V + 2 = Fintype.card L + 2 * ℓ)) :
    loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k
      (openClass k (fun _ => (0 : Colour 1)) (G.cls k))) = 0 := by
  rw [openClass_cls]
  by_cases hl : AllLinked G
  · rw [openValue_of_linked _ hl, colouredOpenAlgebra.toOpenLinear_of, loopComponent_of]
    exact if_neg h
  · rw [openValue_of_not_linked _ hl, map_zero, map_zero]

/-- Whether a half-edge of a graph with beads belongs to an edge between two legs, for a graph in
which every leg is on such an edge. -/
def onStrut {n : HalfEdge V L → ℕ} : BeadedHalfEdge n → Bool
  | Sum.inl (Sum.inl _, _) => false
  | Sum.inl (Sum.inr β, _) => Sum.isRight β.1
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr β) => Sum.isRight β.1

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- An old half-edge is on a strut when it is a leg. -/
theorem onStrut_oldHalf {n : HalfEdge V L → ℕ} (h : HalfEdge V L) :
    onStrut (oldHalf n h) = Sum.isRight h := by
  rcases h with ⟨v, i⟩ | l <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- The edges keep the struts. -/
theorem onStrut_attachFun {G : Diagram V L} (hall : ∀ l, ∃ l', G.pair (Sum.inr l) = Sum.inr l')
    (n : HalfEdge V L → ℕ) (x : BeadedHalfEdge n) : onStrut (attachFun G n x) = onStrut x := by
  have hpair : ∀ h, Sum.isRight (G.pair h) = Sum.isRight h := by
    rintro (v | l)
    · cases hv : G.pair (Sum.inl v) with
      | inl w => rfl
      | inr l =>
        obtain ⟨l', hl'⟩ := hall l
        rw [← hv, G.pair_pair] at hl'
        exact absurd hl' Sum.inl_ne_inr
    · obtain ⟨l', hl'⟩ := hall l
      rw [hl']
      rfl
  have hbeyond : ∀ h, onStrut (beyond G n h) = Sum.isRight h := fun h => by
    unfold beyond
    split_ifs
    · exact hpair h
    · rw [onStrut_oldHalf, hpair]
  have henter : ∀ h, onStrut (enter G n h) = Sum.isRight h := fun h => by
    unfold enter
    split_ifs
    · rfl
    · exact hpair h
    · rw [onStrut_oldHalf, hpair]
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | β
  · exact henter (Sum.inl (v, j))
  · fin_cases j
    · rfl
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, if_true]
      split_ifs
      · rfl
      · exact hbeyond h
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false]
      split_ifs
      · rfl
      · exact onStrut_oldHalf h
  · exact henter (Sum.inr l)
  · rfl

/-- **Legs on struts only.** With two or more loops the loop part vanishes. -/
theorem closedTerm_eq_zero_of_struts (hℓ : 2 ≤ ℓ) (G : Diagram V L) (a : L)
    (hall : ∀ l, ∃ l', G.pair (Sum.inr l) = Sum.inr l') (m : LegPairs L)
    (hm : ∀ l, m.1 l ≠ l) (n : HalfEdge V L → ℕ) : closedTerm k ℓ G m n = 0 := by
  let : DecidableEq (L ⊕ Bead n) := inferInstance
  let M : L ⊕ Bead n → L ⊕ Bead n := Sum.map m.1 id
  have hM : ∀ x, M (M x) = x := Sum.rec (fun l => congrArg Sum.inl (m.2 l)) fun _ => rfl
  unfold closedTerm
  by_cases hP : (attachGraph G n).GlueProper M
  swap
  · rw [contract_zero_eq_zero _ hM hP, map_zero, map_zero, map_zero]
  rw [contract_zero_of_glueProper _ hM hP]
  set G' := (attachGraph G n).glue M ((attachGraph G n).glueValid_of_involutive hM)
  refine loopComponent_openClass_eq_zero G' ?_
  rintro ⟨⟨-, hconn⟩, hcard⟩
  have hkeep : ∀ {x y}, (attachGraph G n).Reach M x y → onStrut y = onStrut x := fun {x y} h => by
    induction h with
    | refl => rfl
    | @tail y z _ hyz ih =>
      rw [← ih]
      rcases hyz with rfl | rfl
      · exact onStrut_attachFun hall n y
      · rcases y with y | l | β <;> rfl
  let fixedEquiv : {x // M x = x} ≃ Bead n :=
    { toFun := fun x => match x with
        | ⟨Sum.inl l, h⟩ => absurd (Sum.inl_injective h) (hm l)
        | ⟨Sum.inr β, _⟩ => β
      invFun := fun β => ⟨Sum.inr β, rfl⟩
      left_inv := by
        rintro ⟨l | β, h⟩
        · exact absurd (Sum.inl_injective h) (hm l)
        · rfl
      right_inv := fun _ => rfl }
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 <| by
    rw [Fintype.card_congr fixedEquiv, Fintype.card_sum] at hcard
    omega
  let side : (V ⊕ Bead n) ⊕ {x // M x = x} → Bool :=
    Sum.elim (Sum.elim (fun _ => false) fun β => Sum.isRight β.1)
      fun x => Sum.isRight (fixedEquiv x).1
  have hside : ∀ z, onStrut (glueIncl M z) = side (vertexOf z) := by
    rintro (⟨v | β, j⟩ | ⟨l | β, h⟩)
    · rfl
    · rfl
    · exact absurd (Sum.inl_injective h) (hm l)
    · rfl
  have hlinked : ∀ p, side p = false := fun p => by
    have h := hconn (Sum.inl (Sum.inl v₀)) p
    induction h with
    | refl => rfl
    | @tail p q _ hpq ih =>
      obtain ⟨z, rfl, rfl⟩ := hpq
      rw [← hside, glueIncl_glue_pair, hkeep (reach_glueEnd _ M _), hside]
      exact ih
  have hend := hkeep (reach_chase (attachGraph G n) M (Fintype.card (L ⊕ Bead n))
    (Sum.inr (Sum.inl a)))
  rw [← glueIncl_glueRestrict M _ (hP (Sum.inl a)), hside, hlinked] at hend
  exact absurd hend Bool.false_ne_true

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {A : Matrix ι ι F}
  {D : Matrix ι ι (PowerSeries F)} {G : Diagram V L}

/-- Struts next to a graph without legs contribute nothing with two or more loops. -/
theorem strutValue_succ_eq_zero [IsEmpty L] (hℓ : 2 ≤ ℓ) (N : ℕ) (c : L → ι)
    (f : HalfEdge V L → PowerSeries F) (d : ℕ) :
    strutValue ℓ A D (N + 1) G c f d = 0 := by
  refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun m hm => ?_
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun n _ => smul_eq_zero_of_right _ ?_)
  refine closedTerm_eq_zero_of_struts hℓ _ (Sum.inr (0, false)) (fun l => ?_) m
    (Finset.mem_filter.1 hm).2 n
  rcases l with l | ⟨u, e⟩
  · exact isEmptyElim l
  · exact ⟨_, addStruts_end G _ u e⟩

end SkeinStructure.LoopExpansion

end
