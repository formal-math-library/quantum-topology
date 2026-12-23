import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.AttachGraft
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm

/-!
# The sum over all orders of attaching legs

The sum over all orders respects isomorphisms, AS, IHX and STU, takes the link relations of kept
colours to link relations and those of the attached colour to zero.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

noncomputable section

variable {R : Type*} [CommRing R] {X : Skeleton} {C C' : Type*}

namespace JacobiSpace

/-- The sum, over all orders, of the classes of the diagrams with legs attached to a new circle. -/
def attachSum (R : Type*) [CommRing R] (f : C → Option C') (D : JacobiDiagram X C) :
    StarredSpace R X.addCircle C' :=
  ∑ o, cls R (D.attachLegs f o)

variable (f : C → Option C')

theorem attachSum_eq_of_iso {D D' : JacobiDiagram X C} (e : D.Iso D') :
    attachSum R f D = attachSum R f D' :=
  (Finset.sum_congr rfl fun o _ => cls_eq_of_iso (e.attachLegs f o)).trans
    ((e.attachOrder f).sum_comp fun o => cls R (D'.attachLegs f o))

theorem attachSum_flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) :
    attachSum R f (D.flipVertex w) = -attachSum R f D := by
  rw [attachSum, attachSum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun o _ => by
    rw [D.attachLegs_flipVertex f o w]; exact cls_flipVertex _ _

theorem attachSum_ihx (D : JacobiDiagram X C) {u : Fin D.numVertices} {i : Fin 3}
    {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (h : D.mate (vertexEnd u i) = vertexEnd w j) :
    attachSum R f D + attachSum R f (D.rewire (D.ihxCycle u i w j)) +
      attachSum R f (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  have h' : ∀ o, cls R (D.attachLegs f o) + cls R ((D.rewire (D.ihxCycle u i w j)).attachLegs f o) +
      cls R ((D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).attachLegs f o) = 0 := fun o => by
    rw [D.attachLegs_ihxCycle f o, D.attachLegs_ihxCycle_sq f o]
    exact cls_ihx (D.attachLegs f o) huw
      ((D.mate_attachLegs f o (vertexEnd u i)).trans (congrArg _ h))
  exact ((congrArg (· + _) Finset.sum_add_distrib.symm).trans Finset.sum_add_distrib.symm).trans
    (Finset.sum_eq_zero fun o _ => h' o)

theorem attachSum_stu (T : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < T.numPoints x) :
    attachSum R f (T.mergePoints x p hp) =
      attachSum R f T - attachSum R f (T.swapPoints x p hp) := by
  refine (Finset.sum_congr rfl fun o _ => ?_).trans (Finset.sum_sub_distrib _ _)
  rw [T.attachLegs_swapPoints f o x p hp]
  exact (cls_eq_of_iso (Classical.choice (T.attachLegs_mergePoints f o x p hp))).trans
    (cls_stu _ _ _ _)

/-- Attaching legs of kept colours commutes with link relations. -/
theorem attachSum_link_kept [DecidableEq C] [DecidableEq C'] (D : JacobiDiagram X C)
    (hD : D.HasNoClosedComponent) (a : Fin D.numLegs) (ha : a ∈ keptLegs f D.colour) (y : C)
    (z : C') (hyz : ∀ c, f c = some z ↔ c = y) :
    ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
      attachSum R f (D.graft a b b.2.1) ∈ linkRelations R := by
  have hcard : (attachedLegs f (skipColour D.colour a)).card = (attachedLegs f D.colour).card := by
    simpa using Fintype.card_congr (D.attachedSkip f ha)
  have hy : f y = some z := (hyz y).2 rfl
  have hkept : ∀ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
      (b : Fin D.numLegs) ∈ keptLegs f D.colour := fun b => by
    simp [keptLegs, b.2.2, hy]
  show ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y}, ∑ o : Fin (attachedLegs f
    (skipColour D.colour a)).card ≃ attachedLegs f (skipColour D.colour a),
      cls R ((D.graft a b.1 b.2.1).attachLegs f o) ∈ linkRelations R
  erw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun o _ => ?_
  let o' := (finCongr hcard.symm).trans (o.trans (D.attachedSkip f ha))
  let E := D.attachLegs f o'
  have hE : E.HasNoClosedComponent :=
    hD.reboundary _ _ (attachEnd_bijective D.numPoints f D.colour o')
  refine Submodule.subset_span ⟨E, (D.keptIndex f ha : Fin E.numLegs), z,
    fun b => (E.hasNoClosedComponent_graft _ _ _).2 hE, hE, ?_⟩
  have hcol : ∀ {j : Fin D.numLegs} (hj : j ∈ keptLegs f D.colour),
      E.colour (D.keptIndex f hj) = z ↔ D.colour j = y := by
    intro j hj
    rw [← hyz]
    show keptColour f D.colour (D.keptIndex f hj) = z ↔ _
    simp [keptColour, keptIndex]
    exact ⟨fun h => by rw [← h, Option.some_get], fun h => by simp [h]⟩
  let ka : Fin E.numLegs := D.keptIndex f ha
  let G : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y} →
      {b : Fin E.numLegs // b ≠ ka ∧ E.colour b = z} := fun b =>
    ⟨D.keptIndex f (hkept b), D.keptIndex_ne f (hkept b) ha b.2.1, (hcol (hkept b)).2 b.2.2⟩
  refine Fintype.sum_bijective G ⟨fun b b' e => ?_, fun c => ?_⟩ _ _ fun b => ?_
  · by_contra h
    exact D.keptIndex_ne f (hkept b) (hkept b') (fun e' => h (Subtype.ext e'))
      (congrArg Subtype.val e)
  · obtain ⟨j, hjc⟩ := (Finset.orderIsoOfFin (keptLegs f D.colour) rfl).symm.surjective c.1
    have hc : E.colour (D.keptIndex f j.2) = z := by
      rw [show D.keptIndex f j.2 = c.1 from hjc]; exact c.2.2
    have hja : (j : Fin D.numLegs) ≠ a := fun h => c.2.1 (hjc.symm.trans (by
      subst h; rfl))
    exact ⟨⟨j.1, hja, (hcol j.2).1 hc⟩, Subtype.ext hjc⟩
  · rw [← cls_of]
    exact cls_eq_of_iso (Classical.choice (D.attachLegs_graft f ha (hkept b) b.2.1 hcard o))

/-- The link relations of the attached colour go to zero: the chosen edge goes once around. -/
theorem attachSum_link_attached [DecidableEq C] (D : JacobiDiagram X C) (a : Fin D.numLegs)
    (ha : a ∈ attachedLegs f D.colour) (y : C) (hy : ∀ c, f c = none ↔ c = y) :
    ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
      attachSum R f (D.graft a b b.2.1) = 0 := by
  have hmem : ∀ {j : Fin D.numLegs}, j ∈ attachedLegs f D.colour ↔ D.colour j = y := by
    intro j
    simp [attachedLegs, hy]
  show ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y}, ∑ o : Fin (attachedLegs f
    (skipColour D.colour a)).card ≃ attachedLegs f (skipColour D.colour a),
      cls R ((D.graft a b.1 b.2.1).attachLegs f o) = 0
  erw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun o _ => ?_
  have hlast : attachPoints D.numPoints (attachedLegs f D.colour).card (.inl (Fin.last _)) =
      (attachedLegs f (skipColour D.colour a)).card + 1 := by
    simp [attachPoints, D.card_attachedLegs_skip f ha]
  let T : ℕ → StarredSpace R X.addCircle C' := fun i =>
    if h : i < (attachedLegs f (skipColour D.colour a)).card + 1 then cls R
        (D.attachLegs f (D.insertOrder f ha o ⟨i, h⟩)) else 0
  let g : Fin (attachedLegs f (skipColour D.colour a)).card →
      {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y} := fun q =>
    ⟨(skipEquiv a (o q).1).1, (skipEquiv a (o q).1).2,
      hmem.1 ((D.mem_attachedLegs_skip f _).1 (o q).2)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun p q h => o.injective (Subtype.ext ((skipEquiv a).injective
      (Subtype.ext (Subtype.mk.inj (show g p = g q from h))))), fun b => ?_⟩
    have hb : (skipEquiv a).symm ⟨b.1, b.2.1⟩ ∈ attachedLegs f (skipColour D.colour a) := by
      rw [D.mem_attachedLegs_skip f, Equiv.apply_symm_apply]; exact hmem.2 b.2.2
    exact ⟨o.symm ⟨_, hb⟩, Subtype.ext (by simp [g, -val_skipEquiv, -val_skipEquiv_symm])⟩
  refine (hg.sum_comp fun b => cls R ((D.graft a b.1 b.2.1).attachLegs f o)).symm.trans ?_
  have step : ∀ q : Fin (attachedLegs f (skipColour D.colour a)).card,
      cls R ((D.graft a (g q).1 (g q).2.1).attachLegs f o) = T q - T (q + 1) := by
    intro q
    have hq : (q : ℕ) + 1 < attachPoints D.numPoints (attachedLegs f D.colour).card
        (.inl (Fin.last _)) := hlast ▸ Nat.succ_lt_succ q.2
    refine (cls_eq_of_iso (Classical.choice (D.attachLegs_graft_attached f ha o q hq))).trans ?_
    refine (cls_stu _ _ _ hq).trans ?_
    simp only [T, dif_pos (show (q : ℕ) < (attachedLegs f (skipColour D.colour a)).card +
        1 by omega),
      dif_pos (show (q : ℕ) + 1 < (attachedLegs f (skipColour D.colour a)).card + 1 by omega)]
    congr 1
    have hcard := D.card_attachedLegs_skip f ha
    let i : Fin (attachedLegs f D.colour).card := ⟨q, by omega⟩
    let j : Fin (attachedLegs f D.colour).card := ⟨q + 1, by omega⟩
    have hins : D.insertOrder f ha o ⟨q + 1, by omega⟩ =
        (Equiv.swap i j).trans (D.insertOrder f ha o q.castSucc) := by
      refine Equiv.symm_bijective.injective (Equiv.ext fun c => Fin.ext ?_)
      rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_def]
      simp only [Fin.ext_iff, apply_ite Fin.val, val_insertOrder_symm, i, j]
      split_ifs with h
      all_goals simp_all [Fin.succAbove, Fin.lt_def, -Fin.val_fin_lt]
      all_goals (split_ifs at * <;> simp_all <;> omega)
    rw [hins]
    exact congrArg (cls R) (D.attachLegs_swap f (D.insertOrder f ha o q.castSucc) i j
      (show (q : ℕ) < _ by omega) (show (q : ℕ) + 1 < _ by omega)).symm
  rw [Finset.sum_congr rfl fun q _ => step q, Fin.sum_univ_eq_sum_range (fun i => T i - T (i + 1)),
    Finset.sum_range_sub']
  simp only [T, dif_pos (Nat.succ_pos (attachedLegs f (skipColour D.colour a)).card),
      dif_pos (Nat.lt_succ_self (attachedLegs f (skipColour D.colour a)).card), sub_eq_zero]
  refine (cls_eq_of_iso
    (D.isoAttachRotate f (D.insertOrder f ha o ⟨0, Nat.succ_pos _⟩) 1)).symm.trans
      (congrArg (fun e => cls R (D.attachLegs f e)) ?_)
  refine Equiv.symm_bijective.injective (Equiv.ext fun c => ?_)
  rw [pow_one, Equiv.symm_trans_apply, Equiv.symm_apply_eq]
  have : NeZero (attachedLegs f D.colour).card := ⟨by rw [D.card_attachedLegs_skip f ha]; omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one', val_insertOrder_symm]
  rw [D.card_attachedLegs_skip f ha]
  split_ifs with h
  · simp
  · simp [Fin.succAbove, Fin.lt_def, Nat.mod_eq_of_lt]

end JacobiSpace

end

end Canon.FiniteType
