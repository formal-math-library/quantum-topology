import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Kirchhoff
import Mathlib.Algebra.BigOperators.Fin

/-!
# Moving a torn vertex along a circle

The first vertex of a component is put between two neighbouring vertices of a circle. By STU one
step along the circle changes the class by an attachment, and after a full turn nothing has
changed, so the attachments at the vertices of another circle cancel.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}
  (D : JacobiDiagram X C) (c : X.Component)

namespace JacobiDiagram

/-- The place of a univalent end once the first vertex of `c` has been moved to the place `q` of
another component `z`. -/
def moveEnd (z : X.Component) (hzc : z ≠ c) (q : Fin (D.numPoints z + 1)) :
    (Σ y, Fin (D.numPoints y)) ⊕ Fin D.numLegs →
      (Σ y, Fin (if y = c then D.numPoints y - 1
        else if y = z then D.numPoints y + 1 else D.numPoints y)) ⊕ Fin D.numLegs
  | .inl ⟨y, j⟩ =>
    if h : y = c ∧ (j : ℕ) = 0 then .inl ⟨z, ⟨q, by simp [hzc]; omega⟩⟩
    else .inl ⟨y, ⟨if y = c then j - 1 else if y = z ∧ (q : ℕ) ≤ j then j + 1 else j, by
      rcases eq_or_ne y c with rfl | hy
      · simp only [true_and, if_true] at h ⊢
        omega
      · rcases eq_or_ne y z with rfl | hy'
        · simp [hy]; split_ifs <;> omega
        · simp [hy, hy']⟩⟩
  | .inr b => .inr b

theorem moveEnd_bijective (hc : 0 < D.numPoints c) (z : X.Component) (hzc : z ≠ c)
    (q : Fin (D.numPoints z + 1)) :
    Function.Bijective (D.moveEnd c z hzc q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have key : ∀ q q' : Σ y, Fin (D.numPoints y), q.1 = q'.1 → (q.2 : ℕ) = q'.2 → q = q' := by
      rintro ⟨y, j⟩ ⟨y', j'⟩ (e : y = y') h
      subst e
      exact congrArg (Sigma.mk y) (Fin.ext h)
    intro a b h
    rcases a with ⟨y, j⟩ | j <;> rcases b with ⟨y', j'⟩ | j' <;> simp only [moveEnd] at h
    all_goals repeat' split at h
    all_goals replace h := congrArg (Sum.map (fun q => (q.1, (q.2 : ℕ))) Fin.val) h
    all_goals simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq]
    all_goals first | grind | (apply key <;> grind)
  · have hsum : ∑ y, ((if y = c then D.numPoints y - 1
          else if y = z then D.numPoints y + 1 else D.numPoints y) + if y = c then 1 else 0) =
        ∑ y, (D.numPoints y + if y = z then 1 else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_ne y c with rfl | hy
      · simp only [if_true, hzc.symm, if_false]; omega
      · rcases eq_or_ne y z with rfl | hy' <;> simp [*]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    omega

/-- The diagram with the first vertex of `c` moved to the place `q` of the component `z`. -/
def movePoint (hc : 0 < D.numPoints c) (z : X.Component) (hzc : z ≠ c)
    (q : Fin (D.numPoints z + 1)) :
    JacobiDiagram X C :=
  D.reboundary D.colour (D.moveEnd c z hzc q) (D.moveEnd_bijective c hc z hzc q)

variable (hc : 0 < D.numPoints c)

theorem mate_movePoint (z : X.Component) (hzc : z ≠ c) (q : Fin (D.numPoints z + 1))
    (a : D.Ends) :
    (D.movePoint c hc z hzc q).mate (Sum.map id (D.moveEnd c z hzc q) a) =
      Sum.map id (D.moveEnd c z hzc q) (D.mate a) :=
  D.mate_reboundary _ _ (D.moveEnd_bijective c hc z hzc q) a

theorem movePoint_numPoints_lt (z : X.Component) (hzc : z ≠ c) (q : Fin (D.numPoints z)) :
    (q : ℕ) + 1 < (D.movePoint c hc z hzc q.castSucc).numPoints z := by
  show (q : ℕ) + 1 < if z = c then D.numPoints z - 1
    else if z = z then D.numPoints z + 1 else D.numPoints z
  simp [hzc]

set_option backward.isDefEq.respectTransparency false in
/-- Exchanging the moved vertex with its successor moves it one place on. -/
theorem swapPoints_movePoint (z : X.Component) (hzc : z ≠ c) (q : Fin (D.numPoints z)) :
    (D.movePoint c hc z hzc q.castSucc).swapPoints z q (D.movePoint_numPoints_lt c hc z hzc q) =
      D.movePoint c hc z hzc q.succ := by
  refine rewire_eq_of_param _ D.mate (Sum.map id (D.moveEnd c z hzc q.castSucc))
    (Sum.map id (D.moveEnd c z hzc q.succ))
    (Function.bijective_id.sumMap (D.moveEnd_bijective c hc z hzc _)).2
    (D.mate_movePoint c hc z hzc _) (D.mate_movePoint c hc z hzc _) (fun e => ?_)
  apply endVal_injective
  rcases e with w | ⟨y, j⟩ | b
  · simp [Equiv.swap_apply_def, endVal]
  · rcases eq_or_ne y c with rfl | hy
    · rcases eq_or_ne (j : ℕ) 0 with h0 | h0
      · simp [moveEnd, h0, endVal]
      · simp [moveEnd, Equiv.swap_apply_def, h0, hzc.symm, endVal]
    rcases eq_or_ne y z with rfl | hy'
    · rcases lt_trichotomy (j : ℕ) q with h | h | h
      · simp [moveEnd, Equiv.swap_apply_def, hy, Fin.ext_iff, endVal, not_le.2 h, h.ne,
          show ¬ (j : ℕ) = q + 1 by omega, show ¬ (q : ℕ) < j by omega]
      · simp [moveEnd, hy, endVal, h]
      · simp [moveEnd, Equiv.swap_apply_def, hy, Fin.ext_iff, endVal, h.le, h,
          show ¬ (j : ℕ) + 1 = q by omega, h.ne']
    · simp [moveEnd, Equiv.swap_apply_def, hy, hy', endVal]
  · simp [Equiv.swap_apply_def, endVal, moveEnd]

set_option backward.isDefEq.respectTransparency false in
/-- Merging the moved vertex with its successor is attaching next to that successor. -/
theorem mergePoints_movePoint (z : X.Component) (hzc : z ≠ c) (q : Fin (D.numPoints z)) :
    Nonempty ((D.pointGraft c hc (pointEnd z q)).Iso
      ((D.movePoint c hc z hzc q.castSucc).mergePoints z q
        (D.movePoint_numPoints_lt c hc z hzc q))) := by
  refine ⟨Iso.ofParamRotate (Equiv.refl (Fin (D.numVertices + 1)))
    (fun w : Fin (D.numVertices + 1) => if (w : ℕ) = D.numVertices then 2 else 0) ?_
    (Equiv.refl (Fin D.numLegs)) (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (D.pointGraftEnd c hc (pointEnd z q)) (D.pointGraftEnd_bijective c hc _).2
    (fun e => (D.movePoint c hc z hzc q.castSucc).mergeEnd z q
      (D.movePoint_numPoints_lt c hc z hzc q)
      (Sum.map (Sum.map id (D.moveEnd c z hzc q.castSucc)) id e))
    (D.mate_pointGraft c hc _) (fun e => ?_) (fun e => ?_)⟩
  · funext y
    show (if y = c then D.numPoints y - 1 else D.numPoints y) = if y = z then
        (if y = c then D.numPoints y - 1
          else if y = z then D.numPoints y + 1 else D.numPoints y) - 1
      else (if y = c then D.numPoints y - 1
          else if y = z then D.numPoints y + 1 else D.numPoints y)
    split_ifs <;> simp_all
  · refine ((D.movePoint c hc z hzc q.castSucc).mate_mergePoints z q _ _).trans (congrArg _ ?_)
    rcases e with a | i
    · exact congrArg Sum.inl (D.mate_movePoint c hc z hzc q.castSucc a)
    · rfl
  · apply endVal_injective
    rcases e with (⟨w, k⟩ | ⟨y, j⟩ | b) | i
    · simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal, w.2.ne]
      rfl
    · rcases eq_or_ne y c with rfl | hy
      · rcases eq_or_ne (j : ℕ) 0 with h0 | h0
        · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal, h0, hzc.symm]
          rfl
        · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal, h0, hzc.symm]
      · rcases eq_or_ne y z with rfl | hy'
        · rcases lt_trichotomy (j : ℕ) q with h | h | h
          · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal, hy, h.ne,
              not_le.2 h, Fin.ext_iff, show ¬ (j : ℕ) = q + 1 by omega,
              show ¬ (q : ℕ) + 1 < j by omega]
          · simp [pointGraftEnd, mergeEnd, moveEnd, relabelEnd, endVal, hy, h, Fin.ext_iff]
            rfl
          · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal, hy, h.ne', h.le,
              Fin.ext_iff, show ¬ (j : ℕ) + 1 = q by omega, h]
        · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal, hy, hy']
    · simp [pointGraftEnd, tornEnd, mergeEnd, moveEnd, relabelEnd, endVal]
      rfl
    · fin_cases i
      all_goals simp [pointGraftEnd, tornEnd, mergeEnd, relabelEnd, endVal, hzc]
      all_goals rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a circle the last place is the first one, turned by one step. -/
theorem movePoint_last (z : Fin X.numCircles) (hzc : (.inl z : X.Component) ≠ c) :
    Nonempty ((D.movePoint c hc (.inl z) hzc (Fin.last _)).Iso
      (D.movePoint c hc (.inl z) hzc 0)) := by
  refine ⟨{
    vertexEquiv := Equiv.refl _
    rotation := fun _ => 0
    numPoints_eq := rfl
    pointPerm := fun y => finRotate _ ^ (if y = .inl z then 1 else 0)
    isRenumbering := ⟨fun y => ⟨_, rfl⟩, fun i => by simp⟩
    legEquiv := Equiv.refl _
    colour_comp := fun _ => rfl
    mate_comm := fun a => ?_ }⟩
  obtain ⟨e, rfl⟩ :=
    (Function.bijective_id.sumMap (D.moveEnd_bijective c hc (.inl z) hzc (Fin.last _))).2 a
  have key : ∀ e : D.Ends, relabelEnd (Equiv.refl _) (fun _ => (0 : Fin 3)) rfl
      (fun y => (finRotate ((D.movePoint c hc (.inl z) hzc (Fin.last _)).numPoints y) ^
        (if y = .inl z then 1 else 0) : Equiv.Perm _)) (Equiv.refl _)
      (Sum.map id (D.moveEnd c (.inl z) hzc (Fin.last _)) e) =
      Sum.map id (D.moveEnd c (.inl z) hzc 0) e := by
    intro e
    apply endVal_injective
    rcases e with ⟨w, i⟩ | ⟨y, j⟩ | b
    · simp [relabelEnd, endVal]
    · have hj := j.2
      simp only [Sum.map_inr, moveEnd, Fin.val_last, Fin.val_zero]
      rcases eq_or_ne y c with rfl | hy
      · rcases eq_or_ne (j : ℕ) 0 with h0 | h0
        · simp [relabelEnd, endVal, h0, Fin.val_add, movePoint, reboundary, ofBijection, hzc]
        · simp [relabelEnd, endVal, h0, movePoint, reboundary, ofBijection, hzc.symm]
      · rcases eq_or_ne y (.inl z) with rfl | hy'
        · simp [relabelEnd, endVal, hy, Fin.val_add, movePoint, reboundary, ofBijection,
            not_le.2 hj,
            Nat.mod_eq_of_lt (show (j : ℕ) + 1 < D.numPoints (.inl z) + 1 by omega)]
        · simp [relabelEnd, endVal, hy, hy', movePoint, reboundary, ofBijection]
    · simp [relabelEnd, endVal, moveEnd]
  rw [D.mate_movePoint c hc]
  exact (key _).trans ((D.mate_movePoint c hc (.inl z) hzc 0 e).symm.trans
    (congrArg _ (key e).symm))

end JacobiDiagram

namespace JacobiSpace

variable (hc : 0 < D.numPoints c)

/-- The attachments at the vertices of another circle cancel by STU. -/
theorem sum_graftClass_circle (z : Fin X.numCircles) (hzc : (.inl z : X.Component) ≠ c) :
    ∑ q, graftClass R D c hc (pointEnd (.inl z) q) = 0 := by
  let T : Fin (D.numPoints (.inl z) + 1) → StarredSpace R X C := fun q =>
    cls R (D.movePoint c hc (.inl z) hzc q)
  have hT : ∀ q : Fin (D.numPoints (.inl z)),
      graftClass R D c hc (pointEnd (.inl z) q) = T q.castSucc - T q.succ := fun q => by
    rw [graftClass_of_ne D c hc fun h => hzc (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))),
      cls_eq_of_iso (Classical.choice (D.mergePoints_movePoint c hc _ hzc q)), cls_stu,
      D.swapPoints_movePoint c hc _ hzc q]
  rw [Finset.sum_congr rfl fun q _ => hT q, Finset.sum_sub_distrib, sub_eq_zero]
  have h1 := Fin.sum_univ_succ T
  have h2 := Fin.sum_univ_castSucc T
  have h0 : T (Fin.last _) = T 0 :=
    cls_eq_of_iso (Classical.choice (D.movePoint_last c hc z hzc))
  rw [h1, h0, add_comm] at h2
  exact (add_right_cancel h2).symm

end JacobiSpace

end Canon.FiniteType
