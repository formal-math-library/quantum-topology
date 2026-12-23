/-
Paths round the puncture at the head of a collapsed edge.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Deletion
import Canon.Lemmas.Surface.FatGraph.CompositeStrands

/-!
# Turns at the head of a collapsed edge

In the blown up graph the two ends of an edge are joined by the edge, and the head may be a
circle round a puncture.  Paths there are counted by the signed number of darts of the circle
which they pass.

## Main definitions

* `Surface.FatGraph.signedArc`: the path round a circle by an integer number of darts.
* `Surface.FatGraph.toHead`: the path from an end of the edge to the head.
* `Surface.FatGraph.headLink`: the path between darts of the two ends with a number of turns.

## Main results

* `Surface.FatGraph.pathEquiv_signedArc_add`, `Surface.FatGraph.pathEquiv_headLink_trans`: these
  paths compose by adding the numbers.
* `Surface.FatGraph.FatMap.arcLen_eq_headPos`: arcs of a fat map at the head.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G K : FatGraph} {e : G.Dart}

/-! ### Signed arcs -/

/-- The path round a circle from a dart on by an integer number of darts; nothing at an unmarked
vertex. -/
def signedArc (G : FatGraph) (a : G.Dart) (n : ℤ) : List G.blowUp.Dart :=
  if 0 ≤ n then G.circleArc n.toNat a
  else G.blowUp.revWalk (G.circleArc (-n).toNat ((G.σ ^ n) a))

theorem signedArc_natCast (a : G.Dart) (k : ℕ) : G.signedArc a k = G.circleArc k a := by
  simp [signedArc]

@[simp] theorem signedArc_zero (a : G.Dart) : G.signedArc a 0 = [] := by
  simp [signedArc, circleArc]

theorem zpow_mem_marked_iff (a : G.Dart) (n : ℤ) : (G.σ ^ n) a ∈ G.marked ↔ a ∈ G.marked :=
  (SameVertex.mem_marked (a := a) ⟨n, rfl⟩).symm

theorem signedArc_of_notMem {a : G.Dart} (h : a ∉ G.marked) (n : ℤ) : G.signedArc a n = [] := by
  have h' : (G.σ ^ n) a ∉ G.marked := fun k => h ((zpow_mem_marked_iff a n).1 k)
  unfold signedArc
  split_ifs
  · exact circleArc_of_notMem h _
  · rw [circleArc_of_notMem h', revWalk_nil]

theorem pathEquiv_signedArc_succ (a : G.Dart) (n : ℤ) :
    G.blowUp.PathEquiv (G.signedArc a n ++ G.circleArc 1 ((G.σ ^ n) a))
      (G.signedArc a (n + 1)) := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by simp, signedArc_natCast, signedArc_natCast,
      zpow_natCast, circleArc_add]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n).toNat - 1, by omega⟩
    have hb : (G.σ ^ (-(j : ℤ))) a = G.σ ((G.σ ^ (-((j : ℤ) + 1))) a) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      omega
    have hs : ∀ k : ℕ, G.signedArc a (-(k : ℤ)) =
        G.blowUp.revWalk (G.circleArc k ((G.σ ^ (-(k : ℤ))) a)) := by
      intro k
      rcases k.eq_zero_or_pos with rfl | hk
      · simp [circleArc]
      · rw [signedArc, if_neg (by omega), show (-(-(k : ℤ))).toNat = k by omega]
    rw [show -((j : ℤ) + 1) + 1 = -(j : ℤ) by omega, hs j, hb]
    have h1 := hs (j + 1)
    rw [show -(((j + 1 : ℕ) : ℤ)) = -((j : ℤ) + 1) by simp] at h1
    rw [h1, Nat.add_comm j 1, circleArc_add, pow_one, revWalk_append, List.append_assoc]
    simpa using (PathEquiv.refl (G.blowUp.revWalk (G.circleArc j
      (G.σ ((G.σ ^ (-((j : ℤ) + 1))) a))))).append
      (pathEquiv_revWalk_self (G.circleArc 1 ((G.σ ^ (-((j : ℤ) + 1))) a)))

/-- Signed arcs add. -/
theorem pathEquiv_signedArc_add (a : G.Dart) (n m : ℤ) :
    G.blowUp.PathEquiv (G.signedArc a n ++ G.signedArc ((G.σ ^ n) a) m)
      (G.signedArc a (n + m)) := by
  induction m using Int.induction_on with
  | zero => simp [PathEquiv.refl]
  | succ m ih =>
    have h₁ := pathEquiv_signedArc_succ ((G.σ ^ n) a) (m : ℤ)
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm (m : ℤ) n] at h₁
    refine ((PathEquiv.refl _).append h₁.symm).trans ?_
    rw [← List.append_assoc, ← add_assoc n (m : ℤ) 1]
    exact (ih.append (PathEquiv.refl _)).trans (pathEquiv_signedArc_succ a _)
  | pred m ih =>
    have h₁ := pathEquiv_signedArc_succ ((G.σ ^ n) a) (-(m : ℤ) - 1)
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm (-(m : ℤ) - 1) n, sub_add_cancel] at h₁
    have h₂ := pathEquiv_signedArc_succ a (n + (-(m : ℤ) - 1))
    rw [show n + (-(m : ℤ) - 1) + 1 = n + -(m : ℤ) by omega] at h₂
    set c := G.circleArc 1 ((G.σ ^ (n + (-(m : ℤ) - 1))) a)
    have hc : ∀ {l l' : List G.blowUp.Dart}, G.blowUp.PathEquiv (l ++ c) l' →
        G.blowUp.PathEquiv l (l' ++ G.blowUp.revWalk c) := fun {l l'} h => by
      refine PathEquiv.trans ?_ (h.append (PathEquiv.refl (G.blowUp.revWalk c)))
      rw [List.append_assoc]
      simpa using ((PathEquiv.refl l).append (pathEquiv_self_revWalk c)).symm
    refine ((PathEquiv.refl _).append (hc h₁)).trans ?_
    rw [← List.append_assoc]
    exact (ih.append (PathEquiv.refl _)).trans (hc h₂).symm

/-! ### The two ends of an edge -/

/-- The path from the vertex of a dart at an end of the edge to the head. -/
def toHead (G : FatGraph) (e d : G.Dart) : List G.blowUp.Dart :=
  if G.SameVertex e d then [Sum.inl e] else []

/-- The place of a dart at the head, counted from the reverse of the edge; a dart at the tail is
counted as the reverse of the edge. -/
def headPos (G : FatGraph) (e d : G.Dart) : ℕ :=
  G.steps (G.τ e) (G.insertBase e d) % G.steps (G.τ e) (G.τ e)

/-- The path between the vertices of two darts at the ends of the edge which turns `k` times
round the head. -/
def headLink (G : FatGraph) (e x y : G.Dart) (k : ℤ) : List G.blowUp.Dart :=
  G.toHead e x ++
    G.signedArc (G.insertBase e x)
      ((G.headPos e y : ℤ) - G.headPos e x + G.steps (G.τ e) (G.τ e) * k) ++
    G.blowUp.revWalk (G.toHead e y)

theorem insertBase_of_right (he : G.IsCollapsibleEdge e) {d : G.Dart}
    (h : G.SameVertex (G.τ e) d) : G.insertBase e d = d :=
  if_neg fun k => he.not_loop (k.trans h.symm)

theorem sameVertex_insertBase {d : G.Dart} (h : G.AtEnds e d) :
    G.SameVertex (G.τ e) (G.insertBase e d) := by
  unfold insertBase
  split_ifs with h'
  · exact SameVertex.refl _ _
  · exact h.resolve_left h'

theorem zpow_headPos {d : G.Dart} (h : G.AtEnds e d) :
    (G.σ ^ (G.headPos e d : ℤ)) (G.τ e) = G.insertBase e d := by
  have h0 := pow_steps (sameVertex_insertBase h)
  rw [zpow_natCast, headPos]
  rcases (steps_le_self (sameVertex_insertBase h)).eq_or_lt with k | k
  · rw [k, pow_steps (SameVertex.refl _ _)] at h0
    simp [h0]
  · rw [Nat.mod_eq_of_lt k, h0]

theorem zpow_turns (k : ℤ) :
    (G.σ ^ ((G.steps (G.τ e) (G.τ e) : ℤ) * k)) (G.τ e) = G.τ e := by
  rw [zpow_mul]
  refine Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ?_ k
  rw [zpow_natCast, pow_steps (SameVertex.refl _ _)]

theorem zpow_headLink {x y : G.Dart} (hx : G.AtEnds e x) (hy : G.AtEnds e y) (k : ℤ) :
    (G.σ ^ ((G.headPos e y : ℤ) - G.headPos e x + G.steps (G.τ e) (G.τ e) * k))
      (G.insertBase e x) = G.insertBase e y := by
  rw [← zpow_headPos hx, ← zpow_headPos hy, ← Equiv.Perm.mul_apply, ← zpow_add,
    show (G.headPos e y : ℤ) - G.headPos e x + G.steps (G.τ e) (G.τ e) * k + G.headPos e x =
      G.headPos e y + G.steps (G.τ e) (G.τ e) * k by omega,
    zpow_add, Equiv.Perm.mul_apply, zpow_turns]

/-- Linking paths compose by adding the turns. -/
theorem pathEquiv_headLink_trans {x y : G.Dart} (hx : G.AtEnds e x) (hy : G.AtEnds e y)
    (z : G.Dart) (k l : ℤ) :
    G.blowUp.PathEquiv (G.headLink e x y k ++ G.headLink e y z l)
      (G.headLink e x z (k + l)) := by
  have h := pathEquiv_signedArc_add (G.insertBase e x)
    ((G.headPos e y : ℤ) - G.headPos e x + G.steps (G.τ e) (G.τ e) * k)
    ((G.headPos e z : ℤ) - G.headPos e y + G.steps (G.τ e) (G.τ e) * l)
  rw [zpow_headLink hx hy, show (G.headPos e y : ℤ) - G.headPos e x +
      G.steps (G.τ e) (G.τ e) * k + ((G.headPos e z : ℤ) - G.headPos e y +
      G.steps (G.τ e) (G.τ e) * l) = (G.headPos e z : ℤ) - G.headPos e x +
      G.steps (G.τ e) (G.τ e) * (k + l) by rw [mul_add]; omega] at h
  unfold headLink
  have h' := ((PathEquiv.refl (G.toHead e x)).append h).append
    (PathEquiv.refl (G.blowUp.revWalk (G.toHead e z)))
  refine PathEquiv.trans ?_ h'
  simpa [List.append_assoc] using pathEquiv_append_revWalk_append
    (G.toHead e x ++ G.signedArc (G.insertBase e x)
      ((G.headPos e y : ℤ) - G.headPos e x + G.steps (G.τ e) (G.τ e) * k))
    (G.blowUp.revWalk (G.toHead e y))
    (G.signedArc (G.insertBase e y)
      ((G.headPos e z : ℤ) - G.headPos e y + G.steps (G.τ e) (G.τ e) * l) ++
        G.blowUp.revWalk (G.toHead e z))

theorem pathEquiv_headLink_self (x : G.Dart) : G.blowUp.PathEquiv (G.headLink e x x 0) [] := by
  simp only [headLink, sub_self, mul_zero, add_zero, signedArc_zero, List.append_nil]
  exact pathEquiv_self_revWalk _

theorem headLink_edge (he : G.IsCollapsibleEdge e) :
    G.headLink e e (G.τ e) 0 = ([Sum.inl e] : List G.blowUp.Dart) := by
  have h : G.headPos e (G.τ e) = G.headPos e e := by
    unfold headPos
    rw [insertBase_of_right he (SameVertex.refl _ _), insertBase,
      if_pos (SameVertex.refl _ _)]
  simp [headLink, h, toHead, he.not_loop, SameVertex.refl]

theorem headLink_edge_τ (he : G.IsCollapsibleEdge e) :
    G.headLink e (G.τ e) e 0 = ([Sum.inl (G.τ e)] : List G.blowUp.Dart) := by
  have h : G.headPos e (G.τ e) = G.headPos e e := by
    unfold headPos
    rw [insertBase_of_right he (SameVertex.refl _ _), insertBase,
      if_pos (SameVertex.refl _ _)]
  simp [headLink, h, toHead, he.not_loop, SameVertex.refl]
  rfl

theorem toHead_of_right (he : G.IsCollapsibleEdge e) {d : G.Dart}
    (h : G.SameVertex (G.τ e) d) : G.toHead e d = [] :=
  if_neg fun k => he.not_loop (k.trans h.symm)

theorem headPos_of_left {d : G.Dart} (h : G.SameVertex e d) : G.headPos e d = 0 := by
  rw [headPos, insertBase, if_pos h, Nat.mod_self]

theorem insertBase_mem_marked {d : G.Dart} (h : G.AtEnds e d) :
    G.insertBase e d ∈ G.marked ↔ G.τ e ∈ G.marked :=
  (sameVertex_insertBase h).mem_marked.symm

/-- At an unmarked head the turns do not count. -/
theorem headLink_of_notMem (hm : G.τ e ∉ G.marked) {x : G.Dart} (hx : G.AtEnds e x) (y : G.Dart)
    (k : ℤ) : G.headLink e x y k = G.toHead e x ++ G.blowUp.revWalk (G.toHead e y) := by
  rw [headLink, signedArc_of_notMem fun h => hm ((insertBase_mem_marked hx).1 h), List.append_nil]

/-- Linking paths read backwards. -/
theorem pathEquiv_revWalk_headLink {x y : G.Dart} (hx : G.AtEnds e x) (hy : G.AtEnds e y)
    (k : ℤ) : G.blowUp.PathEquiv (G.blowUp.revWalk (G.headLink e x y k))
      (G.headLink e y x (-k)) := by
  have h := pathEquiv_headLink_trans hy hx y (-k) k
  rw [neg_add_cancel] at h
  have h' := ((h.trans (pathEquiv_headLink_self y)).append
    (PathEquiv.refl (G.blowUp.revWalk (G.headLink e x y k))))
  rw [List.nil_append, List.append_assoc] at h'
  refine h'.symm.trans ?_
  simpa using (PathEquiv.refl (G.headLink e y x (-k))).append
    (pathEquiv_self_revWalk (G.headLink e x y k))

namespace FatMap

/-- The arc between two strands over the head. -/
theorem arcLen_eq_headPos (he : G.IsCollapsibleEdge e) (g : FatMap K G) {x y : g.Strands}
    (hx : G.SameVertex (G.τ e) x.over) (hy : G.SameVertex (G.τ e) y.over) :
    (g.arcLen x y : ℤ) = (G.headPos e y.over : ℤ) - G.headPos e x.over +
      G.steps (G.τ e) (G.τ e) *
        (if G.headPos e x.over < G.headPos e y.over ∨ (x.over = y.over ∧ g.lt x y) then 0
          else 1) := by
  set M := G.steps (G.τ e) (G.τ e) with hM
  have hval : ∀ {d : G.Dart}, G.SameVertex (G.τ e) d →
      G.headPos e d < M ∧ (G.σ ^ G.headPos e d) (G.τ e) = d := fun {d} h => by
    refine ⟨Nat.mod_lt _ (steps_pos (SameVertex.refl _ _)), ?_⟩
    have := zpow_headPos (e := e) (Or.inr h)
    rwa [zpow_natCast, insertBase_of_right he h] at this
  obtain ⟨hpx, hsx⟩ := hval hx
  obtain ⟨hpy, hsy⟩ := hval hy
  by_cases ho : x.over = y.over
  · rw [ho]
    by_cases hl : g.lt x y
    · simp [g.arcLen_of_lt hl, hl]
    · rw [g.arcLen_of_not_lt hl, ← ho]
      have : G.steps x.over x.over = M := by
        have h := steps_pow_pow (a := G.τ e) (i := G.headPos e x.over)
          (j := G.headPos e x.over + M) (by omega) (le_refl _)
        rwa [hsx, pow_add_steps_self, hsx, Nat.add_sub_cancel_left] at h
      simp [hl, this]
  · rw [g.arcLen_of_over_ne ho]
    rcases lt_trichotomy (G.headPos e x.over) (G.headPos e y.over) with k | k | k
    · have h := steps_pow_pow (a := G.τ e) k (by omega)
      rw [hsx, hsy] at h
      rw [h, if_pos (Or.inl k)]
      omega
    · exact absurd (hsx.symm.trans (k ▸ hsy)) ho
    · have h := steps_pow_pow (a := G.τ e) (i := G.headPos e x.over)
        (j := G.headPos e y.over + M) (by omega) (by omega)
      rw [hsx, pow_add_steps_self, hsy] at h
      rw [h, if_neg (by simp [ho, k.not_gt])]
      omega

end FatMap

end FatGraph

end Surface

end
