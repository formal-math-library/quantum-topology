import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Symmetry

/-!
# Deleting components of a diagram

The cable with one parallel of some components and none of the others is the diagram with the
others deleted. For a planar diagram it is checkerboard shaded, any two sets of components cross
an even number of times, and it has as many components as are kept.
-/

noncomputable section

open Finset

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- On a planar code a set of components has a potential over `ZMod 2`: it changes across the
components of the set and across no others. -/
theorem IsPlanar.exists_parityPotential (hD : D.IsPlanar) (t : D.Component → ZMod 2) :
    ∃ p : Fin D.numCrossings × Fin 4 → ZMod 2, (∀ x, p (D.turn x) = p x + t (D.componentOf x)) ∧
      ∀ x, p (D.edge x) = p x + t (D.componentOf x) := by
  have hsum : ∀ c, ∑ s, t (D.componentOf (c, s)) = 0 := fun c => by
    have h0 := D.componentOf_opposite (c, 0)
    have h1 := D.componentOf_opposite (c, 1)
    simp only [opposite, show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl]
      at h0 h1
    rw [Fin.sum_univ_four, h0, h1]
    ring_nf
    simp [CharTwo.two_eq_zero]
  obtain ⟨f, hf⟩ := hD.exists_faceBoundary_eq (g := fun x => t (D.componentOf x))
    (fun x => congrArg t (D.componentOf_edge x)) hsum
  refine ⟨fun x => f (Quotient.mk'' x), fun x => ?_, fun x => ?_⟩
  · have h := congrFun hf x
    simp only [faceBoundary, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h := congrFun hf (D.edge x)
    simp only [faceBoundary, LinearMap.coe_mk, AddHom.coe_mk, D.componentOf_edge] at h
    rw [show (Quotient.mk'' (D.turn (D.edge x)) : Quotient D.faceSetoid) = Quotient.mk'' x from
      Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))] at h
    rw [← h, add_comm (f (Quotient.mk'' x)), add_assoc, CharTwo.add_self_eq_zero, add_zero]

end UnorientedDiagram

namespace LinkDiagram

open UnorientedDiagram

variable (D : LinkDiagram)

/-- Passing through a visit and along the next edge changes a potential by the value at the
strand that is crossed. -/
theorem potential_nextVisit {t : D.Component → ZMod 2}
    {p : Fin D.numCrossings × Fin 4 → ZMod 2}
    (hturn : ∀ x, p (D.turn x) = p x + t (D.componentOf x))
    (hedge : ∀ x, p (D.edge x) = p x + t (D.componentOf x)) (v : Fin D.numCrossings × Bool) :
    p (v.1, D.outSlot v.1 v.2) =
        p (v.1, D.inSlot v.1 v.2) + t (D.componentAt v) + t (D.componentAt (v.1, !v.2)) ∧
      p ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        p (v.1, D.inSlot v.1 v.2) + t (D.componentAt (v.1, !v.2)) := by
  set x : Fin D.numCrossings × Fin 4 := (v.1, D.inSlot v.1 v.2) with hx
  have hopp : D.turn (D.turn x) = (v.1, D.outSlot v.1 v.2) := by
    obtain ⟨c, b⟩ := v
    cases b <;> cases hp : D.isPositive c <;> simp [hx, turn, inSlot, outSlot, hp]
  have hother : D.componentOf (D.turn x) = D.componentAt (v.1, !v.2) := by
    rw [← D.componentAt_visitOfSlot]
    congr 1
    obtain ⟨c, b⟩ := v
    cases b <;> cases hp : D.isPositive c <;> simp [hx, turn, inSlot, visitOfSlot, hp]
  have h1 : p (v.1, D.outSlot v.1 v.2) =
      p x + t (D.componentAt v) + t (D.componentAt (v.1, !v.2)) := by
    rw [← hopp, hturn, hturn, hother]
    rfl
  refine ⟨h1, ?_⟩
  have hnext : D.edge (v.1, D.outSlot v.1 v.2) =
      ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) :=
    D.edge_outSlot v.1 v.2
  have hcomp : D.componentOf (v.1, D.outSlot v.1 v.2) = D.componentAt v := by
    rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]
  rw [← hnext, hedge, h1, hcomp, add_right_comm _ (t (D.componentAt v)), add_assoc _ _ (t _),
    CharTwo.add_self_eq_zero, add_zero]

/-- On a planar diagram the visits of the components weighted by `s` to crossings with those
weighted by `t` are even in number. -/
theorem sum_componentAt_mul_eq_zero (hD : D.IsPlanar) (s t : D.Component → ZMod 2) :
    ∑ v : Fin D.numCrossings × Bool,
      s (D.componentAt v) * t (D.componentAt (v.1, !v.2)) = 0 := by
  obtain ⟨p, hturn, hedge⟩ := hD.exists_parityPotential t
  let P : Fin D.numCrossings × Bool → ZMod 2 := fun v => p (v.1, D.inSlot v.1 v.2)
  have h : ∀ v, s (D.componentAt v) * t (D.componentAt (v.1, !v.2)) =
      s (D.componentAt (D.nextVisit v)) * P (D.nextVisit v) + s (D.componentAt v) * P v := by
    intro v
    rw [D.componentAt_nextVisit, show P (D.nextVisit v) = _ from
      (D.potential_nextVisit hturn hedge v).2, ← mul_add, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add]
  rw [sum_congr rfl fun v _ => h v, sum_add_distrib,
    Equiv.sum_comp D.nextVisit fun v => s (D.componentAt v) * P v, CharTwo.add_self_eq_zero]

variable (j : D.Component → ℕ)

/-- The crossing of the diagram in whose place a crossing of the cable stands. -/
def cableBase (x : Fin (D.cable j).numCrossings) : Fin D.numCrossings :=
  ((D.cableNumbering j).symm x).1

/-- Both strands at a crossing beneath the cable have a parallel. -/
theorem strandCopies_cableBase_pos (x : Fin (D.cable j).numCrossings) (b : Bool) :
    0 < D.strandCopies j (D.cableBase j x, b) := by
  cases b
  · exact ((D.cableNumbering j).symm x).2.1.pos
  · exact ((D.cableNumbering j).symm x).2.2.pos

theorem fst_cableVisitEquiv (g : D.CableCrossing j) (b : Bool) :
    (D.cableVisitEquiv j (g, b)).1 = (g.1, b) := by
  obtain ⟨c, a, e⟩ := g
  cases b <;> rfl

theorem fst_cableVisitEquiv_symm (a : D.CableVisit j) :
    (((D.cableVisitEquiv j).symm a).1.1, ((D.cableVisitEquiv j).symm a).2) = a.1 := by
  conv_rhs => rw [← (D.cableVisitEquiv j).apply_symm_apply a]
  rw [fst_cableVisitEquiv]

variable {j} (hj : ∀ i, j i ≤ 1)
include hj

/-- With at most one parallel a crossing gives at most one crossing of the cable. -/
theorem cableBase_injective : Function.Injective (D.cableBase j) := fun x y h => by
  apply (D.cableNumbering j).symm.injective
  rcases hx : (D.cableNumbering j).symm x with ⟨c, a, e⟩
  rcases hy : (D.cableNumbering j).symm y with ⟨c', a', e'⟩
  obtain rfl : c = c' := by simpa [cableBase, hx, hy] using h
  have h1 : D.strandCopies j (c, false) ≤ 1 := hj _
  have h2 : D.strandCopies j (c, true) ≤ 1 := hj _
  have := a.isLt; have := a'.isLt; have := e.isLt; have := e'.isLt
  obtain rfl : a = a' := Fin.ext (by omega)
  obtain rfl : e = e' := Fin.ext (by omega)
  rfl

/-- The next visit in the cable is over the next visit at which a kept strand is crossed. -/
theorem exists_cableBase_nextVisit (w : Fin (D.cable j).numCrossings × Bool) :
    ∃ t, D.nextVisit^[t + 1] (D.cableBase j w.1, w.2) =
        (D.cableBase j ((D.cable j).nextVisit w).1, ((D.cable j).nextVisit w).2) ∧
      ∀ k < t, D.crossedCopies j (D.nextVisit^[k + 1] (D.cableBase j w.1, w.2)) = 0 := by
  obtain ⟨x, b⟩ := w
  set a := D.cableVisitEquiv j ((D.cableNumbering j).symm x, b) with ha
  have ha1 : a.1 = (D.cableBase j x, b) := D.fst_cableVisitEquiv j _ _
  have hpos : 0 < D.crossedCopies j (D.cableBase j x, b) := D.strandCopies_cableBase_pos j x (!b)
  have hn : (D.cableBase j ((D.cable j).nextVisit (x, b)).1, ((D.cable j).nextVisit (x, b)).2) =
      (D.nextCrossed j ⟨a.1, a.2.2.pos⟩).1 := by
    have hσ : (D.cable j).nextVisit = _ := nextVisit_ofSuccessor _ _ _
    rw [hσ]
    change (((D.cableNumbering j).symm
        (D.cableNumbering j ((D.cableVisitEquiv j).symm (D.cableSuccessor j a)).1)).1,
      ((D.cableVisitEquiv j).symm (D.cableSuccessor j a)).2) = _
    rw [Equiv.symm_apply_apply, fst_cableVisitEquiv_symm, cableSuccessor]
    have : D.crossedCopies j a.1 ≤ 1 := hj _
    simp only [Equiv.coe_fn_mk, dif_neg (show ¬(a.2.2 : ℕ) + 1 < D.crossedCopies j a.1 by omega)]
  refine ⟨returnTime D.nextVisit (fun v => 0 < D.crossedCopies j v) (D.cableBase j x, b), ?_,
    fun k hk => Nat.eq_zero_of_not_pos
      ((returnTime_spec D.nextVisit (fun v => 0 < D.crossedCopies j v) hpos).2 k hk)⟩
  rw [hn, ← ha1]
  rfl

/-- Two visits of the cable are on one component exactly when those beneath are. -/
theorem componentAt_cable_eq_iff (w w' : Fin (D.cable j).numCrossings × Bool) :
    (D.cable j).componentAt w = (D.cable j).componentAt w' ↔
      D.componentAt (D.cableBase j w.1, w.2) = D.componentAt (D.cableBase j w'.1, w'.2) := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := (D.cable j).exists_iterate_nextVisit h
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨t, ht, -⟩ := D.exists_cableBase_nextVisit hj ((D.cable j).nextVisit^[n] w)
      rw [← ht, D.componentAt_iterate_nextVisit]
      exact ih
  · intro h
    obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit h
    clear h
    induction n using Nat.strong_induction_on generalizing w with
    | h n ih =>
      obtain rfl | hn0 := Nat.eq_zero_or_pos n
      · simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at hn
        rw [show w = w' from Prod.ext (D.cableBase_injective hj hn.1) hn.2]
      obtain ⟨t, ht, htk⟩ := D.exists_cableBase_nextVisit hj w
      have htn : t + 1 ≤ n := by
        by_contra hlt
        have := htk (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega, hn] at this
        exact absurd this (D.strandCopies_cableBase_pos j w'.1 (!w'.2)).ne'
      rw [← (D.cable j).componentAt_nextVisit w]
      refine ih (n - (t + 1)) (by omega) _ ?_
      rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel htn, hn]

/-- A marking of the corners that is constant round the faces and changes across the kept
components only shades the diagram with the others deleted. -/
theorem exists_shading_cable_eq {σ : Fin D.numCrossings × Fin 4 → Bool}
    (hface : ∀ x, σ (D.turn (D.edge x)) = σ x)
    (hturn : ∀ x, σ (D.turn x) = xor (σ x) (decide (j (D.componentOf x) = 1))) :
    ∃ s : (D.cable j).Shading, ∀ x, s.shaded x = σ (D.cableBase j x.1, x.2) := by
  have hone : ∀ x b, j (D.componentAt (D.cableBase j x, b)) = 1 := fun x b =>
    le_antisymm (hj _) (D.strandCopies_cableBase_pos j x b)
  let P : Fin D.numCrossings × Bool → Bool := fun v => σ (v.1, D.inSlot v.1 v.2)
  have hstep : ∀ v, P (D.nextVisit v) =
        xor (P v) (decide (j (D.componentAt (v.1, !v.2)) = 1)) ∧
      σ (v.1, D.outSlot v.1 v.2) = xor (xor (P v) (decide (j (D.componentAt (v.1, !v.2)) = 1)))
        (decide (j (D.componentAt v) = 1)) := fun v => by
    set x : Fin D.numCrossings × Fin 4 := D.turn (v.1, D.outSlot v.1 v.2) with hx
    have hin : D.turn x = (v.1, D.inSlot v.1 v.2) := by
      obtain ⟨c, b⟩ := v
      cases b <;> cases hp : D.isPositive c <;> simp [hx, turn, inSlot, outSlot, hp]
    have hcomp : D.componentOf x = D.componentAt (v.1, !v.2) := by
      rw [← D.componentAt_visitOfSlot]
      congr 1
      obtain ⟨c, b⟩ := v
      cases b <;> cases hp : D.isPositive c <;> simp [hx, turn, outSlot, visitOfSlot, hp]
    have h1 := hturn x
    rw [hin, hcomp] at h1
    have h2 : σ x = xor (P v) (decide (j (D.componentAt (v.1, !v.2)) = 1)) := by
      rw [show P v = _ from h1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have hnext : D.edge ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        (v.1, D.outSlot v.1 v.2) := by
      rw [show ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        D.edge (v.1, D.outSlot v.1 v.2) from (D.edge_outSlot v.1 v.2).symm, D.edge_edge]
    have h3 := hface ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2)
    rw [hnext] at h3
    refine ⟨h3.symm.trans h2, ?_⟩
    have h4 := hturn (v.1, D.outSlot v.1 v.2)
    rw [show D.componentOf (v.1, D.outSlot v.1 v.2) = D.componentAt v by
      rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]] at h4
    rw [← h2, show σ x = _ from h4, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  let χ : Fin (D.cable j).numCrossings × Fin 4 → Bool := fun x => σ (D.cableBase j x.1, x.2)
  have hout : ∀ w : Fin (D.cable j).numCrossings × Bool,
      χ ((D.cable j).edge (w.1, (D.cable j).outSlot w.1 w.2)) =
        !χ (w.1, (D.cable j).outSlot w.1 w.2) := by
    intro w
    rw [show (D.cable j).edge (w.1, (D.cable j).outSlot w.1 w.2) = (((D.cable j).nextVisit w).1,
      (D.cable j).inSlot ((D.cable j).nextVisit w).1 ((D.cable j).nextVisit w).2) from
      (D.cable j).edge_outSlot w.1 w.2]
    obtain ⟨t, ht, htk⟩ := D.exists_cableBase_nextVisit hj w
    let v₀ : Fin D.numCrossings × Bool := (D.cableBase j w.1, w.2)
    have hP : ∀ k ≤ t, P (D.nextVisit^[k + 1] v₀) = !P v₀ := by
      intro k hk
      induction k with
      | zero =>
        refine (hstep v₀).1.trans ?_
        rw [hone]
        simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', (hstep _).1]
        have h0 := htk k (by omega)
        simp only [crossedCopies, strandCopies] at h0
        rw [h0]
        simpa using ih (by omega)
    have h := hP t le_rfl
    rw [show D.nextVisit^[t + 1] v₀ = _ from ht] at h
    have h1 : χ (w.1, (D.cable j).outSlot w.1 w.2) = P v₀ :=
      (hstep v₀).2.trans (by rw [hone, hone]; simp)
    rw [h1]
    exact h
  refine ⟨⟨χ, fun x => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · cases hx : (D.cable j).isOutgoing x
    · have hy : (D.cable j).isOutgoing ((D.cable j).edge x) = true := by
        rw [isOutgoing_edge, hx]; rfl
      have h := hout ((D.cable j).visitOfSlot ((D.cable j).edge x))
      rw [(D.cable j).outSlot_visitOfSlot hy, (D.cable j).edge_edge] at h
      rw [h, Bool.not_not]
    · have h := hout ((D.cable j).visitOfSlot x)
      rwa [(D.cable j).outSlot_visitOfSlot hx] at h
  · refine (hturn (D.cableBase j x.1, x.2)).trans ?_
    rw [← D.componentAt_visitOfSlot,
      show j (D.componentAt (D.visitOfSlot (D.cableBase j x.1, x.2))) = 1 from hone _ _]
    simp [χ]

/-- Deleting components from a planar diagram leaves a checkerboard shaded diagram. -/
theorem nonempty_shading_cable (hD : D.IsPlanar) : Nonempty (D.cable j).Shading := by
  obtain ⟨p, hturn, hedge⟩ := hD.exists_parityPotential fun i => (j i : ZMod 2)
  have hbit : ∀ (a : ZMod 2) (n : ℕ), n ≤ 1 →
      decide (a + (n : ZMod 2) = 1) = xor (decide (a = 1)) (decide (n = 1)) := by
    intro a n hn
    interval_cases n <;> revert a <;> decide
  obtain ⟨s, -⟩ := D.exists_shading_cable_eq hj (σ := fun x => decide (p x = 1))
    (fun x => by
      rw [hturn, hedge, D.componentOf_edge, add_assoc, CharTwo.add_self_eq_zero, add_zero])
    fun x => by simp only [hturn, hbit _ _ (hj _)]
  exact ⟨s⟩

/-- The cable with one parallel of some components has that many components. -/
theorem numComponents_cable_of_le_one : (D.cable j).numComponents = ∑ i, j i := by
  classical
  let F : Fin (D.cable j).numCrossings × Fin 4 → D.Component := fun x =>
    D.componentOf (D.cableBase j x.1, x.2)
  have hF : ∀ x, F x = D.componentAt (D.cableBase j ((D.cable j).visitOfSlot x).1,
      ((D.cable j).visitOfSlot x).2) := fun x =>
    (D.componentAt_visitOfSlot (D.cableBase j x.1, x.2)).symm
  have hiff : ∀ x y, F x = F y ↔ (D.cable j).componentSlots x = (D.cable j).componentSlots y := by
    intro x y
    rw [hF, hF, ← D.componentAt_cable_eq_iff hj, componentAt_visitOfSlot, componentAt_visitOfSlot]
    simp only [componentOf, Sum.inl.injEq, Subtype.mk.injEq]
  have hcard : numClassesUnder (D.cable j).edge (D.cable j).opposite =
      (Finset.univ.image F).card := by
    change (Finset.univ.image (D.cable j).componentSlots).card = _
    refine Finset.card_bij (fun S hS => F (Finset.mem_image.1 hS).choose) ?_ ?_ ?_
    · exact fun S hS => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro S hS S' hS' h
      rw [← (Finset.mem_image.1 hS).choose_spec.2, ← (Finset.mem_image.1 hS').choose_spec.2]
      exact (hiff _ _).1 h
    · intro i hi
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
      have hx : (D.cable j).componentSlots x ∈ Finset.univ.image (D.cable j).componentSlots :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨_, hx, (hiff _ _).2 (Finset.mem_image.1 hx).choose_spec.2⟩
  set Q : D.Component → Prop := fun i => ∀ v, D.componentAt v = i → D.crossedCopies j v = 0
  have himage : Finset.univ.image F = Finset.univ.filter fun i => ¬Q i ∧ j i = 1 := by
    ext i
    simp only [mem_image, mem_univ, true_and, mem_filter, Q, not_forall, exists_prop]
    constructor
    · rintro ⟨x, rfl⟩
      have hv := hF x
      refine ⟨⟨_, hv.symm, (D.strandCopies_cableBase_pos j _ _).ne'⟩, ?_⟩
      have h1 := hj (F x)
      have h2 : 0 < j (F x) := by rw [hv]; exact D.strandCopies_cableBase_pos j _ _
      omega
    · rintro ⟨⟨⟨c, b⟩, hc, hv⟩, hi⟩
      have hpos : ∀ d, 0 < D.strandCopies j (c, d) := fun d => by
        obtain rfl | rfl : d = b ∨ d = !b := by cases d <;> cases b <;> simp
        · simp only [strandCopies, hc, hi, zero_lt_one]
        · exact Nat.pos_of_ne_zero hv
      let x := D.cableNumbering j ⟨c, ⟨0, hpos false⟩, ⟨0, hpos true⟩⟩
      refine ⟨(x, (D.cable j).inSlot x b), (hF _).trans ?_⟩
      erw [visitOfSlot_inSlot]
      rw [← hc]
      simp [cableBase, x]
  have hfree : (D.cable j).numFreeCircles = ∑ i ∈ univ.filter Q, j i := rfl
  rw [UnorientedDiagram.numComponents, hcard, himage, hfree,
    ← sum_filter_add_sum_filter_not univ Q, add_comm, add_left_cancel_iff,
    ← filter_filter, card_filter]
  exact sum_congr rfl fun i _ => by have := hj i; split_ifs <;> omega

omit hj in
/-- The writhe of a cable: each crossing counted with the numbers of parallels of its strands. -/
theorem writhe_cable_eq_sum :
    (D.cable j).writhe =
      ∑ c, D.sign c * ((j (D.componentAt (c, false)) * j (D.componentAt (c, true)) : ℕ) : ℤ) := by
  rw [writhe]
  refine (Fintype.sum_equiv (D.cableNumbering j).symm _
    (fun g : D.CableCrossing j => D.sign g.1) fun x => rfl).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  erw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [strandCopies]
  push_cast
  ring

end LinkDiagram

end Canon

end
