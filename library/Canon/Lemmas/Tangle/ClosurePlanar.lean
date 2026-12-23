/-
Euler's formula for a tangle diagram code from the planarity of a closed-up link diagram code.
-/
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Tangle.ClosureSum
import Canon.Lemmas.Tangle.Flow
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Tangle.Raw.LinkCode
import Canon.Lemmas.TemperleyLieb.Rank

/-!
# Euler's formula from a planar closure

Let `D` be a tangle diagram code with `2 N` end points on the bottom line and none on the top
line.  Add to `D` the crossings of a sweep, then crossings along any word, and join the bottom
end points in consecutive pairs.  If the link diagram code so obtained is planar, then `D`
itself, drawn on the sphere with the region outside the strip contracted to a vertex, satisfies
Euler's formula: `TangleB.RawPD.euler_of_isPlanar_closeCups`.

The proof uses the criterion `CombinatorialMapB.euler_of_integer_cycles_coboundaries`: it is
enough that every integer flow on `D` has a face potential.

* A flow on a diagram extends to the diagram with a crossing added at two neighbouring bottom end
  points (`TangleB.RawPD.swapFlow`, `TangleB.RawPD.IsFlow.swap`): the new bottom end points carry
  the sum of the two old values and zero.  Along a sweep the values at the end points are collected
  in this way at the first end point, where their sum vanishes.
* A face potential on the diagram with the crossing added gives one on the diagram
  (`TangleB.RawPD.IsFacePotential.swapLift`).
* A flow that vanishes at the end points is a flow on the closed-up link diagram code; there it
  has a face potential, which is a potential at the crossings of the diagram before closing
  (`TangleB.RawPD.hasCrossingPotentials_of_isPlanar_closeCups`).  Such potentials are inherited from
  a diagram with crossings added (`TangleB.RawPD.HasCrossingPotentials.of_swapWord`).
* After a sweep the diagram ends in a row of crossings (`TangleB.RawPD.IsSwept`), which forces a
  potential at the crossings to take one value next to all the end points; it is then a face
  potential (`TangleB.RawPD.IsSwept.hasFacePotentials`).
-/

open Equiv

namespace TemperleyLiebB

variable {W : Type*} [DecidableEq W]

/-- A splice of two points with opposite values keeps an integer function that changes sign along
every arc. -/
theorem splice_neg {σ : W → W} {c : W → ℤ} (hc : ∀ w, σ w ≠ w → c (σ w) = -c w) {y y' : W}
    (hy : σ y ≠ y) (hy' : σ y' ≠ y') (hyy : c y' = -c y) (w : W) (hw : splice σ y y' w ≠ w) :
    c (splice σ y y' w) = -c w := by
  unfold splice at hw ⊢
  by_cases h1 : w = y ∨ w = y'
  · rw [if_pos h1] at hw
    exact absurd rfl hw
  · rw [if_neg h1] at hw ⊢
    have hwy : w ≠ y := fun e => h1 (Or.inl e)
    have hwy' : w ≠ y' := fun e => h1 (Or.inr e)
    by_cases h2 : σ w = y
    · rw [if_pos h2]
      have e1 := hc w (fun e => hwy (e.symm.trans h2))
      rw [h2] at e1
      have e2 := hc y' hy'
      omega
    · rw [if_neg h2] at hw ⊢
      by_cases h3 : σ w = y'
      · rw [if_pos h3]
        have e1 := hc w (fun e => hwy' (e.symm.trans h3))
        rw [h3] at e1
        have e2 := hc y hy
        omega
      · rw [if_neg h3] at hw ⊢
        exact hc w hw

/-- Joining pairs of points with opposite values keeps an integer function that changes sign
along every arc. -/
theorem foldl_joinStep_neg {c : W → ℤ} (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ) (D : Set W), IsPairing σ D → Joinable D L →
      (∀ w, σ w ≠ w → c (σ w) = -c w) → (∀ y ∈ L, c y.2 = -c y.1) →
      ∀ w, (L.foldl joinStep (σ, n)).1 w ≠ w → c ((L.foldl joinStep (σ, n)).1 w) = -c w := by
  induction L with
  | nil => intro σ n D _ _ hc _ w hw; exact hc w hw
  | cons y L ih =>
    intro σ n D hP hj hc hL
    obtain ⟨h1, h2, h3, h4⟩ := hj
    rw [List.foldl_cons]
    refine ih _ _ _ (isPairing_splice hP h1 h2 h3) h4 (fun w hw => ?_)
      (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    exact splice_neg hc (fun e => h1 ((hP.2 _).1 e)) (fun e => h2 ((hP.2 _).1 e))
      (hL y List.mem_cons_self) w hw

end TemperleyLiebB

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- The sum of an integer function over the four ends at a crossing. -/
private theorem closurePlanar_sum_four (f : ZMod 4 → ℤ) :
    ∑ i : ZMod 4, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- A potential at the crossings of an integer function `z` on the darts: a rational function `g`
on the ends at the crossings such that along every arc from an end `x` to an end `y` at crossings
`g` takes the same value at `x` and at the end after `y`, and `z x = g x - g y`; and such that
`g` takes the same value at `x` and at the end after `x` when the arc from `x` leads to an end
point. -/
def IsCrossingPotential (C : RawPD a b) (z : C.Dart → ℤ) (g : C.Crossing × ZMod 4 → ℚ) : Prop :=
  (∀ x y, C.edge (Sum.inl x) = Sum.inl y →
      g (y.1, y.2 + 1) = g x ∧ (z (Sum.inl x) : ℚ) = g x - g y) ∧
    ∀ x p, C.edge (Sum.inl x) = Sum.inr p → g (x.1, x.2 + 1) = g x

/-- A flow that vanishes at all end points but one vanishes at this one too. -/
theorem IsFlow.eq_zero_of_forall_ne {C : RawPD a b} {z : C.Dart → ℤ} (hz : C.IsFlow z)
    (p : Fin a ⊕ Fin b) (h : ∀ q, q ≠ p → z (Sum.inr q) = 0) : z (Sum.inr p) = 0 := by
  rw [← hz.sum_inr]
  exact (Fintype.sum_eq_single p h).symm

/-! ### Flows and a crossing added at two neighbouring bottom end points -/

/-- The extension of an integer function on the darts of a diagram to the diagram with a crossing
added at the bottom end points `k` and `k + 1`: the function keeps its values at the new places
of the old darts, the new bottom end point `k` carries the sum of the values at the two old end
points, and the new bottom end point `k + 1` the value zero. -/
def swapFlow (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ) :
    (C.swap k hk front).Dart → ℤ := fun w =>
  Sum.elim z
    (fun i : ZMod 4 =>
      if i = 0 then -(z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) +
        z (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))
      else if i = 3 then z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) +
        z (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
      else 0)
    ((swapRoles C.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm
      ((snocDart C.numCrossings a b).symm w))

/-- The extended function at the new place of a dart. -/
theorem swapFlow_swapLift (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ)
    (d : C.Dart) : C.swapFlow k hk front z (C.swapLift k hk d) = z d := by
  unfold swapFlow swapLift
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The extended function at the new bottom end point `k`. -/
theorem swapFlow_left (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ) :
    C.swapFlow k hk front z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) + z (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) := by
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  show Sum.elim z _ ((swapRoles C.numCrossings a b _ _).symm
    ((snocDart C.numCrossings a b).symm (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)))) = _
  rw [snocDart_symm_inr, swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk),
    swapRoles_left _ _ _ (fin_mk_ne_succ hk)]
  simp [h30]

/-- The extended function at the new bottom end point `k + 1`. -/
theorem swapFlow_right (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ) :
    C.swapFlow k hk front z (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = 0 := by
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  show Sum.elim z _ ((swapRoles C.numCrossings a b _ _).symm
    ((snocDart C.numCrossings a b).symm (Sum.inr (Sum.inl ⟨k + 1, hk⟩)))) = _
  rw [snocDart_symm_inr, swapRoles_symm_apply _ _ _ (fin_mk_ne_succ hk), swapRoles_right]
  simp [h20, h23]

/-- The extended function at an end of a crossing of the old diagram. -/
theorem swapFlow_castSucc (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ)
    (x : C.Crossing × ZMod 4) :
    C.swapFlow k hk front z (Sum.inl (x.1.castSucc, x.2)) = z (Sum.inl x) :=
  (congrArg (C.swapFlow k hk front z) (C.swapLift_inl k hk x)).symm.trans
    (C.swapFlow_swapLift k hk front z (Sum.inl x))

/-- The extended function at an end point other than `k` and `k + 1`. -/
theorem swapFlow_inr (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) (front : Bool) (z : C.Dart → ℤ)
    (p : Fin a ⊕ Fin b) (h0 : p ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)
    (h1 : p ≠ Sum.inl ⟨k + 1, hk⟩) : C.swapFlow k hk front z (Sum.inr p) = z (Sum.inr p) :=
  (congrArg (C.swapFlow k hk front z) (C.swapLift_inr k hk p h0 h1)).symm.trans
    (C.swapFlow_swapLift k hk front z (Sum.inr p))

/-- The extension of a flow is a flow on the diagram with the crossing added. -/
theorem IsFlow.swap {C : RawPD a b} {z : C.Dart → ℤ} (hz : C.IsFlow z) (k : ℕ) (hk : k + 1 < a)
    (front : Bool) : (C.swap k hk front).IsFlow (C.swapFlow k hk front z) := by
  have hanti : ∀ w, C.swapFlow k hk front z ((C.swap k hk front).edge w) =
      -C.swapFlow k hk front z w := by
    intro w
    show C.swapFlow k hk front z (snocDart C.numCrossings a b (C.swapEdge _ _
      ((snocDart C.numCrossings a b).symm w))) = _
    unfold swapFlow
    rw [Equiv.symm_apply_apply, swapEdge, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    generalize (swapRoles C.numCrossings a b ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩).symm
      ((snocDart C.numCrossings a b).symm w) = y
    rcases y with d | i
    · exact hz.1 d
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
      have r0 : revFour 0 = 3 := by decide
      have r1 : revFour 1 = 2 := by decide
      have r2 : revFour 2 = 1 := by decide
      have r3 : revFour 3 = 0 := by decide
      have h30 : (3 : ZMod 4) ≠ 0 := by decide
      have h10 : (1 : ZMod 4) ≠ 0 := by decide
      have h13 : (1 : ZMod 4) ≠ 3 := by decide
      have h20 : (2 : ZMod 4) ≠ 0 := by decide
      have h23 : (2 : ZMod 4) ≠ 3 := by decide
      rcases hi with rfl | rfl | rfl | rfl
      · simp [r0, h30]
      · simp [r1, h10, h13, h20, h23]
      · simp [r2, h10, h13, h20, h23]
      · simp [r3, h30]
  refine ⟨hanti, fun c => ?_⟩
  induction c using Fin.lastCases with
  | last =>
    have h3 : C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 3)) =
        z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) :=
      (congrArg (C.swapFlow k hk front z) (C.swapLift_left k hk)).symm.trans
        (C.swapFlow_swapLift k hk front z _)
    have h2 : C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 2)) =
        z (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) :=
      (congrArg (C.swapFlow k hk front z) (C.swapLift_right k hk)).symm.trans
        (C.swapFlow_swapLift k hk front z _)
    have h0 : z (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) + z (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
        -C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 0)) :=
      ((C.swapFlow_left k hk front z).symm.trans
        (congrArg (C.swapFlow k hk front z) (C.swap_edge_last_zero k hk front)).symm).trans
        (hanti _)
    have h1 : 0 = -C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 1)) :=
      ((C.swapFlow_right k hk front z).symm.trans
        (congrArg (C.swapFlow k hk front z) (C.swap_edge_last_one k hk front)).symm).trans
        (hanti _)
    have h4 := closurePlanar_sum_four fun i =>
      C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, i))
    refine h4.trans ?_
    show C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 0)) +
      C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 1)) +
      C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 2)) +
      C.swapFlow k hk front z (Sum.inl (Fin.last C.numCrossings, 3)) = 0
    omega
  | cast c =>
    exact (Finset.sum_congr rfl fun i _ => C.swapFlow_castSucc k hk front z (c, i)).trans (hz.2 c)

/-- The turn about the region outside the strip takes the bottom end point `k + 1` to the bottom
end point `k`. -/
theorem rotPerm_inr_inl_succ (C : RawPD a b) (k : ℕ) (hk : k + 1 < a) :
    C.rotPerm (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
      Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  have e1 : boundaryEquiv a b (Sum.inl ⟨k + 1, hk⟩) = ⟨k + 1, by omega⟩ := rfl
  have e0 : boundaryEquiv a b (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩) = ⟨k, by omega⟩ := rfl
  rw [rotPerm_apply_inr, e1, finRotate_symm_apply_succ k (by omega), ← e0,
    Equiv.symm_apply_apply]

/-- A face potential on the diagram with a crossing added at two neighbouring bottom end points
gives a face potential on the diagram itself, by its values at the new places of the darts. -/
theorem IsFacePotential.swapLift {C : RawPD a b} {k : ℕ} {hk : k + 1 < a} {front : Bool}
    {z' : (C.swap k hk front).Dart → ℤ} {g' : (C.swap k hk front).Dart → ℚ}
    (h : (C.swap k hk front).IsFacePotential z' g') :
    C.IsFacePotential (fun d => z' (C.swapLift k hk d)) (fun d => g' (C.swapLift k hk d)) := by
  obtain ⟨hf, hd⟩ := h
  have hf' : ∀ w, g' ((C.swap k hk front).rotPerm w) = g' ((C.swap k hk front).edge w) := by
    intro w
    have h1 := hf ((C.swap k hk front).edge w)
    rw [(C.swap k hk front).edge_edge] at h1
    exact h1
  have e12 : (1 : ZMod 4) + 1 = 2 := by decide
  have e23 : (2 : ZMod 4) + 1 = 3 := by decide
  have e30 : (3 : ZMod 4) + 1 = 0 := by decide
  -- an end point other than `k` has the same potential at its new place
  have hstar : ∀ q : Fin a ⊕ Fin b, q ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ →
      g' (C.swapLift k hk (Sum.inr q)) = g' (Sum.inr q) := by
    intro q hq
    by_cases hq' : q = Sum.inl ⟨k + 1, hk⟩
    · have h1 := hf' (Sum.inl (Fin.last C.numCrossings, 1))
      rw [rotPerm_apply_inl, e12] at h1
      rw [hq']
      exact (congrArg g' (C.swapLift_right k hk)).trans
        (h1.trans (congrArg g' (C.swap_edge_last_one k hk front)))
    · exact congrArg g' (C.swapLift_inr k hk q hq hq')
  have hinj : ∀ p q : Fin a ⊕ Fin b, C.rotPerm (Sum.inr p) = C.rotPerm (Sum.inr q) → p = q :=
    fun p q e => Sum.inr_injective (C.rotPerm.injective e)
  have hrot := C.rotPerm_inr_inl_succ k hk
  have key : ∀ y, g' (C.swapLift k hk (C.rotPerm y)) =
      g' ((C.swap k hk front).rotPerm (C.swapLift k hk y)) := by
    rintro (x | p)
    · rw [rotPerm_apply_inl, swapLift_inl, swapLift_inl]
      exact (congrArg g' ((C.swap k hk front).rotPerm_apply_inl (x.1.castSucc, x.2))).symm
    · obtain ⟨q, hq, hq'⟩ : ∃ q, C.rotPerm (Sum.inr p) = Sum.inr q ∧
          (C.swap k hk front).rotPerm (Sum.inr p) = Sum.inr q := ⟨_, rfl, rfl⟩
      by_cases hp1 : p = Sum.inl ⟨k + 1, hk⟩
      · rw [hp1, hrot]
        have h1 := (C.swap k hk front).rotPerm_apply_inl (Fin.last C.numCrossings, 2)
        rw [e23] at h1
        exact (congrArg g' (C.swapLift_left k hk)).trans ((congrArg g' h1).symm.trans
          (congrArg (fun w => g' ((C.swap k hk front).rotPerm w)) (C.swapLift_right k hk)).symm)
      · have hqk : q ≠ Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          intro e
          exact hp1 (hinj _ _ (by rw [hq, e, hrot]))
        rw [hq, hstar q hqk]
        by_cases hp0 : p = Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩
        · have h0 : (C.swap k hk front).edge (Sum.inr p) =
              Sum.inl (Fin.last C.numCrossings, 0) := by
            rw [hp0]
            exact (congrArg (C.swap k hk front).edge (C.swap_edge_last_zero k hk front)).symm.trans
              ((C.swap k hk front).edge_edge _)
          have h1 := (C.swap k hk front).rotPerm_apply_inl (Fin.last C.numCrossings, 3)
          rw [e30] at h1
          have h2 : g' (Sum.inr q) = g' (Sum.inl (Fin.last C.numCrossings, 0)) :=
            (congrArg g' hq').symm.trans ((hf' (Sum.inr p)).trans (congrArg g' h0))
          rw [hp0]
          exact h2.trans ((congrArg g' h1).symm.trans
            (congrArg (fun w => g' ((C.swap k hk front).rotPerm w)) (C.swapLift_left k hk)).symm)
        · exact (congrArg g' hq').symm.trans (congrArg
            (fun w => g' ((C.swap k hk front).rotPerm w)) (C.swapLift_inr k hk p hp0 hp1)).symm
  refine ⟨fun d => ?_, fun d => ?_⟩
  · exact (key _).trans ((congrArg (fun w => g' ((C.swap k hk front).rotPerm w))
      (C.swap_edge_swapLift k hk front d)).symm.trans (hf _))
  · exact (hd (C.swapLift k hk d)).trans (congrArg (fun w => g' (C.swapLift k hk d) - g' w)
      (C.swap_edge_swapLift k hk front d))

/-- Every flow on the diagram that vanishes at the bottom end points from the `m`-th one on has
a face potential. -/
def HasFacePotentials (C : RawPD a b) (m : ℕ) : Prop :=
  ∀ z : C.Dart → ℤ, C.IsFlow z → (∀ j : Fin a, m ≤ (j : ℕ) → z (Sum.inr (Sum.inl j)) = 0) →
    ∃ g : C.Dart → ℚ, C.IsFacePotential z g

/-- Face potentials of flows are inherited from the diagram with a crossing added at the bottom
end points `k` and `k + 1`: the flows on the smaller diagram may be non-zero at one more end
point. -/
theorem HasFacePotentials.of_swap {C : RawPD a b} {k : ℕ} {hk : k + 1 < a} {front : Bool} {m : ℕ}
    (hm : m ≤ k + 2) (h : (C.swap k hk front).HasFacePotentials (min m (k + 1))) :
    C.HasFacePotentials m := by
  intro z hz hz0
  have hz0' : ∀ j : Fin a, min m (k + 1) ≤ (j : ℕ) →
      C.swapFlow k hk front z (Sum.inr (Sum.inl j)) = 0 := by
    intro j hj
    by_cases h0 : (j : ℕ) = k
    · obtain rfl : j = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h0
      rw [swapFlow_left, hz0 ⟨k, Nat.lt_of_succ_lt hk⟩ (by simp only at hj ⊢; omega),
        hz0 ⟨k + 1, hk⟩ (by simp only at hj ⊢; omega)]
      rfl
    · by_cases h1 : (j : ℕ) = k + 1
      · obtain rfl : j = ⟨k + 1, hk⟩ := Fin.ext h1
        exact C.swapFlow_right k hk front z
      · rw [C.swapFlow_inr k hk front z (Sum.inl j)
          (fun e => h0 (congrArg Fin.val (Sum.inl_injective e)))
          (fun e => h1 (congrArg Fin.val (Sum.inl_injective e)))]
        exact hz0 j (by omega)
  obtain ⟨g', hg'⟩ := h (C.swapFlow k hk front z) (hz.swap k hk front) hz0'
  refine ⟨fun d => g' (C.swapLift k hk d), ?_⟩
  have h1 := hg'.swapLift
  simp only [swapFlow_swapLift] at h1
  exact h1

/-! ### Potentials at the crossings -/

/-- Every flow on the diagram that vanishes at all end points has a potential at the
crossings. -/
def HasCrossingPotentials (C : RawPD a b) : Prop :=
  ∀ z : C.Dart → ℤ, C.IsFlow z → (∀ p, z (Sum.inr p) = 0) →
    ∃ g : C.Crossing × ZMod 4 → ℚ, C.IsCrossingPotential z g

/-- Potentials at the crossings are inherited from the diagram with a crossing added at two
neighbouring bottom end points. -/
theorem HasCrossingPotentials.of_swap {C : RawPD a b} {k : ℕ} {hk : k + 1 < a} {front : Bool}
    (h : (C.swap k hk front).HasCrossingPotentials) : C.HasCrossingPotentials := by
  intro z hz hz0
  have hz0' : ∀ p, C.swapFlow k hk front z (Sum.inr p) = 0 := by
    intro p
    by_cases h0 : p = Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩
    · rw [h0, swapFlow_left, hz0, hz0]
      rfl
    · by_cases h1 : p = Sum.inl ⟨k + 1, hk⟩
      · rw [h1]
        exact C.swapFlow_right k hk front z
      · rw [C.swapFlow_inr k hk front z p h0 h1, hz0]
  obtain ⟨g', hA, hC⟩ := h (C.swapFlow k hk front z) (hz.swap k hk front) hz0'
  refine ⟨fun x => g' (x.1.castSucc, x.2), fun x y hxy => ?_, fun x p hxp => ?_⟩
  · have e : (C.swap k hk front).edge (Sum.inl (x.1.castSucc, x.2)) =
        Sum.inl (y.1.castSucc, y.2) :=
      (congrArg (C.swap k hk front).edge (C.swapLift_inl k hk x)).symm.trans
        ((C.swap_edge_swapLift k hk front (Sum.inl x)).trans
          ((congrArg (C.swapLift k hk) hxy).trans (C.swapLift_inl k hk y)))
    have h1 := hA _ _ e
    rw [swapFlow_castSucc] at h1
    exact h1
  · have hx0 : z (Sum.inl x) = 0 := by
      have h1 := hz.1 (Sum.inl x)
      rw [hxp, hz0] at h1
      omega
    show g' (x.1.castSucc, x.2 + 1) = g' (x.1.castSucc, x.2)
    rcases e : (C.swap k hk front).edge (Sum.inl (x.1.castSucc, x.2)) with y' | p'
    · have h1 := (hA _ _ e).2
      have e' : (C.swap k hk front).edge (Sum.inl y') = Sum.inl (x.1.castSucc, x.2) :=
        (congrArg (C.swap k hk front).edge e).symm.trans ((C.swap k hk front).edge_edge _)
      have h2 := (hA _ _ e').1
      rw [swapFlow_castSucc, hx0, Int.cast_zero] at h1
      rw [h2]
      linarith
    · exact hC _ _ e

/-- Potentials at the crossings are inherited from the diagram with crossings added along a
word. -/
theorem HasCrossingPotentials.of_swapWord : ∀ (w : List (Fin (a - 1) × Bool)) (C : RawPD a b),
    (C.swapWord w).HasCrossingPotentials → C.HasCrossingPotentials
  | [], _, h => h
  | x :: w, C, h =>
    HasCrossingPotentials.of_swap (HasCrossingPotentials.of_swapWord w (C.swapAt x) h)

/-- **Potentials from a planar closure.**  If the link diagram code obtained by joining the
bottom end points in consecutive pairs is planar, every flow on the diagram that vanishes at the
end points has a potential at the crossings. -/
theorem hasCrossingPotentials_of_isPlanar_closeCups {N : ℕ} (C : RawPD (2 * N) 0)
    (h : C.closeCups.rawLinkCode.IsPlanar) : C.HasCrossingPotentials := by
  intro z hz hz0
  have hpair : TemperleyLiebB.IsPairing C.edge (∅ : Set C.Dart) :=
    ⟨C.edge_edge, fun w => ⟨fun h => (C.edge_ne w h).elim, fun h => h.elim⟩⟩
  have hjoin := joinable_map_cupPair C.numCrossings (List.finRange N) (List.nodup_finRange N) ∅
    fun _ _ => ⟨id, id⟩
  -- the arcs of the link diagram code
  have hrun : ∀ x : C.Crossing × ZMod 4,
      (cupRun C).1 (Sum.inl x) = Sum.inl (C.closeCups.rawLinkCode.edge x) := by
    intro x
    obtain ⟨y, h1, -, -⟩ := exists_cupRun_inl C x
    have h2 := (inl_closeCups_edge C x).2
    rw [h1] at h2
    have h3 := inl_rawLinkCode_edge C.closeCups x
    rw [h1]
    exact congrArg Sum.inl (Sum.inl_injective (h3.trans h2)).symm
  have hnot : ∀ x : C.Crossing × ZMod 4,
      (Sum.inl x : C.Dart) ∉ TemperleyLiebB.pairPoints (cupPairs C.numCrossings N) := by
    intro x hx
    rw [pairPoints_cupPairs] at hx
    obtain ⟨p, hp⟩ := hx
    cases hp
  have hkeep : ∀ x y : C.Crossing × ZMod 4, C.edge (Sum.inl x) = Sum.inl y →
      C.closeCups.rawLinkCode.edge x = y := by
    intro x y hxy
    have h1 := TemperleyLiebB.foldl_joinStep_apply_of_not_mem (cupPairs C.numCrossings N) C.edge
      C.loops (Sum.inl x) (Sum.inl y) hxy (hnot x) (hnot y)
    exact (Sum.inl_injective ((hrun x).symm.trans h1))
  have hanti : ∀ x : C.Crossing × ZMod 4,
      z (Sum.inl (C.closeCups.rawLinkCode.edge x)) = -z (Sum.inl x) := by
    intro x
    have h1 := TemperleyLiebB.foldl_joinStep_neg (c := z) (cupPairs C.numCrossings N) C.edge
      C.loops ∅ hpair hjoin (fun w _ => hz.1 w)
      (fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        show z (Sum.inr _) = -z (Sum.inr _)
        rw [hz0, hz0]
        rfl)
      (Sum.inl x) (fun e => (inl_closeCups_edge C x).1 e.symm)
    exact (congrArg z (hrun x)).symm.trans h1
  obtain ⟨g, hg1, hg2⟩ := h.exists_flow_potential (fun x => z (Sum.inl x)) hanti hz.2
  refine ⟨g, fun x y hxy => ?_, fun x p hxp => ?_⟩
  · have e := hkeep x y hxy
    have h1 := hg1 x
    have h2 := hg2 x
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  · have hx0 : z (Sum.inl x) = 0 := by
      have h1 := hz.1 (Sum.inl x)
      rw [hxp, hz0] at h1
      omega
    have h1 : g (x.1, x.2 + 1) = g (C.closeCups.rawLinkCode.edge x) :=
      (congrArg (fun w => g (C.closeCups.rawLinkCode.rot w))
        (C.closeCups.rawLinkCode.edge_edge x)).symm.trans (hg1 (C.closeCups.rawLinkCode.edge x))
    have h2 : ((z (Sum.inl x) : ℤ) : ℚ) = g x - g (C.closeCups.rawLinkCode.edge x) := hg2 x
    rw [hx0, Int.cast_zero] at h2
    exact h1.trans (by linarith)

/-! ### The row of crossings of a sweep -/

/-- The diagram ends, at its bottom end points from the `k`-th one on, in a row of crossings as
a sweep down to the position `k` leaves it: the bottom end points `k` and `k + 1` are joined to
the ends `0` and `1` of one crossing; and for `j > k` the bottom end points `j` and `j + 1` are
joined to the ends `1` of two crossings `c'` and `c`, whose ends `2` and `0` are joined by an
arc. -/
def IsSwept (C : RawPD a b) (k : ℕ) : Prop :=
  (∀ hk : k + 1 < a, ∃ c : C.Crossing,
      C.edge (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) = Sum.inl (c, 0) ∧
        C.edge (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) = Sum.inl (c, 1)) ∧
    ∀ (j : ℕ) (hj : j + 1 < a), k < j → ∃ c c' : C.Crossing,
      C.edge (Sum.inr (Sum.inl ⟨j, Nat.lt_of_succ_lt hj⟩)) = Sum.inl (c', 1) ∧
        C.edge (Sum.inr (Sum.inl ⟨j + 1, hj⟩)) = Sum.inl (c, 1) ∧
        C.edge (Sum.inl (c, 0)) = Sum.inl (c', 2)

/-- A crossing added at the bottom end points `k` and `k + 1` extends the row of crossings of a
sweep down to the position `k + 1` to the position `k`. -/
theorem IsSwept.swap {C : RawPD a b} {k : ℕ} (h : C.IsSwept (k + 1)) (hk : k + 1 < a)
    (front : Bool) : (C.swap k hk front).IsSwept k := by
  have hlast0 : (C.swap k hk front).edge (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩)) =
      Sum.inl (Fin.last C.numCrossings, 0) :=
    (congrArg (C.swap k hk front).edge (C.swap_edge_last_zero k hk front)).symm.trans
      ((C.swap k hk front).edge_edge _)
  have hlast1 : (C.swap k hk front).edge (Sum.inr (Sum.inl ⟨k + 1, hk⟩)) =
      Sum.inl (Fin.last C.numCrossings, 1) :=
    (congrArg (C.swap k hk front).edge (C.swap_edge_last_one k hk front)).symm.trans
      ((C.swap k hk front).edge_edge _)
  -- arcs between ends at crossings, and arcs from end points other than `k` and `k + 1`
  have hcc : ∀ x y : C.Crossing × ZMod 4, C.edge (Sum.inl x) = Sum.inl y →
      (C.swap k hk front).edge (Sum.inl (x.1.castSucc, x.2)) = Sum.inl (y.1.castSucc, y.2) :=
    fun x y hxy => (congrArg (C.swap k hk front).edge (C.swapLift_inl k hk x)).symm.trans
      ((C.swap_edge_swapLift k hk front (Sum.inl x)).trans
        ((congrArg (C.swapLift k hk) hxy).trans (C.swapLift_inl k hk y)))
  have hpc : ∀ (i : ℕ) (hi : i < a) (y : C.Crossing × ZMod 4), i ≠ k → i ≠ k + 1 →
      C.edge (Sum.inr (Sum.inl ⟨i, hi⟩)) = Sum.inl y →
      (C.swap k hk front).edge (Sum.inr (Sum.inl ⟨i, hi⟩)) = Sum.inl (y.1.castSucc, y.2) :=
    fun i hi y h0 h1 hiy => (congrArg (C.swap k hk front).edge
        (C.swapLift_inr k hk (Sum.inl ⟨i, hi⟩)
          (fun e => h0 (congrArg Fin.val (Sum.inl_injective e)))
          (fun e => h1 (congrArg Fin.val (Sum.inl_injective e))))).symm.trans
      ((C.swap_edge_swapLift k hk front _).trans
        ((congrArg (C.swapLift k hk) hiy).trans (C.swapLift_inl k hk y)))
  refine ⟨fun _ => ⟨Fin.last C.numCrossings, hlast0, hlast1⟩, fun j hj hkj => ?_⟩
  by_cases hj1 : j = k + 1
  · subst hj1
    obtain ⟨c, e0, e1⟩ := h.1 hj
    refine ⟨c.castSucc, Fin.last C.numCrossings, hlast1, hpc _ _ (c, 1) (by omega) (by omega) e1,
      ?_⟩
    have e0' : C.edge (Sum.inl (c, 0)) = Sum.inr (Sum.inl ⟨k + 1, hk⟩) := by
      rw [← e0, C.edge_edge]
    exact (congrArg (C.swap k hk front).edge (C.swapLift_inl k hk (c, 0))).symm.trans
      ((C.swap_edge_swapLift k hk front (Sum.inl (c, 0))).trans
        ((congrArg (C.swapLift k hk) e0').trans (C.swapLift_right k hk)))
  · obtain ⟨c, c', e0, e1, e2⟩ := h.2 j hj (by omega)
    exact ⟨c.castSucc, c'.castSucc, hpc _ _ (c', 1) (by omega) (by omega) e0,
      hpc _ _ (c, 1) (by omega) (by omega) e1, hcc (c, 0) (c', 2) e2⟩

/-- **Potentials along a sweep.**  Let the word `w` add crossings at the positions `n - 1`, …,
`1`, `0` in turn.  Then the diagram with the crossings added ends in the row of crossings of a
sweep; and if every flow on it that vanishes at the bottom end points other than the first one
has a face potential, then so has every flow on the diagram that vanishes at the bottom end
points from the `n + 1`-st one on. -/
theorem swapWord_descending {n : ℕ} : ∀ (w : List (Fin (a - 1) × Bool)),
    w.map (fun x => (x.1 : ℕ)) = (List.range n).reverse → ∀ C : RawPD a b,
    (C.IsSwept n → (C.swapWord w).IsSwept 0) ∧
      ((C.swapWord w).HasFacePotentials 1 → C.HasFacePotentials (n + 1)) := by
  induction n with
  | zero =>
    intro w hw C
    obtain rfl : w = [] := by simpa using hw
    exact ⟨id, id⟩
  | succ n ih =>
    intro w hw C
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append] at hw
    obtain ⟨x, w', rfl, hx, hw'⟩ := List.map_eq_cons_iff.1 hw
    obtain ⟨ih1, ih2⟩ := ih w' hw' (C.swapAt x)
    have hx' : (x.1 : ℕ) = n := hx
    subst hx'
    have hk : (x.1 : ℕ) + 1 < a := by have := x.1.isLt; omega
    refine ⟨fun hC => ih1 (hC.swap hk x.2), fun hQ => ?_⟩
    refine HasFacePotentials.of_swap (k := (x.1 : ℕ)) (hk := hk) (front := x.2)
      (m := (x.1 : ℕ) + 1 + 1) (by omega) ?_
    rw [min_eq_right (by omega)]
    exact ih2 hQ

/-- On a diagram with no top end points that ends in the row of crossings of a sweep, potentials
at the crossings give face potentials: every flow that vanishes at the bottom end points other
than the first one has a face potential. -/
theorem IsSwept.hasFacePotentials {N : ℕ} {C : RawPD (2 * N) 0} (hs : C.IsSwept 0)
    (h : C.HasCrossingPotentials) : C.HasFacePotentials 1 := by
  intro z hz hz1
  have hz0 : ∀ p, z (Sum.inr p) = 0 := by
    rintro (j | e)
    · by_cases hj : 1 ≤ (j : ℕ)
      · exact hz1 j hj
      · refine hz.eq_zero_of_forall_ne (Sum.inl j) fun q hq => ?_
        rcases q with j' | e
        · refine hz1 j' ?_
          by_contra hc
          exact hq (congrArg Sum.inl (Fin.ext (by omega)))
        · exact e.elim0
    · exact e.elim0
  obtain ⟨g, hA, hC⟩ := h z hz hz0
  have e01 : (0 : ZMod 4) + 1 = 1 := by decide
  have e12 : (1 : ZMod 4) + 1 = 2 := by decide
  -- the potential takes one value at the ends joined to the end points
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ, ∀ j : Fin (2 * N), ∃ x,
      C.edge (Sum.inr (Sum.inl j)) = Sum.inl x ∧ g x = κ := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact ⟨0, fun j => absurd j.isLt (by omega)⟩
    · obtain ⟨c₀, h00, h01⟩ := hs.1 (by omega)
      refine ⟨g (c₀, 0), ?_⟩
      have key : ∀ (j : ℕ) (hj : j < 2 * N), ∃ x,
          C.edge (Sum.inr (Sum.inl ⟨j, hj⟩)) = Sum.inl x ∧ g x = g (c₀, 0) := by
        intro j
        induction j with
        | zero => exact fun hj => ⟨(c₀, 0), h00, rfl⟩
        | succ j ih =>
          intro hj
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · refine ⟨(c₀, 1), h01, ?_⟩
            have e : C.edge (Sum.inl (c₀, 0)) = Sum.inr (Sum.inl ⟨0, by omega⟩) := by
              rw [← h00, C.edge_edge]
            have h1 := hC _ _ e
            rw [e01] at h1
            exact h1
          · obtain ⟨c, c', e1, e2, e3⟩ := hs.2 j hj hj0
            obtain ⟨x, hx, hgx⟩ := ih (by omega)
            obtain rfl : x = (c', 1) := Sum.inl_injective (hx.symm.trans e1)
            refine ⟨(c, 1), e2, ?_⟩
            have e3' : C.edge (Sum.inl (c', 2)) = Sum.inl (c, 0) := by
              rw [← e3, C.edge_edge]
            have h1 := (hA _ _ e3').1
            rw [e01] at h1
            have e1' : C.edge (Sum.inl (c', 1)) = Sum.inr (Sum.inl ⟨j, by omega⟩) := by
              rw [← e1, C.edge_edge]
            have h2 := hC _ _ e1'
            rw [e12] at h2
            rw [h1, h2, hgx]
      exact fun j => key j j.isLt
  have hend : ∀ (x : C.Crossing × ZMod 4) (q : Fin (2 * N) ⊕ Fin 0),
      C.edge (Sum.inl x) = Sum.inr q → g x = κ := by
    intro x q e
    rcases q with j | e0
    · obtain ⟨x', hx', hg⟩ := hκ j
      have h1 : C.edge (Sum.inr (Sum.inl j)) = Sum.inl x := by
        rw [← e, C.edge_edge]
      rw [← Sum.inl_injective (hx'.symm.trans h1), hg]
    · exact e0.elim0
  refine ⟨Sum.elim g fun _ => κ, ?_, ?_⟩
  · rintro (x | p)
    · rcases e : C.edge (Sum.inl x) with y | q
      · rw [rotPerm_apply_inl]
        exact (hA x y e).1
      · rw [rotPerm_apply_inr]
        exact (hend x q e).symm
    · rcases p with j | e0
      · obtain ⟨x, hx, hg⟩ := hκ j
        have e : C.edge (Sum.inl x) = Sum.inr (Sum.inl j) := by
          rw [← hx, C.edge_edge]
        rw [hx, rotPerm_apply_inl]
        exact (hC x _ e).trans hg
      · exact e0.elim0
  · rintro (x | p)
    · rcases e : C.edge (Sum.inl x) with y | q
      · exact (hA x y e).2
      · have h1 := hz.1 (Sum.inl x)
        rw [e, hz0] at h1
        have hx0 : z (Sum.inl x) = 0 := by omega
        show ((z (Sum.inl x) : ℤ) : ℚ) = g x - κ
        rw [hx0, hend x q e]
        simp
    · rcases p with j | e0
      · obtain ⟨x, hx, hg⟩ := hκ j
        rw [hx]
        show ((z (Sum.inr (Sum.inl j)) : ℤ) : ℚ) = κ - g x
        rw [hz0, hg]
        simp
      · exact e0.elim0

/-! ### Euler's formula -/

/-- The positions of the letters of a sweep. -/
theorem map_val_sweep (a : ℕ) :
    (sweep a : List (Fin (a - 1) × Bool)).map (fun x => (x.1 : ℕ)) =
      (List.range (a - 1)).reverse := by
  rw [sweep, List.map_map, List.map_reverse, ← List.map_coe_finRange_eq_range]
  rfl

/-- **Euler's formula from a planar closure.**  Let `D` be a tangle diagram code with `2 N` end
points on the bottom line and none on the top line.  Add the crossings of a sweep and then
crossings along any word, and join the bottom end points in consecutive pairs.  If the link
diagram code so obtained is planar, then `D`, drawn on the sphere with the region outside the
strip contracted to a vertex, satisfies Euler's formula `V + F = E + 2 C` for the numbers of
orbits of the turns about the vertices, of the arcs followed by the turns, of the arcs, and of
both. -/
theorem euler_of_isPlanar_closeCups {N : ℕ} (D : RawPD (2 * N) 0)
    (v : List (Fin (2 * N - 1) × Bool))
    (h : ((D.swapWord (sweep (2 * N) ++ v)).closeCups.rawLinkCode).IsPlanar) :
    CombinatorialMapB.numOrbits ({D.rotPerm} : Set (Perm D.Dart)) +
        CombinatorialMapB.numOrbits ({D.rotPerm * D.edgePerm} : Set (Perm D.Dart)) =
      CombinatorialMapB.numOrbits ({D.edgePerm} : Set (Perm D.Dart)) +
        2 * CombinatorialMapB.numOrbits ({D.rotPerm, D.edgePerm} : Set (Perm D.Dart)) := by
  rw [swapWord_append] at h
  have h1 := HasCrossingPotentials.of_swapWord v _
    (hasCrossingPotentials_of_isPlanar_closeCups _ h)
  obtain ⟨hS, hQ⟩ := swapWord_descending (sweep (2 * N)) (map_val_sweep (2 * N)) D
  have hD : D.IsSwept (2 * N - 1) :=
    ⟨fun hk => absurd hk (by omega), fun j hj hkj => absurd hj (by omega)⟩
  have h2 := hQ ((hS hD).hasFacePotentials h1)
  refine CombinatorialMapB.euler_of_integer_cycles_coboundaries D.rotPerm D.edgePerm D.edge_edge
    D.edge_ne fun z hz hcyc => ?_
  have hflow : D.IsFlow z := by
    refine ⟨hz, fun c => ?_⟩
    have h3 := hcyc (Sum.elim (fun x => if x.1 = c then 1 else 0) fun _ => 0) (by
      rintro (x | p)
      · rw [rotPerm_apply_inl]
        rfl
      · rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h3
    simpa using h3
  exact h2 z hflow fun j hj => absurd j.isLt (by omega)

end RawPD

end TangleB
