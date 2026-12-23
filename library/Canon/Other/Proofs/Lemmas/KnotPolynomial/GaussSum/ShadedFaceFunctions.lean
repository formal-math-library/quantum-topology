import Canon.Other.Proofs.Lemmas.Knot.Crossing.Differences
import Canon.Other.Proofs.Lemmas.Knot.SublinkCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCable

/-!
# Shaded face functions with given jumps across doubled components

A marking of the corners that changes across the single components shades the faces of a diagram.
A function on the shaded faces jumps by a given amount across each component whose strands have
two shaded sides. Round a component the jumps along the strands that it crosses add up to nothing,
and the functions without jumps give the differences of all potentials of the diagram with these
components deleted.

## Main results

* `Canon.LinkDiagram.sum_mul_cornerJump_leftSlot`
* `Canon.LinkDiagram.SublinkShading.exists_sum_eq_sum_potentials`
-/

noncomputable section

open Finset Module

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The slot of the strand crossed at a visit that is on the left of the direction of travel. -/
def leftSlot (v : Fin D.numCrossings × Bool) : Fin D.numCrossings × Fin 4 :=
  D.turn (v.1, D.outSlot v.1 v.2)

/-- The difference of a function of the corners at the two sides of a slot. -/
def cornerJump (f : Fin D.numCrossings × Fin 4 → ZMod 2) (x : Fin D.numCrossings × Fin 4) :
    ZMod 2 :=
  f x + f (D.turn x)

theorem turn_leftSlot (v : Fin D.numCrossings × Bool) :
    D.turn (D.leftSlot v) = (v.1, D.inSlot v.1 v.2) := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases hp : D.isPositive c <;>
    simp [leftSlot, UnorientedDiagram.turn, inSlot, outSlot, hp]

theorem componentOf_leftSlot (v : Fin D.numCrossings × Bool) :
    D.componentOf (D.leftSlot v) = D.componentAt (v.1, !v.2) := by
  rw [← D.componentAt_visitOfSlot]
  congr 1
  obtain ⟨c, b⟩ := v
  cases b <;> cases hp : D.isPositive c <;>
    simp [leftSlot, UnorientedDiagram.turn, outSlot, visitOfSlot, hp]

variable {D} {f : Fin D.numCrossings × Fin 4 → ZMod 2}

theorem cornerJump_edge (hf : ∀ x, f (D.turn (D.edge x)) = f x)
    (x : Fin D.numCrossings × Fin 4) : D.cornerJump f (D.edge x) = D.cornerJump f x := by
  have h := hf (D.edge x)
  rw [D.edge_edge] at h
  rw [cornerJump, cornerJump, hf, ← h, add_comm]

/-- The jumps at a crossing add up to nothing. -/
theorem sum_cornerJump (f : Fin D.numCrossings × Fin 4 → ZMod 2) (c : Fin D.numCrossings) :
    ∑ s, D.cornerJump f (c, s) = 0 := by
  simp only [cornerJump, UnorientedDiagram.turn, Fin.sum_univ_four]
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
  grind

/-- A visit's slots and the two sides of it: their jumps add up to nothing. -/
theorem cornerJump_inSlot_add_outSlot (f : Fin D.numCrossings × Fin 4 → ZMod 2)
    (c : Fin D.numCrossings) (b : Bool) :
    D.cornerJump f (c, D.inSlot c b) + D.cornerJump f (c, D.outSlot c b) =
      D.cornerJump f (c, D.inSlot c (!b)) + D.cornerJump f (c, D.outSlot c (!b)) := by
  have h := sum_cornerJump f c
  rw [Fin.sum_univ_four] at h
  cases b <;> cases hp : D.isPositive c <;> simp [inSlot, outSlot, hp] <;> grind

/-- The jumps along the strands that a set of components crosses, read on the left of it, add up
to nothing. -/
theorem sum_mul_cornerJump_leftSlot (hf : ∀ x, f (D.turn (D.edge x)) = f x)
    (y : D.Component → ZMod 2) :
    ∑ v : Fin D.numCrossings × Bool, y (D.componentAt v) * D.cornerJump f (D.leftSlot v) = 0 := by
  let P : Fin D.numCrossings × Bool → ZMod 2 := fun v => f (v.1, D.inSlot v.1 v.2)
  have h : ∀ v, y (D.componentAt v) * D.cornerJump f (D.leftSlot v) =
      y (D.componentAt (D.nextVisit v)) * P (D.nextVisit v) + y (D.componentAt v) * P v := by
    intro v
    have h1 := hf ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2)
    rw [show ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        D.edge (v.1, D.outSlot v.1 v.2) from (D.edge_outSlot v.1 v.2).symm, D.edge_edge] at h1
    rw [cornerJump, turn_leftSlot, leftSlot, h1, D.componentAt_nextVisit, mul_add,
      show D.edge (v.1, D.outSlot v.1 v.2) =
        ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) from
        D.edge_outSlot v.1 v.2]
  rw [sum_congr rfl fun v _ => h v, sum_add_distrib,
    Equiv.sum_comp D.nextVisit fun v => y (D.componentAt v) * P v, CharTwo.add_self_eq_zero]

/-- A marking of the corners by the faces of the diagram with the components outside `S`
deleted: it changes across the components in `S` only. -/
structure SublinkShading (D : LinkDiagram) (S : Finset D.Component) where
  /-- Whether the face at a corner is shaded. -/
  shaded : Fin D.numCrossings × Fin 4 → Bool
  shaded_face : ∀ x, shaded (D.turn (D.edge x)) = shaded x
  shaded_turn : ∀ x, shaded (D.turn x) = xor (shaded x) (decide (D.componentOf x ∈ S))

/-- One parallel of the components in a set and none of the others. -/
abbrev sublinkCopies (S : Finset D.Component) : D.Component → ℕ :=
  fun i => if i ∈ S then 1 else 0

theorem sublinkCopies_le_one (S : Finset D.Component) (i : D.Component) :
    sublinkCopies S i ≤ 1 := by
  unfold sublinkCopies; split_ifs <;> simp

theorem componentAt_cableBase_mem {S : Finset D.Component}
    (x : Fin (D.cable (sublinkCopies S)).numCrossings) (b : Bool) :
    D.componentAt (D.cableBase (sublinkCopies S) x, b) ∈ S := by
  by_contra h
  have := D.strandCopies_cableBase_pos (sublinkCopies S) x b
  simp [strandCopies, sublinkCopies, h] at this

namespace SublinkShading

variable {S : Finset D.Component} (σ : D.SublinkShading S)

/-- The functions on the shaded faces that jump by `t` across the components outside `S` with two
shaded sides. -/
def HasJumps (t : D.Component → ZMod 2) (f : Fin D.numCrossings × Fin 4 → ZMod 2) : Prop :=
  (∀ x, f (D.turn (D.edge x)) = f x) ∧ (∀ x, σ.shaded x = false → f x = 0) ∧
    ∀ x, σ.shaded x = true → D.componentOf x ∉ S → D.cornerJump f x = t (D.componentOf x)

variable {σ} in
theorem HasJumps.add {t t' : D.Component → ZMod 2}
    {f f' : Fin D.numCrossings × Fin 4 → ZMod 2} (h : σ.HasJumps t f) (h' : σ.HasJumps t' f') :
    σ.HasJumps (t + t') (f + f') := by
  refine ⟨fun x => by simp [h.1 x, h'.1 x], fun x hx => by simp [h.2.1 x hx, h'.2.1 x hx],
    fun x hx hS => ?_⟩
  rw [Pi.add_apply, ← h.2.2 x hx hS, ← h'.2.2 x hx hS, cornerJump, cornerJump, cornerJump]
  simp only [Pi.add_apply]
  ring

/-- The functions on the shaded faces without jumps across the components outside `S`. -/
def faceSpace : Submodule (ZMod 2) (Fin D.numCrossings × Fin 4 → ZMod 2) where
  carrier := {f | σ.HasJumps 0 f}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp [cornerJump]⟩
  add_mem' h h' := by simpa using h.add h'
  smul_mem' r f h := by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by revert r; decide
    · rw [zero_smul]
      exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp [cornerJump]⟩
    · rwa [one_smul]

theorem mem_faceSpace {f : Fin D.numCrossings × Fin 4 → ZMod 2} :
    f ∈ σ.faceSpace ↔ σ.HasJumps 0 f := Iff.rfl

/-- There is a function on the shaded faces with any jumps. -/
theorem exists_hasJumps (hD : D.IsPlanar) (t : D.Component → ZMod 2) :
    ∃ f, σ.HasJumps t f := by
  obtain ⟨p, hturn, hedge⟩ := hD.exists_parityPotential t
  refine ⟨fun x => if σ.shaded x then p x else 0, fun x => ?_, fun x hx => by simp [hx],
    fun x hx hS => ?_⟩
  · dsimp only
    rw [σ.shaded_face, hturn, hedge, D.componentOf_edge, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  · simp [cornerJump, hx, σ.shaded_turn, hS, hturn, CharTwo.add_self_eq_zero, ← add_assoc]

theorem cornerJump_eq_zero {f : Fin D.numCrossings × Fin 4 → ZMod 2} (hf : f ∈ σ.faceSpace)
    {x : Fin D.numCrossings × Fin 4} (hx : D.componentOf x ∉ S) : D.cornerJump f x = 0 := by
  cases hs : σ.shaded x
  · have ht : σ.shaded (D.turn x) = false := by rw [σ.shaded_turn, hs]; simp [hx]
    rw [cornerJump, hf.2.1 x hs, hf.2.1 _ ht, add_zero]
  · exact hf.2.2 x hs hx

/-- The sum of a function round the crossing beneath a crossing of the sublink. -/
def cornerSums : σ.faceSpace →ₗ[ZMod 2]
    (Fin (D.cable (sublinkCopies S)).numCrossings → ZMod 2) where
  toFun f x := ∑ s, f.1 (D.cableBase (sublinkCopies S) x, s)
  map_add' f g := funext fun x => by simp [sum_add_distrib]
  map_smul' r f := funext fun x => by simp [mul_sum]

theorem exists_shading :
    ∃ s : (D.cable (sublinkCopies S)).Shading,
      ∀ x, s.shaded x = σ.shaded (D.cableBase (sublinkCopies S) x.1, x.2) :=
  D.exists_shading_cable_eq (sublinkCopies_le_one S) σ.shaded_face fun x => by
    rw [σ.shaded_turn]
    congr 1
    simp [sublinkCopies]

variable {s : (D.cable (sublinkCopies S)).Shading}
  (hs : ∀ x, s.shaded x = σ.shaded (D.cableBase (sublinkCopies S) x.1, x.2))
include hs

theorem cornerSums_mem (f : σ.faceSpace) : σ.cornerSums f ∈ s.faceDiffs (ZMod 2) := by
  let j := sublinkCopies S
  let u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 2 :=
    fun x => D.cornerJump f.1 (D.cableBase j x.1, x.2)
  let P : Fin D.numCrossings × Bool → ZMod 2 :=
    fun v => D.cornerJump f.1 (v.1, D.inSlot v.1 v.2)
  have hnext : ∀ v, P (D.nextVisit v) = D.cornerJump f.1 (v.1, D.outSlot v.1 v.2) := fun v => by
    rw [← cornerJump_edge f.2.1, show D.edge (v.1, D.outSlot v.1 v.2) =
      ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) from D.edge_outSlot v.1 v.2]
  have hdel : ∀ v, D.crossedCopies j v = 0 → P (D.nextVisit v) = P v := fun v hv => by
    have hmem : D.componentAt (v.1, !v.2) ∉ S := fun h => by
      simp [crossedCopies, strandCopies, j, sublinkCopies, h] at hv
    have h0 : ∀ x, D.componentOf x = D.componentAt (v.1, !v.2) → D.cornerJump f.1 x = 0 :=
      fun x hx => σ.cornerJump_eq_zero f.2 (hx ▸ hmem)
    have h := cornerJump_inSlot_add_outSlot f.1 v.1 v.2
    rw [h0 (v.1, D.inSlot v.1 (!v.2)) rfl, h0 (v.1, D.outSlot v.1 (!v.2))
      (by rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]), add_zero] at h
    rw [hnext]
    exact (CharTwo.add_eq_zero.1 h).symm
  have hout : ∀ w : Fin (D.cable j).numCrossings × Bool,
      u ((D.cable j).edge (w.1, (D.cable j).outSlot w.1 w.2)) =
        u (w.1, (D.cable j).outSlot w.1 w.2) := fun w => by
    rw [show (D.cable j).edge (w.1, (D.cable j).outSlot w.1 w.2) = (((D.cable j).nextVisit w).1,
      (D.cable j).inSlot ((D.cable j).nextVisit w).1 ((D.cable j).nextVisit w).2) from
      (D.cable j).edge_outSlot w.1 w.2]
    obtain ⟨t, ht, htk⟩ := D.exists_cableBase_nextVisit (sublinkCopies_le_one S) w
    have hP : ∀ k ≤ t, P (D.nextVisit^[k + 1] (D.cableBase j w.1, w.2)) =
        u (w.1, (D.cable j).outSlot w.1 w.2) := fun k hk => by
      induction k with
      | zero => exact hnext _
      | succ k ih => rw [Function.iterate_succ_apply', hdel _ (htk k (by omega)), ih (by omega)]
    have h := hP t le_rfl
    rw [ht] at h
    exact h
  refine ⟨u, UnorientedDiagram.Shading.mem_potentials_of_corners (fun x => ?_) fun c => ?_,
    funext fun x => ?_⟩
  · cases hx : (D.cable j).isOutgoing x
    · have hy : (D.cable j).isOutgoing ((D.cable j).edge x) = true := by
        rw [isOutgoing_edge, hx]; rfl
      have h := hout ((D.cable j).visitOfSlot ((D.cable j).edge x))
      rw [(D.cable j).outSlot_visitOfSlot hy, (D.cable j).edge_edge] at h
      exact h.symm
    · have h := hout ((D.cable j).visitOfSlot x)
      rwa [(D.cable j).outSlot_visitOfSlot hx] at h
  · have hz := fun i => f.2.2.1 (D.cableBase j c, i)
    have hsh := fun i => (hs (c, i)).symm.trans (s.shaded_eq_xor c i)
    rw [hs]
    cases hc : σ.shaded (D.cableBase j c, 0)
    · have h0 := hz 0 hc
      have h2 := hz 2 ((hsh 2).trans (by rw [hs, hc]; rfl))
      simp only [Bool.false_eq_true, if_false, u, cornerJump, UnorientedDiagram.turn]
      simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl, h0, h2]
      simp
    · have h1 := hz 1 ((hsh 1).trans (by rw [hs, hc]; rfl))
      have h3 := hz 3 ((hsh 3).trans (by rw [hs, hc]; rfl))
      simp only [if_true, u, cornerJump, UnorientedDiagram.turn]
      simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl, h1, h3]
      simp
  · show u (x, 0) - u (x, 2) = ∑ i, f.1 (D.cableBase j x, i)
    simp only [u, cornerJump, UnorientedDiagram.turn, Fin.sum_univ_four,
      show (0 : Fin 4) + 1 = 1 from rfl, show (2 : Fin 4) + 1 = 3 from rfl, CharTwo.sub_eq_add]
    ring

omit hs in
open Classical in
/-- The value of a function on the slots of the sublink at the strand entering a visit: that at
the first crossing of the sublink from there on, and zero if there is none. -/
def incomingValue (u : Fin (D.cable (sublinkCopies S)).numCrossings × Fin 4 → ZMod 2)
    (v : Fin D.numCrossings × Bool) : ZMod 2 :=
  if h : ∃ n, ∃ w : Fin (D.cable (sublinkCopies S)).numCrossings × Bool,
      D.nextVisit^[n] v = (D.cableBase (sublinkCopies S) w.1, w.2) then
    u ((Nat.find_spec h).choose.1,
      (D.cable (sublinkCopies S)).inSlot (Nat.find_spec h).choose.1 (Nat.find_spec h).choose.2)
  else 0

omit hs in
open Classical in
theorem incomingValue_eq (u : Fin (D.cable (sublinkCopies S)).numCrossings × Fin 4 → ZMod 2)
    {v : Fin D.numCrossings × Bool} {n : ℕ}
    {w : Fin (D.cable (sublinkCopies S)).numCrossings × Bool}
    (hw : D.nextVisit^[n] v = (D.cableBase (sublinkCopies S) w.1, w.2))
    (hfirst : ∀ k < n, D.crossedCopies (sublinkCopies S) (D.nextVisit^[k] v) = 0) :
    incomingValue u v = u (w.1, (D.cable (sublinkCopies S)).inSlot w.1 w.2) := by
  have h : ∃ n, ∃ w : Fin (D.cable (sublinkCopies S)).numCrossings × Bool,
      D.nextVisit^[n] v = (D.cableBase (sublinkCopies S) w.1, w.2) := ⟨n, w, hw⟩
  have hn : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨⟨w, hw⟩, fun k hk ⟨w', hw'⟩ => by
    have := hfirst k hk
    rw [hw'] at this
    exact (D.strandCopies_cableBase_pos (sublinkCopies S) w'.1 (!w'.2)).ne' this⟩
  have hc := (Nat.find_spec h).choose_spec
  set w' := (Nat.find_spec h).choose with hw'
  rw [hn, hw, Prod.mk.injEq] at hc
  rw [incomingValue, dif_pos h, ← hw', show w' = w from
    Prod.ext (D.cableBase_injective (sublinkCopies_le_one S) hc.1.symm) hc.2.symm]

omit hs in
open Classical in
theorem incomingValue_nextVisit (u : Fin (D.cable (sublinkCopies S)).numCrossings × Fin 4 → ZMod 2)
    {v : Fin D.numCrossings × Bool} (hv : D.crossedCopies (sublinkCopies S) v = 0) :
    incomingValue u (D.nextVisit v) = incomingValue u v := by
  by_cases h : ∃ n, ∃ w : Fin (D.cable (sublinkCopies S)).numCrossings × Bool,
      D.nextVisit^[n] v = (D.cableBase (sublinkCopies S) w.1, w.2)
  · obtain ⟨w, hw⟩ := Nat.find_spec h
    obtain ⟨m, hm⟩ : ∃ m, Nat.find h = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0, Function.iterate_zero_apply] at hw
      rw [hw] at hv
      exact (D.strandCopies_cableBase_pos (sublinkCopies S) w.1 (!w.2)).ne' hv
    have hfirst : ∀ k < Nat.find h,
        D.crossedCopies (sublinkCopies S) (D.nextVisit^[k] v) = 0 := fun k hk => by
      by_contra hne
      set z := D.nextVisit^[k] v with hz
      have hpos : ∀ b, 0 < D.strandCopies (sublinkCopies S) (z.1, b) := fun b => by
        obtain rfl | rfl : b = z.2 ∨ b = !z.2 := by cases b <;> cases z.2 <;> simp
        · have hcomp := D.componentAt_iterate_nextVisit (Nat.find h) v
          rw [hw] at hcomp
          show 0 < sublinkCopies S (D.componentAt (z.1, z.2))
          rw [show D.componentAt (z.1, z.2) = D.componentAt v from
            D.componentAt_iterate_nextVisit k v, ← hcomp]
          exact D.strandCopies_cableBase_pos (sublinkCopies S) w.1 w.2
        · exact Nat.pos_of_ne_zero hne
      refine Nat.find_min h hk ⟨(D.cableNumbering (sublinkCopies S)
        ⟨z.1, ⟨0, hpos false⟩, ⟨0, hpos true⟩⟩, z.2), ?_⟩
      rw [← hz, cableBase, Equiv.symm_apply_apply]
    rw [incomingValue_eq u hw hfirst, incomingValue_eq u (n := m) (w := w)
      (by rwa [hm, Function.iterate_succ_apply] at hw) fun k hk => by
        rw [← Function.iterate_succ_apply]; exact hfirst _ (by omega)]
  · rw [incomingValue, incomingValue, dif_neg h, dif_neg]
    rintro ⟨n, w, hw⟩
    exact h ⟨n + 1, w, by rw [Function.iterate_succ_apply]; exact hw⟩

theorem exists_cornerSums_eq (hD : D.IsPlanar)
    {k : Fin (D.cable (sublinkCopies S)).numCrossings → ZMod 2} (hk : k ∈ s.faceDiffs (ZMod 2)) :
    ∃ f, σ.cornerSums f = k := by
  classical
  obtain ⟨u, hu, rfl⟩ := hk
  let j := sublinkCopies S
  let g : Fin D.numCrossings × Fin 4 → ZMod 2 := fun x => if D.componentOf x ∈ S then
    incomingValue u (if D.isOutgoing x then D.nextVisit (D.visitOfSlot x) else D.visitOfSlot x)
    else 0
  have hge : ∀ x, g (D.edge x) = g x := by
    have hout : ∀ x, D.isOutgoing x = true → g (D.edge x) = g x := fun x hx => by
      have hv : D.visitOfSlot (D.edge x) = D.nextVisit (D.visitOfSlot x) := by
        conv_lhs => rw [← D.outSlot_visitOfSlot hx]
        rfl
      simp only [g]
      rw [D.componentOf_edge, isOutgoing_edge, hx, hv]
      simp
    intro x
    cases hx : D.isOutgoing x
    · have h := hout (D.edge x) (by rw [isOutgoing_edge, hx]; rfl)
      rw [D.edge_edge] at h
      exact h.symm
    · exact hout x hx
  have hin : ∀ c b, g (c, D.inSlot c b) =
      if D.componentAt (c, b) ∈ S then incomingValue u (c, b) else 0 := fun c b => by
    simp only [g, isOutgoing_inSlot, visitOfSlot_inSlot]
    rfl
  have hout : ∀ c b, g (c, D.outSlot c b) =
      if D.componentAt (c, b) ∈ S then incomingValue u (D.nextVisit (c, b)) else 0 := fun c b => by
    simp only [g, isOutgoing_outSlot, visitOfSlot_outSlot, if_true,
      show D.componentOf (c, D.outSlot c b) = D.componentAt (c, b) by
        rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]]
  have hcross : ∀ (x : Fin (D.cable j).numCrossings) b,
      g (D.cableBase j x, D.inSlot (D.cableBase j x) b) = u (x, (D.cable j).inSlot x b) ∧
      g (D.cableBase j x, D.outSlot (D.cableBase j x) b) = u (x, (D.cable j).outSlot x b) := by
    intro x b
    refine ⟨?_, ?_⟩
    · rw [hin, if_pos (componentAt_cableBase_mem x b)]
      exact incomingValue_eq u (n := 0) (w := (x, b)) rfl fun k hk => absurd hk k.not_lt_zero
    · rw [hout, if_pos (componentAt_cableBase_mem x b)]
      obtain ⟨t, ht, htk⟩ := D.exists_cableBase_nextVisit (sublinkCopies_le_one S) (x, b)
      rw [incomingValue_eq u (n := t) (w := (D.cable j).nextVisit (x, b))
        (by rw [← Function.iterate_succ_apply]; exact ht)
        fun k hk => by rw [← Function.iterate_succ_apply]; exact htk k hk,
        show (((D.cable j).nextVisit (x, b)).1, (D.cable j).inSlot ((D.cable j).nextVisit (x, b)).1
          ((D.cable j).nextVisit (x, b)).2) = (D.cable j).edge (x, (D.cable j).outSlot x b) from
          ((D.cable j).edge_outSlot x b).symm]
      exact (hu _).1
  have hslots : ∀ (x : Fin (D.cable j).numCrossings) i,
      g (D.cableBase j x, i) = u (x, i) := fun x i => by
    obtain ⟨b, h⟩ : ∃ b, i = (D.cable j).inSlot x b ∨ i = (D.cable j).outSlot x b := by
      refine ⟨![false, true, false, true] i, ?_⟩
      cases hp : (D.cable j).isPositive x <;> fin_cases i <;> simp [inSlot, outSlot, hp]
    rcases h with rfl | rfl
    exacts [(hcross x b).1, (hcross x b).2]
  have hsum : ∀ c, ∑ i, g (c, i) = 0 := fun c => by
    by_cases hc : D.componentAt (c, false) ∈ S ∧ D.componentAt (c, true) ∈ S
    · have hp : ∀ b, 0 < D.strandCopies j (c, b) := fun b => by
        cases b <;> simp [j, strandCopies, sublinkCopies, hc]
      set x : Fin (D.cable j).numCrossings :=
        D.cableNumbering j ⟨c, ⟨0, hp false⟩, ⟨0, hp true⟩⟩ with hx
      rw [show c = D.cableBase j x by simp [cableBase, hx], Fin.sum_univ_four, hslots, hslots,
        hslots, hslots]
      have h := UnorientedDiagram.Shading.potentials.apply_corners hu x
      cases hsx : s.shaded (x, 0) <;> simp [hsx] at h <;> simp [h] <;> grind
    · have hzero : ∀ b, g (c, D.inSlot c b) + g (c, D.outSlot c b) = 0 := fun b => by
        rw [hin, hout]
        by_cases hb : D.componentAt (c, b) ∈ S
        · rw [if_pos hb, if_pos hb, incomingValue_nextVisit u, CharTwo.add_self_eq_zero]
          have : D.componentAt (c, !b) ∉ S := fun h => hc (by cases b <;> simp_all)
          simp [crossedCopies, strandCopies, sublinkCopies, this]
        · rw [if_neg hb, if_neg hb, add_zero]
      have h0 := hzero false
      have h1 := hzero true
      rw [Fin.sum_univ_four]
      cases hp : D.isPositive c <;> simp [inSlot, outSlot, hp] at h0 h1 <;> grind
  obtain ⟨φ, hφ⟩ := hD.exists_faceBoundary_eq hge hsum
  have hjump : ∀ x, φ (Quotient.mk'' x) + φ (Quotient.mk'' (D.turn x)) = g x :=
    fun x => congrFun hφ x
  have hface : ∀ x, φ (Quotient.mk'' (D.turn (D.edge x))) = φ (Quotient.mk'' x) := fun x =>
    congrArg φ (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))
  refine ⟨⟨fun x => if σ.shaded x then φ (Quotient.mk'' x) else 0,
    fun x => ?_, fun x hx => by simp [hx], fun x hx hS => ?_⟩, funext fun x => ?_⟩
  · show (if σ.shaded (D.turn (D.edge x)) then φ (Quotient.mk'' (D.turn (D.edge x))) else 0) = _
    rw [σ.shaded_face, hface]
  · have ht : σ.shaded (D.turn x) = true := by rw [σ.shaded_turn, hx]; simp [hS]
    show (if σ.shaded x then _ else _) + (if σ.shaded (D.turn x) then _ else _) = (0 : ZMod 2)
    rw [if_pos hx, if_pos ht, hjump]
    exact if_neg hS
  · show ∑ i, (if σ.shaded (D.cableBase j x, i) then φ (Quotient.mk'' (D.cableBase j x, i))
      else 0) = u (x, 0) - u (x, 2)
    have hσ := fun i => (hs (x, i)).symm.trans (s.shaded_eq_xor x i)
    have hJ := fun i => (hjump (D.cableBase j x, i)).trans (hslots x i)
    have h := UnorientedDiagram.Shading.potentials.apply_corners hu x
    have j0 := hJ 0
    have j1 := hJ 1
    have j2 := hJ 2
    simp only [UnorientedDiagram.turn, show (0 : Fin 4) + 1 = 1 from rfl,
      show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl] at j0 j1 j2
    rw [Fin.sum_univ_four, hσ 0, hσ 1, hσ 2, hσ 3]
    cases hsx : s.shaded (x, 0) <;> simp [hsx] at h ⊢ <;> grind

/-- A sum over the functions without jumps of the sums round the crossings of the sublink is a
positive multiple of that over the potentials of the sublink of their differences. -/
theorem exists_sum_eq_sum_potentials (hD : D.IsPlanar) [Fintype σ.faceSpace]
    [Fintype (s.potentials (ZMod 2))] :
    ∃ r : ℝ, 0 < r ∧ ∀ w : (Fin (D.cable (sublinkCopies S)).numCrossings → ZMod 2) → ℂ,
      ∑ f : σ.faceSpace, w (σ.cornerSums f) =
        r * ∑ u : s.potentials (ZMod 2), w fun x => u.1 (x, 0) - u.1 (x, 2) := by
  classical
  let K := s.faceDiffs (ZMod 2)
  let L₁ : σ.faceSpace →ₗ[ZMod 2] K :=
    σ.cornerSums.codRestrict K fun f => σ.cornerSums_mem hs f
  let L₂ : s.potentials (ZMod 2) →ₗ[ZMod 2] K :=
    ((D.cable (sublinkCopies S)).crossingDiff (ZMod 2)).restrict fun u hu =>
      Submodule.mem_map_of_mem hu
  have h₁ : Function.Surjective L₁ := fun ⟨k, hk⟩ => by
    obtain ⟨f, hf⟩ := σ.exists_cornerSums_eq hs hD hk
    exact ⟨f, Subtype.ext hf⟩
  have h₂ : Function.Surjective L₂ := fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩
  refine ⟨(Nat.card L₁.toAddMonoidHom.ker : ℝ) / Nat.card L₂.toAddMonoidHom.ker,
    div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos), fun w => ?_⟩
  have e₁ := sum_comp_eq_card_ker_mul L₁.toAddMonoidHom h₁ fun k : K => w k.1
  have e₂ := sum_comp_eq_card_ker_mul L₂.toAddMonoidHom h₂ fun k : K => w k.1
  refine e₁.trans ?_
  rw [show (∑ u : s.potentials (ZMod 2), w fun x => u.1 (x, 0) - u.1 (x, 2)) = _ from e₂]
  have hne : (Nat.card L₂.toAddMonoidHom.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  push_cast
  field_simp

end SublinkShading

end Canon.LinkDiagram
