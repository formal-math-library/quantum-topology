/-
How often a closed path in a solid torus winds round it.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.FurtherTheorems.WalkerWang.EdgeChains
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeChain
import Canon.Models.FurtherNotions.BoundaryStrings.TorusLattice

/-!
# Winding in a solid torus

In the solid torus with three rows of hexagons, a cycle is the boundary of two-cells up to a
multiple of the longitude. So a closed path winds once exactly if in all it gets three rows further.

## Main results

* `FurtherNotions.BoundaryStrings.TorusLattice.windsOnce_iff`
-/

namespace FurtherNotions.BoundaryStrings.TorusLattice

open CombinatorialMapB LatticeConjectures FurtherNotions.WalkerWang LongTorus

/-- The chains of the curves of the two-cells. -/
def cellChain (p : ZMod (0 + 3) × Fin 3) (d : Dart 0) : ℤ :=
  edgeChain (List.iterate (curves 0).next ((curves 0).start p) (if p.2 = 2 then 4 else 6)) d

set_option synthInstance.maxSize 10000 in
/-- A hexagon has six edges, a disc has four. -/
theorem edgeChain_loop (p : ZMod (0 + 3) × Fin 3) :
    edgeChain ((curves 0).loop p) = cellChain p := by
  rw [(curves 0).loop_eq_iterate p (if p.2 = 2 then 4 else 6) (by split_ifs <;> decide)
    (by revert p; decide +kernel) (by revert p; decide +kernel)]
  rfl

/-- How often a chain comes from the last row to the first one. -/
def turns (z : Dart 0 → ℤ) : ℤ := z (0, false, false, 2) + z (0, true, false, 2)

/-- The number of turns as the value of a cocycle. -/
theorem turns_eq_sum (z : Dart 0 → ℤ) :
    turns z = ∑ d : Dart 0, (if d.1 = 0 ∧ d.2.2 = (false, 2) then 1 else 0) * z d := by
  simp [turns, Fintype.sum_prod_type, Prod.ext_iff, ite_and, add_comm]

/-- The curve of a two-cell makes no turn. -/
theorem turns_cellChain : ∀ p, turns (cellChain p) = 0 := by
  decide +kernel

/-- The chain of a two-cell on the edges of a row. -/
theorem cellChain_eq : ∀ (j j' : ZMod (0 + 3)) (q : Fin 3) (i : Bool) (k : Fin 3),
    cellChain (j', q) (j, i, false, k) =
      (if j' = j then ![![![1, -1, 0], 0], ![0, ![1, -1, 0]], ![![1, -1, 0], ![1, -1, 0]]] q
        (if i then 1 else 0) k else 0) + if j' = j - 1 then
        ![![![0, 1, -1], ![-1, 0, 1]], ![![-1, 0, 1], ![0, 1, -1]], 0] q (if i then 1 else 0) k
          else 0 := by
  decide +kernel

/-- The three darts of a vertex. -/
theorem filter_vert_eq : ∀ j i t, ({d | (hexagons 0).vert d = (j, i, t)} : Finset (Dart 0)) =
    {(j, i, t, 0), (j, i, t, 1), (j, i, t, 2)} := by
  decide +kernel

/-- The other ends of the edges of a row. -/
theorem flip_eq : ∀ (j : ZMod (0 + 3)) (i : Bool), (hexagons 0).flip (j, i, false, 0) =
    (j, i, true, 0) ∧ (hexagons 0).flip (j, !i, false, 1) = (j, i, true, 1) ∧
      (hexagons 0).flip (j + 1, i, false, 2) = (j, i, true, 2) := by
  decide

/-- The chain of a longitude. -/
def longitudeChain (d : Dart 0) : ℤ :=
  if d.2.1 then 0 else (if d.2.2.1 then -1 else 1) * ![-1, 0, 1] d.2.2.2

section Cycle

variable {z : Dart 0 → ℤ} (hf : ∀ d, z ((hexagons 0).flip d) = -z d)
  (hv : ∀ v, ∑ d with (hexagons 0).vert d = v, z d = 0)

include hf hv

/-- The cycle at the four vertices of a row. -/
theorem row_eq (j : ZMod (0 + 3)) (i : Bool) :
    z (j, i, false, 0) + z (j, i, false, 1) + z (j, i, false, 2) = 0 ∧
      -z (j, i, false, 0) - z (j, !i, false, 1) - z (j + 1, i, false, 2) = 0 := by
  have h (t) : z (j, i, t, 0) + z (j, i, t, 1) + z (j, i, t, 2) = 0 := by
    rw [← hv (j, i, t), filter_vert_eq]
    simp [add_assoc]
  refine ⟨h false, ?_⟩
  rw [← h true, ← (flip_eq j i).1, ← (flip_eq j i).2.1, ← (flip_eq j i).2.2, hf, hf, hf]
  ring

/-- A cycle comes to each row equally often. -/
theorem add_eq_turns (j : ZMod (0 + 3)) :
    z (j, false, false, 2) + z (j, true, false, 2) = turns z := by
  have hj (x : ZMod (0 + 3)) : z (x + 1, false, false, 2) + z (x + 1, true, false, 2) =
      z (x, false, false, 2) + z (x, true, false, 2) := by
    have := row_eq hf hv x false
    have := row_eq hf hv x true
    simp only [Bool.not_false, Bool.not_true] at *
    omega
  obtain rfl | rfl | rfl := (by decide : ∀ j : ZMod (0 + 3), j = 0 ∨ j = 0 + 1 ∨ j = 0 + 1 + 1) j
  exacts [rfl, hj 0, (hj _).trans (hj 0)]

/-- With each turn a cycle gets three rows further. -/
theorem sum_shift_eq : ∑ d : Dart 0, shift d.2 * z d = -6 * turns z := by
  have h (j : ZMod (0 + 3)) : z (j, true, true, 2) + -z (j, true, false, 2) +
      (z (j, false, true, 2) + -z (j, false, false, 2)) = -2 * turns z := by
    have := add_eq_turns hf hv j
    have := add_eq_turns hf hv (j + 1)
    have := hf (j + 1, false, false, 2)
    have := hf (j + 1, true, false, 2)
    simp only [(flip_eq j _).2.2] at *
    omega
  simp [Fintype.sum_prod_type, h]
  ring

/-- A cycle without turns is the boundary of two-cells. -/
theorem exists_eq_sum (hr : turns z = 0) :
    ∃ n : ZMod (0 + 3) × Fin 3 → ℤ, z = ∑ p, n p • edgeChain ((curves 0).loop p) := by
  let n (p : ZMod (0 + 3) × Fin 3) : ℤ :=
    ![-z (p.1 + 1, false, false, 2), 0, -z (p.1, true, false, 1)] p.2
  have key (j i k) : z (j, i, false, k) =
      (∑ p, n p • edgeChain ((curves 0).loop p)) (j, i, false, k) := by
    have := row_eq hf hv j false
    have := row_eq hf hv j true
    have := add_eq_turns hf hv j
    have := add_eq_turns hf hv (j + 1)
    simp only [edgeChain_loop, Fintype.sum_prod_type_right, Fin.sum_univ_three, cellChain_eq,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, n, sub_add_cancel] at *
    cases i <;> fin_cases k <;> simp at * <;> omega
  refine ⟨n, funext fun d => ?_⟩
  obtain ⟨j, i, _ | _, k⟩ := d
  · exact key j i k
  · obtain ⟨j', i', k', e⟩ := (by decide : ∀ (j : ZMod (0 + 3)) (i : Bool) (k : Fin 3),
      ∃ j' i' k', (j, i, true, k) = (hexagons 0).flip (j', i', false, k')) j i k
    rw [e, hf, key]
    simp only [Finset.sum_apply, Pi.smul_apply, edgeChain_flip, smul_neg, Finset.sum_neg_distrib]

end Cycle

/-- **In the solid torus** a closed path winds once exactly if in all it gets three rows further, in
one direction or the other. -/
theorem windsOnce_iff {Q : Type*} {K : PlaquetteCurves (hexagons 0) Q}
    {i : ZMod (0 + 3) × Fin 3 → Q} {q : Q} (C : SurfacePath (lattice 0) K i q) :
    C.WindsOnce ↔ C.stop = C.start ∧
      |((C.start :: C.inner).map fun x => if x.2.1 then 0 else shift x.1.2).sum| = 3 := by
  refine and_congr_right fun hC => ?_
  let z := edgeChain (C.start :: C.inner)
  have hf : ∀ d, z ((hexagons 0).flip d) = -z d := edgeChain_flip _
  have hv := SurfacePath.sum_edgeChain_eq_zero hC
  have h : 2 * ((C.start :: C.inner).map fun x => if x.2.1 then 0 else shift x.1.2).sum =
      -6 * turns z := by
    rw [← sum_shift_eq hf hv]
    exact (FurtherTheorems.WalkerWang.sum_mul_edgeChain (Γ := hexagons 0) (m := fun d => shift d.2)
      (fun d => (by decide : ∀ d : Leg, shift (across d) = -shift d) d.2) _).symm
  have hl (p) : turns (edgeChain ((curves 0).loop p)) = 0 := edgeChain_loop p ▸ turns_cellChain p
  constructor
  · rintro ⟨w, hw, h1⟩
    obtain ⟨n, hn⟩ := exists_eq_sum (z := fun d => z d - turns z * longitudeChain d)
      (fun d => by
        rw [hf, (by decide : ∀ d, longitudeChain ((hexagons 0).flip d) = -longitudeChain d)]
        ring)
      (fun v => by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
          (by decide +kernel : ∀ v, ∑ d with (hexagons 0).vert d = v, longitudeChain d = 0)]
        ring)
      (by simp [turns, longitudeChain])
    have hz : turns z * ∑ d, w d * longitudeChain d = 1 := by
      have e := congrArg (fun y => ∑ d, w d * y d) hn
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (w _)] at e
      rw [Finset.sum_comm] at e
      simp_rw [← Finset.mul_sum, hw, mul_zero, Finset.sum_const_zero, mul_sub,
        Finset.sum_sub_distrib, mul_left_comm (w _), ← Finset.mul_sum] at e
      exact (sub_eq_zero.1 e).symm.trans h1
    obtain ht | ht := Int.eq_one_or_neg_one_of_mul_eq_one hz
    exacts [(abs_eq (by norm_num)).2 (Or.inr (by omega)),
      (abs_eq (by norm_num)).2 (Or.inl (by omega))]
  · intro h3
    have ht : turns z * turns z = 1 := by
      obtain h3 | h3 := (abs_eq (by norm_num)).1 h3
      · rw [show turns z = -1 by omega, neg_mul_neg, one_mul]
      · rw [show turns z = 1 by omega, one_mul]
    refine ⟨fun d => turns z * if d.1 = 0 ∧ d.2.2 = (false, 2) then 1 else 0, fun p => ?_, ?_⟩ <;>
      simp_rw [mul_assoc, ← Finset.mul_sum, ← turns_eq_sum]
    exacts [by rw [hl, mul_zero], ht]

end FurtherNotions.BoundaryStrings.TorusLattice
