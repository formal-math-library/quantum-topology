import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapGlue
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueMap
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Representation
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Slide

/-!
# The series of a closed braid

The series of a braid whose permutation has one orbit, put between the regroupings of its closure
and glued along the loop, gives a series of chord diagrams on the circle. It does not depend on
the place where the loop starts and does not change when the braid is conjugated.

## Main definitions

* `Canon.FiniteType.StrandBlocks.closingSeries`: a series of horizontal chords closed up.
* `Canon.FiniteType.StrandBlocks.closureSeries`: the series of a closed braid.

## Main results

* `Canon.FiniteType.StrandBlocks.closureSeries_conj`: invariance under conjugation.
-/

noncomputable section

namespace Canon.FiniteType

open HorizontalChordAlgebra GradedCompletion StrandBlocks

namespace StrandLoop

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Lists that are rotations of each other give rotated concatenations. -/
theorem isRotated_flatMap {α β : Type*} {l l' : List α} (h : l ~r l') (f : α → List β) :
    l.flatMap f ~r l'.flatMap f := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop (k % l.length) l, List.flatMap_append]
  exact List.isRotated_append

variable {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j)

/-- The loop passes each braid strand followed by the return strand of its bottom place. -/
theorem strands_ofClosure_eq_flatMap (j : Fin n) :
    (ofClosure π hπ j).strands = ((List.range n).map fun k => visit π j k).flatMap fun x =>
      [braidStrand x, returnStrand (π⁻¹ x)] := by
  rw [strands_ofClosure, List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  simp [visit, pow_succ']

/-- Where a one-orbit permutation returns to. -/
theorem visit_mod {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) (k : ℕ) :
    visit π j (k % n) = visit π j k := by
  have hc : π⁻¹.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    Equiv.Perm.IsCycleOn.inv ⟨by simp, fun i _ k _ => hπ i k⟩
  refine (hc.pow_apply_eq_pow_apply (Finset.mem_univ j)).2 ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact Nat.mod_modEq k n

/-- The starting place does not matter for the cyclic order. -/
theorem ofClosure_isRotated (j j' : Fin n) :
    (ofClosure π hπ j').strands ~r (ofClosure π hπ j).strands := by
  rw [strands_ofClosure_eq_flatMap, strands_ofClosure_eq_flatMap]
  refine isRotated_flatMap (List.IsRotated.symm ?_) _
  obtain ⟨i, hi⟩ := (visit_bijective hπ j).2 j'
  refine ⟨i, List.ext_getElem (by simp) fun k h₁ h₂ => ?_⟩
  simp only [List.getElem_rotate, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range]
  rw [visit_mod hπ, ← hi]
  simp only [visit, pow_add, Equiv.Perm.mul_apply]

/-- At the top the loop goes over from a return strand to the braid strand of the same place. -/
theorem ofClosure_cap (j a : Fin n) : ∃ rest,
    (ofClosure π hπ j).strands ~r returnStrand a :: braidStrand a :: rest := by
  rcases n with _ | _ | m
  · exact a.elim0
  · refine ⟨[], ?_⟩
    rw [strands_ofClosure_eq_flatMap]
    have h : ∀ x : Fin 1, x = a := fun x => Subsingleton.elim (α := Fin 1) x a
    rw [List.range_one, List.map_singleton, List.flatMap_singleton, h (visit π j 0), h (π⁻¹ a)]
    exact List.isRotated_append (l := [braidStrand a]) (l' := [returnStrand a])
  · refine ⟨?_, (ofClosure_isRotated hπ j (π a)).symm.trans ?_⟩
    pick_goal 2
    · rw [strands_ofClosure_eq_flatMap, List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, List.flatMap_cons, visit, pow_zero, pow_one,
        Equiv.Perm.one_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Nat.succ_eq_add_one,
            zero_add,
        List.cons_append, List.nil_append]
      exact List.isRotated_append (l := [_]) (l' := _ :: _ :: _)

/-- At the bottom the loop goes over from a braid strand to the return strand of its place. -/
theorem ofClosure_cup (j a : Fin n) : ∃ rest,
    (ofClosure π hπ j).strands ~r braidStrand (π a) :: returnStrand a :: rest := by
  rcases n with _ | m
  · exact a.elim0
  · refine ⟨?_, (ofClosure_isRotated hπ j (π a)).symm.trans ?_⟩
    pick_goal 2
    · rw [strands_ofClosure_eq_flatMap, List.range_succ_eq_map]
      simp only [List.map_cons, List.flatMap_cons, visit, pow_zero, Equiv.Perm.one_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, List.cons_append, List.nil_append]
      exact List.IsRotated.refl _

/-- The loop of a closed braid runs down the braid strands. -/
@[simp]
theorem isUp_ofClosure_braidStrand (j a : Fin n) :
    (ofClosure π hπ j).isUp (braidStrand a) = false := by
  simp [ofClosure]

/-- The loop of a closed braid runs up the return strands. -/
@[simp]
theorem isUp_ofClosure_returnStrand (j a : Fin n) :
    (ofClosure π hπ j).isUp (returnStrand a) = true := by
  simp [ofClosure, -Fin.natAdd_eq_addNat]

/-- Gluing a closed braid kills the relations of its caps and cups. -/
theorem glue_eq_zero_of_mem_side (j : Fin n) {z : HorizontalChordAlgebra R (n + n)}
    (hz : z ∈ topSubmodule ⊔ bottomSubmodule π) : (ofClosure π hπ j).glue z = 0 := by
  suffices h : topSubmodule ⊔ bottomSubmodule π ≤ LinearMap.ker ((ofClosure π hπ j).glue (R := R))
    from h hz
  refine sup_le (iSup_le fun a => fun w hw => ?_) (iSup_le fun a => fun w hw => ?_)
  · obtain ⟨rest, h⟩ := ofClosure_cap hπ j a
    exact map_eq_zero_of_mem_capSubmodule _ (glue_prod _) h (by simp [-Fin.natAdd_eq_addNat])
        (by simp) hw
  · obtain ⟨rest, h⟩ := ofClosure_cup hπ j a
    exact map_eq_zero_of_mem_cupSubmodule _ (glue_prod _) h (by simp)
        (by simp [-Fin.natAdd_eq_addNat]) hw

end StrandLoop

namespace StrandBlocks

open StrandLoop Canon.BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Congruent series glue to the same value. -/
theorem SideEq.glueSeries {π : Equiv.Perm (Fin n)} {x y : gradedCompletion (degree R (n + n))}
    (h : SideEq π x y) (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) :
    (ofClosure π hπ j).glueSeries x = (ofClosure π hπ j).glueSeries y := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_glueSeries, component_glueSeries, ← sub_eq_zero, ← map_sub]
  exact glue_eq_zero_of_mem_side hπ j (h k)

variable (Φ : FreeSeries R (Fin 2))

open Classical in
/-- A series of horizontal chords on the strands of a braid of permutation `π`, closed up; zero
if `π` has more than one orbit. -/
def closingSeries (π : Equiv.Perm (Fin n)) (x : gradedCompletion (degree R n)) :
    UnframedCircleSeries R :=
  if h : 0 < n ∧ ∀ i j, π.SameCycle i j then
    (ofClosure π h.2 ⟨0, h.1⟩).glueSeries
      (topSeries Φ * beside x * relabel (besidePerm π) (bottomSeries Φ))
  else 0

variable {Φ}

/-- The closing may be read from any place. -/
theorem closingSeries_eq {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (j : Fin n)
    (x : gradedCompletion (degree R n)) :
    closingSeries Φ π x = (ofClosure π hπ j).glueSeries
      (topSeries Φ * beside x * relabel (besidePerm π) (bottomSeries Φ)) := by
  rw [closingSeries, dif_pos ⟨Nat.zero_lt_of_lt j.2, hπ⟩]
  exact glueSeries_of_isRotated (L := ofClosure π hπ ⟨0, Nat.zero_lt_of_lt j.2⟩)
    (L' := ofClosure π hπ j) (ofClosure_isRotated hπ _ _) rfl _

/-- The strand map that puts return strands beside a braid turns a renaming of the braid strands
into a renaming beside them. -/
theorem beside_relabel (π : Equiv.Perm (Fin n)) (x : gradedCompletion (degree R n)) :
    beside (relabel π x) = relabel (besidePerm π) (beside x) := by
  rw [beside, relabel, relabel, strandMapSeries_strandMapSeries, strandMapSeries_strandMapSeries]
  refine congrArg (fun f => strandMapSeries f x) (funext fun c => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · have h : (besidePerm π).symm (braidStrand i) = braidStrand (π.symm i) := by
      rw [Equiv.symm_apply_eq, besidePerm_braidStrand, Equiv.apply_symm_apply]
    simp only [besideMap, Fin.addCases_left, Option.bind_some, h]
  · have h : (besidePerm π).symm (returnStrand i) = returnStrand i := by
      rw [Equiv.symm_apply_eq, besidePerm_returnStrand]
    simp [besideMap, h, -Fin.natAdd_eq_addNat]

/-- A series beside the return strands uses the braid strands alone. -/
theorem beside_mem (x : gradedCompletion (degree R n)) :
    beside x ∈ seriesInside (R := R) (braidBlock Finset.univ) := fun k => by
  rw [beside, component_strandMapSeries']
  refine algHom_mem _ _ (fun i j => ?_) _
  rw [strandMap_chord, blockChord]
  split_ifs
  · exact zero_mem _
  · refine sum_mem fun a ha => sum_mem fun b hb => chord_mem_chordsInside ?_ ?_
    · refine Fin.addCases (fun p hp => by simp) (fun p hp => ?_) a ha
      rw [Finset.mem_filter, besideMap, Fin.addCases_right] at hp
      exact nomatch hp.2
    · refine Fin.addCases (fun p hp => by simp) (fun p hp => ?_) b hb
      rw [Finset.mem_filter, besideMap, Fin.addCases_right] at hp
      exact nomatch hp.2

variable [Algebra ℚ R]

/-- The strands of a block beside the return strands. -/
theorem preimage_besideMap (A : Finset (Fin n)) : preimage besideMap A = braidBlock A := by
  ext c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;>
    simp [mem_preimage, besideMap, -Fin.natAdd_eq_addNat]

/-- A crossing beside the return strands. -/
theorem beside_crossing (i : Fin (n - 1)) (c : ℤ) :
    beside (crossing Φ i c) = blockCrossing (braidBlock (Finset.Iio (left i)))
      {braidStrand (left i)} {braidStrand (right i)} c Φ := by
  rw [crossing, blockCrossing, map_mul, map_mul, beside, strandMapSeries_assoc,
    strandMapSeries_assoc, strandMapSeries_halfBraid _ (disjoint_crossing i).1]
  rw [preimage_besideMap, preimage_besideMap, preimage_besideMap]
  simp [braidBlock]

/-- A crossing may be moved from the top of a closed braid to the bottom. -/
theorem closingSeries_crossing (hΦ : IsDrinfeldSeries Φ) (π : Equiv.Perm (Fin n))
    (x : gradedCompletion (degree R n)) (i : Fin (n - 1)) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    closingSeries Φ (Equiv.swap (left i) (right i) * π)
        (crossing Φ i c * relabel (Equiv.swap (left i) (right i)) x) =
      closingSeries Φ (π * Equiv.swap (left i) (right i)) (x * relabel π (crossing Φ i c)) := by
  set s := Equiv.swap (left i) (right i) 
  have hs : s * s = 1 := Equiv.swap_mul_self _ _
  have hss : ∀ a, s (s a) = a := fun a => Equiv.swap_apply_self _ _ _
  have hiff : (∀ a b, (s * π).SameCycle a b) ↔ ∀ a b, (π * s).SameCycle a b := by
    have key : ∀ ρ : Equiv.Perm (Fin n), (∀ a b, ρ.SameCycle a b) →
        ∀ a b, (s * ρ * s⁻¹).SameCycle a b := fun ρ h a b =>
      Equiv.Perm.sameCycle_conj.2 (h _ _)
    constructor <;> intro h a b
    · simpa [s, mul_assoc, hs, Equiv.swap_mul_self_mul] using key _ h a b
    · simpa [s, mul_assoc, hs, Equiv.mul_swap_mul_self] using key _ h a b
  by_cases h : ∀ a b, (s * π).SameCycle a b
  swap
  · rw [closingSeries, closingSeries, dif_neg fun e => h e.2, dif_neg fun e => h (hiff.2 e.2)]
  have hj : 0 < n := Nat.zero_lt_of_lt (left i).2
  have h' := hiff.1 h
  rw [closingSeries_eq h (s ⟨0, hj⟩), closingSeries_eq h' ⟨0, hj⟩]
  simp only [map_mul, beside_relabel, beside_crossing, ← mul_assoc]
  have hside := (sideEq_conjugation hΦ (b := left i) (c := right i)
    (by simp [left, right]) hc (beside_mem x) π).glueSeries h (s ⟨0, hj⟩)
  rw [hside, ← mul_assoc]
  refine (glueSeries_of_isRotated ⟨0, (List.rotate_zero _).trans ?_⟩
      (funext <| Equiv.forall_congr_right (e := bothPerm s) |>.1 <|
        Fin.addCases (fun a => ?_) fun a => ?_) _).trans
    ((ofClosure (π * s) h' ⟨0, hj⟩).glueSeries_relabel (bothPerm s) _)
  · have hv : ∀ k, visit (s * π) (s ⟨0, hj⟩) k = s (visit (π * s) ⟨0, hj⟩ k) := fun k => by
      induction k with
      | zero => simp [visit]
      | succ k ih =>
        have hv' : ∀ (ρ : Equiv.Perm (Fin n)) (j : Fin n),
            visit ρ j (k + 1) = ρ⁻¹ (visit ρ j k) := fun ρ j => by simp [visit, pow_succ']
        rw [hv', hv', ih, mul_inv_rev, mul_inv_rev, Equiv.swap_inv]
        simp [s]
    show _ = List.map (bothPerm s) (ofClosure (π * s) h' ⟨0, hj⟩).strands
    rw [strands_ofClosure_eq_flatMap, strands_ofClosure_eq_flatMap, List.map_flatMap,
        List.flatMap_map,
      List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    simp [hv, mul_inv_rev, Equiv.swap_inv, hss, s, -Fin.natAdd_eq_addNat]
  · simp only [StrandLoop.relabel, Function.comp_apply, Equiv.symm_apply_apply]
    simp
  · simp only [StrandLoop.relabel, Function.comp_apply, Equiv.symm_apply_apply]
    simp [bothPerm_returnStrand, -Fin.natAdd_eq_addNat]

/-- The series of a closed braid. -/
def closureSeries (hΦ : IsDrinfeldSeries Φ) (β : BraidGroup n) : UnframedCircleSeries R :=
  closingSeries Φ (toPerm β) (braidSeries hΦ β)

/-- A generator or its inverse may be moved from the top of a closed braid to the bottom. -/
theorem closureSeries_mul_comm (hΦ : IsDrinfeldSeries Φ) (γ β : BraidGroup n) :
    closureSeries hΦ (γ * β) = closureSeries hΦ (β * γ) := by
  induction γ using BraidGroup.induction_on generalizing β with
  | one => simp
  | σ_mul i γ ih =>
    have h := closingSeries_crossing hΦ (toPerm (γ * β)) (braidSeries hΦ (γ * β)) i
      (c := 1) (Or.inl rfl)
    rw [mul_assoc, ← mul_assoc β, ← ih (β * σ i)]
    · simpa [closureSeries, braidSeries_mul, braidSeries_σ, toPerm_σ, mul_assoc,
        relabel_relabel] using h
  | inv_σ_mul i γ ih =>
    have h := closingSeries_crossing hΦ (toPerm (γ * β)) (braidSeries hΦ (γ * β)) i
      (c := -1) (Or.inr rfl)
    rw [mul_assoc, ← mul_assoc β, ← ih (β * (σ i)⁻¹)]
    · simpa [closureSeries, braidSeries_mul, braidSeries_inv_σ, toPerm_σ, Equiv.swap_inv,
        mul_assoc, relabel_relabel] using h

/-- The series of a closed braid does not change under conjugation. -/
theorem closureSeries_conj (hΦ : IsDrinfeldSeries Φ) (α β : BraidGroup n) :
    closureSeries hΦ (α * β * α⁻¹) = closureSeries hΦ β := by
  rw [mul_assoc, closureSeries_mul_comm, mul_assoc, inv_mul_cancel, mul_one]

end StrandBlocks

end Canon.FiniteType

end
