/-
Closed loops under doubling, and generators to the right of a straight string.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleValues

/-!
# Loops under doubling and generators to the right of a straight string

A closed string on either side of vertical strings is removed for the product of the loop values.
For two colours every generator at a boundary after the first one is the value of a tangle with
its first string straight, and each generator is the value of a tangle on boxes labelled by the
first one.

* `TemperleyLiebB.FussCatalan.tangleMap_closeRight_one`, `tangleMap_capLeft_one`;
* `TemperleyLiebB.FussCatalan.exists_addStrandLeft_blockGen`.
-/

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

universe u

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- A closed string on the right of vertical strings is the product of the loop values. -/
theorem tangleMap_closeRight_one :
    tangleMap a (1 : TangleB (fun j => FussCatalan K a j) false (n + 1) (n + 1)).closeRight =
      (∏ i, a i) • 1 := by
  rw [one_eq_basis_id]
  have hv₀ : Valid (L := fun j => AdmissibleDiagram k j) false n [Slice.cap n, Slice.cup n] n := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.top, Slice.bot]
    omega
  have hv := (valid_basisSlice a).2 hv₀
  refine Eq.trans (congrArg (tangleMap a) (TangleB.ofWord_congr rfl _ hv)) ?_
  refine (tangleMap_eq_smul_basis a hv (ColouredDiagram.id (colour k) _) (fun _ => 1)
    fun i => ?_).trans (by simp)
  simp only [Slice.cap, Slice.cup]
  rw [show ∀ g : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j), [g] = [] ++ [g] from
    fun _ => rfl, toMat_closeRight _ (show Wf (n + 1)
      ([] : List (ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j))) (n + 1) from rfl),
    wordOp_nil, toMat_id, show (ColouredDiagram.id (colour k) (n * k)).1 = Diagram.id (n * k)
      from rfl, mat_id, pow_one]
  ext α β
  rw [partialTrace_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.one_apply]
  by_cases hab : α = β
  · subst hab
    simp
  · rw [if_neg hab, mul_zero]
    refine Finset.sum_eq_zero fun c _ => if_neg fun h => hab ?_
    simpa using congrArg Fin.init h

/-- A closed string between a first string and vertical strings is the product of the loop
values. -/
theorem tangleMap_capLeft_one :
    tangleMap a (1 : TangleB (fun j => FussCatalan K a j) false (n + 1) (n + 1)).capLeft =
      (∏ i, a i) • 1 := by
  rw [one_eq_basis_id]
  have hv₀ : Valid (L := fun j => AdmissibleDiagram k j) false (n + 1)
      [Slice.cap 1, Slice.cup 1] (n + 1) := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.top, Slice.bot]
    omega
  have hv := (valid_basisSlice a).2 hv₀
  refine Eq.trans (congrArg (tangleMap a) (TangleB.ofWord_congr rfl _ hv)) ?_
  refine (tangleMap_eq_smul_basis a hv (ColouredDiagram.id (colour k) _) (fun _ => 1)
    fun i => ?_).trans (by simp)
  simp only [Slice.cap, Slice.cup]
  rw [show ∀ g : ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j), [g] =
      ([] : List (ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j))).map
        (fun g => (2 + g.1, g.2)) ++ [g] from fun _ => rfl,
    toMat_capLeft _ (show Wf (n + 1)
      ([] : List (ℕ × (Bool ⊕ Sigma fun j => AdmissibleDiagram k j))) (n + 1) from rfl),
    wordOp_nil, toMat_id, show (ColouredDiagram.id (colour k) ((n + 1) * k)).1 =
      Diagram.id ((n + 1) * k) from rfl, mat_id, pow_one]
  ext α β
  rw [addStrandLeftMat_apply, partialTraceLeft_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp only [Matrix.one_apply]
  by_cases hab : α = β
  · subst hab
    simp
  · rw [if_neg hab, mul_zero]
    split_ifs with h0
    · refine Finset.sum_eq_zero fun c _ => if_neg fun h => hab ?_
      have ht : Fin.tail α = Fin.tail β := by simpa using congrArg Fin.tail h
      rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β, h0, ht]
    · rfl

section TwoColours

/-- To the right of an odd number of strings that start shaded the region is unshaded. -/
theorem shade_true_of_odd {p : ℕ} (hp : Odd p) : shade true p = false := by
  obtain ⟨m, rfl⟩ := hp
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, shade_add_two, ih]

variable {K : Type u} [CommRing K] (a : Fin 2 → K) {n : ℕ}

/-- With two colours a generator at a boundary after the first is the value of a tangle whose
first string is straight. -/
theorem exists_addStrandLeft_blockGen {j : ℕ} (hj : 2 ≤ j) (hjn : j < n + 1) {r : ℕ}
    (hr₁ : 1 ≤ r) (hr : r ≤ 2) :
    ∃ X : TangleB (fun j => FussCatalan K a j) true n n,
      tangleMap a (X.addStrandLeft : TangleB (fun j => FussCatalan K a j) false (n + 1) (n + 1)) =
        blockGen a (n + 1) j r (by omega) hjn hr := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 2 := ⟨j - 2, by omega⟩
  obtain rfl | rfl : r = 2 ∨ r = 1 := by omega
  · refine ⟨TangleB.ofWord [Slice.cup p, Slice.cap p] (valid_cup_cap true (by omega)), ?_⟩
    rw [← tangleMap_jonesE a (by omega : 1 ≤ p + 2) hjn, TangleB.jonesE,
      dif_pos ⟨by omega, by omega⟩]
    refine congrArg (tangleMap a) (TangleB.ofWord_congr ?_ _ _)
    simp [Slice.shift, Slice.cup, Slice.cap, Nat.add_comm]
  · rcases Nat.even_or_odd p with hp | hp
    · have hp' : Even (p + 2) := hp.add even_two
      have hv : Valid (L := fun j => FussCatalan K a j) true n
          [Slice.cap (p + 2), Slice.box (p + 1) (blockGen a 2 1 1 le_rfl one_lt_two one_le_two),
            Slice.cup p] n := by
        simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot]
        exact ⟨by omega, ⟨by omega, shade_true_of_odd hp.add_one⟩, by omega⟩
      refine ⟨TangleB.ofWord _ hv, ?_⟩
      have hv' : Valid (L := fun j => FussCatalan K a j) false (n + 1)
          [Slice.cap (p + 2 + 1), Slice.box (p + 2) (blockGen a 2 1 1 le_rfl one_lt_two one_le_two),
            Slice.cup (p + 2 - 1)] (n + 1) := by
        have := hv.shift_left 1
        simpa [Slice.shift, Slice.cap, Slice.cup, Slice.box, shade, Nat.add_comm, Nat.add_left_comm]
          using this
      rw [← tangleMap_rotated_blockGen_of_even a hp' (by omega) hjn hv']
      refine congrArg (tangleMap a) (TangleB.ofWord_congr ?_ _ _)
      simp [Slice.shift, Slice.cup, Slice.cap, Slice.box, Nat.add_comm, Nat.add_left_comm]
    · have hp' : Odd (p + 2) := hp.add_even even_two
      have hv : Valid (L := fun j => FussCatalan K a j) true n
          [Slice.box p (blockGen a 2 1 1 le_rfl one_lt_two one_le_two)] n := by
        simp only [Valid, Slice.Fits, Slice.box, Slice.top, Slice.bot]
        exact ⟨⟨by omega, shade_true_of_odd hp⟩, by omega⟩
      refine ⟨TangleB.ofWord _ hv, ?_⟩
      have hv' : Valid (L := fun j => FussCatalan K a j) false (n + 1)
          [Slice.box (p + 2 - 1) (blockGen a 2 1 1 le_rfl one_lt_two one_le_two)] (n + 1) := by
        have := hv.shift_left 1
        simpa [Slice.shift, Slice.box, shade, Nat.add_comm] using this
      rw [← tangleMap_box_blockGen_of_odd a hp' hjn hv']
      refine congrArg (tangleMap a) (TangleB.ofWord_congr ?_ _ _)
      simp [Slice.shift, Slice.box, Nat.add_comm]

end TwoColours

end TemperleyLiebB.FussCatalan
