/-
The annulus with two open strings of opposite sectors and a closed string.
-/
import Canon.Lemmas.OpenClosedTFT.AnnulusCycle
import Canon.Lemmas.OpenClosedTFT.AnnulusStrip

/-!
# The annulus with two open strings

The lower circle of the annulus carries two incoming open strings, one from the label `a` to the
label `b` and one back, and the upper circle is an outgoing closed string.

## Main definitions and results

* `OpenClosedAnnulus.pairAnnulus`: the surface.
* `OpenClosedAnnulus.isEnumeration_pairAnnulus`, `OpenClosedAnnulus.isEnumeration_pairAnnulus_swap`:
  its string boundaries, in the two orders.
-/

open Set Surface.CutExamples OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

variable {L : Type}

/-- The labels of the pieces of `pairAnnulus`. -/
def pairLabel (a b : L) : Fin 5 → Option L := ![none, some b, none, some a, none]

/-- The strings are those of the annulus with two intervals. -/
theorem pairLabel_eq_none_iff (a b : L) (k : Fin 5) :
    pairLabel a b k = none ↔ (cycle 2 two_pos (by norm_num)).label k = none := by
  fin_cases k <;> simp [pairLabel, cycle, cycleLabel]

/-- The annulus with two incoming open strings, from `a` to `b` and back, on the lower circle and an
outgoing closed string on the upper one. -/
def pairAnnulus (a b : L) : OpenClosedBorderedSurface.{0} L :=
  { cycle 2 two_pos (by norm_num) with
    label := pairLabel a b
    meet := fun i j hij z hz => by
      obtain ⟨h1, h2⟩ := (cycle 2 two_pos (by norm_num)).meet i j hij z hz
      exact ⟨h1, (pairLabel_eq_none_iff a b i).trans
        (h2.trans (not_congr (pairLabel_eq_none_iff a b j)).symm)⟩ }

/-- The two open strings and the closed string. -/
theorem isString_pairAnnulus (a b : L) :
    IsString (pairAnnulus a b) true (some (a, b)) (0 : Fin 5) ∧
      IsString (pairAnnulus a b) true (some (b, a)) (2 : Fin 5) ∧
      IsString (pairAnnulus a b) false none (4 : Fin 5) := by
  have h3 := three_lt_two_pi
  have hp : ∀ k : Fin 5, (k : ℕ) < 4 → (pairAnnulus a b).piece k =
      (annulusEdge (cycleAngle 2 k) (cycleAngle 2 (k + 1)),
        Sum.inr (annulusPt (cycleAngle 2 k), annulusPt (cycleAngle 2 (k + 1)))) := fun k hk =>
    cyclePiece_of_lt (q := 2) (k := k) hk
  have c0 : cycleAngle 2 0 = 0 := by norm_num [cycleAngle]
  have c1 : cycleAngle 2 (0 + 1) = 1 := by norm_num [cycleAngle]
  have c1' : cycleAngle 2 1 = 1 := by norm_num [cycleAngle]
  have c2 : cycleAngle 2 2 = 2 := by norm_num [cycleAngle]
  have c2' : cycleAngle 2 (1 + 1) = 2 := by norm_num [cycleAngle]
  have c3 : cycleAngle 2 3 = 3 := by norm_num [cycleAngle]
  have c3' : cycleAngle 2 (2 + 1) = 3 := by norm_num [cycleAngle]
  have c4 : cycleAngle 2 (3 + 1) = 2 * Real.pi := by norm_num [cycleAngle]
  have p0 : (pairAnnulus a b).piece (0 : Fin 5) =
      (annulusEdge 0 1, Sum.inr (annulusPt 0, annulusPt 1)) := by
    refine (hp 0 (by norm_num)).trans ?_
    simp only [Fin.val_zero, c0, c1]
    rfl
  have p1 : (pairAnnulus a b).piece (1 : Fin 5) =
      (annulusEdge 1 2, Sum.inr (annulusPt 1, annulusPt 2)) := by
    refine (hp 1 (by norm_num)).trans ?_
    simp only [Fin.val_one, c1', c2']
    rfl
  have p2 : (pairAnnulus a b).piece (2 : Fin 5) =
      (annulusEdge 2 3, Sum.inr (annulusPt 2, annulusPt 3)) := by
    refine (hp 2 (by norm_num)).trans ?_
    simp only [Fin.val_two, c2, c3']
    rfl
  have p3 : (pairAnnulus a b).piece (3 : Fin 5) =
      (annulusEdge 3 (2 * Real.pi), Sum.inr (annulusPt 3, annulusPt (2 * Real.pi))) := by
    refine (hp 3 (by norm_num)).trans ?_
    rw [show ((3 : Fin 5) : ℕ) = 3 from rfl, c3, c4]
  refine ⟨⟨rfl, ?_, rfl, _, _, _, p0, ⟨(3 : Fin 5), ?_, rfl⟩, (1 : Fin 5), ?_, rfl⟩,
    ⟨rfl, ?_, rfl, _, _, _, p2, ⟨(1 : Fin 5), ?_, rfl⟩, (3 : Fin 5), ?_, rfl⟩, ?_⟩
  · rw [p0]
    exact hasDirection_edge zero_lt_one (by norm_num)
  · rw [p3, ← annulusPt_two_pi]
    exact right_mem_annulusEdge h3.le
  · rw [p1]
    exact left_mem_annulusEdge (by norm_num)
  · rw [p2]
    exact hasDirection_edge (by norm_num) (by norm_num)
  · rw [p1]
    exact right_mem_annulusEdge (by norm_num)
  · rw [p3]
    exact left_mem_annulusEdge h3.le
  · have h4 := isString_cycleOut (q := 2) two_pos (by norm_num) 0
    exact ⟨rfl, h4.2.1, h4.2.2⟩

/-- The string boundaries of the annulus, the open string from `a` to `b` first. -/
theorem isEnumeration_pairAnnulus (a b : L) :
    IsEnumeration (pairAnnulus a b) ![some (a, b), some (b, a)] (fun _ : Fin 1 => none)
      (![0, 2] : Fin 2 → Fin 5) (fun _ : Fin 1 => (4 : Fin 5)) := by
  obtain ⟨h0, h2, h4⟩ := isString_pairAnnulus a b
  have hall : ∀ k : Fin 5, pairLabel a b k = none → k = 0 ∨ k = 2 ∨ k = 4 := by
    intro k hk
    fin_cases k <;> simp [pairLabel] at hk ⊢
  refine ⟨(by decide : Function.Injective (![0, 2] : Fin 2 → Fin 5)),
    Function.injective_of_subsingleton _, fun i => ?_, fun _ => h4,
    fun k s hk => ?_, fun k s hk => ?_⟩
  · fin_cases i
    exacts [h0, h2]
  · rcases hall k hk.1 with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact (OpenClosedAnnulusStrip.not_both_directions ⟨hk.2.1, h4.2.1⟩).elim
  · rcases hall k hk.1 with rfl | rfl | rfl
    · exact (OpenClosedAnnulusStrip.not_both_directions ⟨h0.2.1, hk.2.1⟩).elim
    · exact (OpenClosedAnnulusStrip.not_both_directions ⟨h2.2.1, hk.2.1⟩).elim
    · exact ⟨0, rfl⟩

/-- The same with the open strings in the other order. -/
theorem isEnumeration_pairAnnulus_swap (a b : L) :
    IsEnumeration (pairAnnulus a b) ![some (b, a), some (a, b)] (fun _ : Fin 1 => none)
      (![2, 0] : Fin 2 → Fin 5) (fun _ : Fin 1 => (4 : Fin 5)) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := isEnumeration_pairAnnulus a b
  refine ⟨(by decide : Function.Injective (![2, 0] : Fin 2 → Fin 5)), h1, fun i => ?_, h3,
    fun k s hk => ?_, h5⟩
  · fin_cases i
    exacts [h2 1, h2 0]
  · obtain ⟨i, rfl⟩ := h4 k s hk
    fin_cases i
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

end OpenClosedAnnulus
