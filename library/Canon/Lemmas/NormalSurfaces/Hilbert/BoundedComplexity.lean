/-
Natural solutions of bounded complexity form a computable finite list.
-/
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Coordinates

/-!
# Solutions of bounded complexity

A linear complexity that is positive on every indecomposable solution below a natural solution
bounds their number, so the entries of the solution are at most the complexity times the bound on
indecomposable solutions.  For the matching equations of a gluing this gives, for every bound on
the complexity, one computable list with all such coordinates.

## Main definitions and results

* `NormalSurfaces.apply_le_mul_solutionBound`: the bound on the entries.
* `NormalSurfaces.complexityBox`, with `NormalSurfaces.primrec_complexityBox` and
  `NormalSurfaces.coordinateList_mem_complexityBox`: the list.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

/-- **A complexity that is positive on the indecomposable summands bounds a solution.** -/
theorem apply_le_mul_solutionBound {ι : Type*} [Fintype ι] {E : List (ι → ℤ)} {C : ℕ}
    (hE : ∀ a ∈ E, ∀ i, |a i| ≤ C) (w : ι → ℤ) {x : ι → ℕ} (hx : SolvesAll E x) {N : ℕ}
    (hN : ∑ i, w i * (x i : ℤ) ≤ N)
    (hpos : ∀ y, IsIndecomposableSolution E y → y ≤ x → 0 < ∑ i, w i * (y i : ℤ)) (i : ι) :
    x i ≤ N * solutionBound C E.length := by
  obtain ⟨L, rfl, hL⟩ := exists_eq_sum_indecomposable E x hx
  have hlin : ∀ U : Multiset (ι → ℕ), ∑ j, w j * (U.sum j : ℤ) =
      (U.map fun y => ∑ j, w j * (y j : ℤ)).sum := fun U => by
    induction U using Multiset.induction with
    | empty => simp
    | cons y U ih => simp [← ih, mul_add, Finset.sum_add_distrib]
  have hcard : L.card ≤ N := by
    have h1 := Multiset.card_nsmul_le_sum (s := L.map fun y => ∑ j, w j * (y j : ℤ)) (a := 1)
      fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
        exact hpos y (hL y hy) (Multiset.single_le_sum (fun z _ => bot_le) y hy)
    rw [Multiset.card_map, nsmul_one, ← hlin] at h1
    exact_mod_cast h1.trans hN
  have hsum : L.sum i = (L.map fun y => y i).sum :=
    map_multiset_sum (Pi.evalAddMonoidHom (fun _ => ℕ) i) L
  rw [hsum]
  refine (Multiset.sum_le_card_nsmul _ (solutionBound C E.length) fun z hz => ?_).trans ?_
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (y j)) (Finset.mem_univ i)).trans
      (sum_le_solutionBound C E y hE (hL y hy))
  · rw [Multiset.card_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard

/-- The lists of coordinates of a gluing with entries below the bound for a complexity. -/
def complexityBox (c : List ℕ) (N : ℕ) : List (List ℕ) :=
  boxList (10 * c.headI) (N * solutionBound 1 (16 * c.headI))

/-- The list is computable from the list of the gluing and the complexity. -/
theorem primrec_complexityBox : Primrec₂ complexityBox := by
  have hbound := primrec_solutionBound 1
  exact primrec_boxList.comp
    (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_headI.comp Primrec.fst))
    (Primrec.nat_mul.comp Primrec.snd
      (hbound.comp (Primrec.nat_mul.comp (Primrec.const 16)
        (Primrec.list_headI.comp Primrec.fst))))

/-- **Coordinates of bounded complexity are listed**, if the complexity is positive on their
indecomposable summands. -/
theorem coordinateList_mem_complexityBox {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (w : Fin n × Fin 10 → ℤ) {x : Fin n × Fin 10 → ℕ} (hx : SolvesAll g.matchingEquations x)
    {N : ℕ} (hN : ∑ i, w i * (x i : ℤ) ≤ N)
    (hpos : ∀ y, IsIndecomposableSolution g.matchingEquations y → y ≤ x →
      0 < ∑ i, w i * (y i : ℤ)) :
    coordinateList x ∈ complexityBox g.numberList N := by
  have hb := apply_le_mul_solutionBound (C := 1)
    (fun a ha i => abs_le_one_of_mem_matchingEquations ha i) w hx hN hpos
  rw [g.length_matchingEquations] at hb
  rw [complexityBox, headI_numberList, mem_boxList]
  refine ⟨length_coordinateList x, fun v hv => ?_⟩
  simp only [coordinateList, List.mem_flatMap, List.mem_ofFn] at hv
  obtain ⟨t, -, k, rfl⟩ := hv
  exact hb _

end NormalSurfaces
