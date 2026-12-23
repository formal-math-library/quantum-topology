/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.PairLoci

/-!
# Reversed paths of crossings

A crossing from `X` to its conjugate is, with the inverse matrix, one from the conjugate to `X`.
So the paths along the reversed word are the inverses of the paths, and exchanging the two copies
of `𝒳_2` exchanges the images of a word and of its reverse.

## Main definitions

* `OblomkovRozansky.swapPoint`: a point of `𝒳_2` with the copies exchanged.

## Main results

* `OblomkovRozansky.IsCrossing.symm`, `OblomkovRozansky.IsPath.reverse`.
* `OblomkovRozansky.swapPoint_mem_crossingLocus_iff`,
  `OblomkovRozansky.swapPoint_mem_pathLocus_iff`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The inverse of a crossing is a crossing from the conjugate. -/
theorem IsCrossing.symm {i : ℕ} {X g g' : Matrix (Fin n) (Fin n) A} (h : IsCrossing i X g g') :
    IsCrossing i (g' * X * g) g' g := by
  refine ⟨h.le, h.conj_isUpperTriangular, h.mul_right, h.mul_left, h.parabolic', ?_⟩
  rw [h.block_conj h.le le_rfl le_rfl]
  have hX : block h.le X 1 0 = 0 := block_isUpperTriangular h.le h.upper Fin.zero_lt_one
  have e₁ : block h.le g' * block h.le g = 1 := by
    rw [← block_mul h.le h.parabolic' h.parabolic, h.mul_right, block_one]
  have e₂ : block h.le g * block h.le g' = 1 := by
    rw [← block_mul h.le h.parabolic h.parabolic', h.mul_left, block_one]
  have he := h.eqn
  generalize block h.le X = M at hX he
  generalize block h.le g = p at e₁ e₂ he
  generalize block h.le g' = p' at e₁ e₂
  have e00 := congrFun (congrFun e₁ 0) 0
  have e10 := congrFun (congrFun e₂ 1) 0
  have e11 := congrFun (congrFun e₂ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10 e11
  simp only [crossingEq] at he
  simp only [crossingEq, Matrix.mul_apply, Fin.sum_univ_two, hX, mul_zero, add_zero]
  linear_combination p' 0 0 ^ 2 * he + p' 0 0 * M 1 1 * e00 - M 1 1 * p' 0 0 * e11 +
    M 1 1 * p' 0 1 * e10

namespace IsPath

variable {w : List ℕ} {X c c' : Matrix (Fin n) (Fin n) A}

/-- A path followed by a crossing. -/
theorem concat {i : ℕ} {g g' : Matrix (Fin n) (Fin n) A} (h : IsPath w X c c')
    (hg : IsCrossing i (c' * X * c) g g') : IsPath (w ++ [i]) X (c * g) (g' * c') := by
  induction h generalizing g g' with
  | nil hX =>
    simp only [Matrix.one_mul, Matrix.mul_one] at hg
    simpa using IsPath.cons hg (.nil hg.conj_isUpperTriangular)
  | @cons j w X k k' c c' hk _ ih =>
    rw [Matrix.mul_assoc k, ← Matrix.mul_assoc g']
    exact .cons hk (ih (by simpa only [Matrix.mul_assoc] using hg))

/-- The inverse of a path is a path along the reversed word from the conjugate. -/
theorem reverse (h : IsPath w X c c') : IsPath w.reverse (c' * X * c) c' c := by
  induction h with
  | nil hX => simpa using IsPath.nil hX
  | @cons i w X g g' c c' hg hrest ih =>
    obtain ⟨hc, -⟩ := hrest.mul_eq_one
    have e : c * (c' * (g' * X * g) * c) * c' = g' * X * g := by
      calc _ = c * c' * (g' * X * g) * (c * c') := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hc, Matrix.one_mul, Matrix.mul_one]
    have h' := ih.concat (i := i) (g := g') (g' := g) (e.symm ▸ hg.symm)
    rw [List.reverse_cons]
    simpa only [Matrix.mul_assoc] using h'

end IsPath

/-- The point with the two copies exchanged. -/
def swapPoint (z : (configurationSpace n 2).Point) : (configurationSpace n 2).Point :=
  (⟨z.X, fun k => z.g k.rev, fun k => z.Y k.rev, fun k p q h => z.Y_strict k.rev p q h⟩ :
    ConfigPoint n 2)

@[simp]
theorem swapPoint_swapPoint (z : (configurationSpace n 2).Point) :
    swapPoint (swapPoint z) = z :=
  ConfigPoint.ext rfl (funext fun k => congrArg z.g k.rev_rev)
    (funext fun k => congrArg z.Y k.rev_rev)

/-- Exchanging the copies keeps invariant functions. -/
theorem comp_swapPoint_mem {a : (configurationSpace n 2).Point → ℂ}
    (ha : a ∈ (configurationSpace n 2).leftInvariants) :
    (fun z => a (swapPoint z)) ∈ (configurationSpace n 2).leftInvariants := by
  obtain ⟨hreg, hinv⟩ := BorelSpace.mem_leftInvariants.1 ha
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · show (fun z : ConfigPoint n 2 => a (swapPoint z)) ∈ configRing n 2
    clear hinv ha
    induction hreg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨⟨k, l⟩, rfl⟩ | ⟨⟨m, k, l⟩, rfl⟩) | ⟨m, rfl⟩) | ⟨⟨m, k, l⟩, rfl⟩
      · exact X_mem_configRing k l
      · exact g_mem_configRing m.rev k l
      · exact detInv_mem_configRing m.rev
      · exact Y_mem_configRing m.rev k l
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rw [← hinv g (swapPoint z)]
    exact congrArg a (ConfigPoint.ext rfl rfl rfl)

theorem transition_swapPoint (z : (configurationSpace n 2).Point) :
    transition (swapPoint z) = transitionInv z := by
  show ((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ).val = (((z.g 0)⁻¹ * z.g 1)⁻¹).val
  rw [_root_.mul_inv_rev, inv_inv]

theorem transitionInv_swapPoint (z : (configurationSpace n 2).Point) :
    transitionInv (swapPoint z) = transition z := by
  show (((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ)⁻¹).val = ((z.g 0)⁻¹ * z.g 1).val
  rw [_root_.mul_inv_rev, inv_inv]

theorem framedX_swapPoint (z : (configurationSpace n 2).Point) :
    framedX (swapPoint z) = transitionInv z * framedX z * transition z := by
  show ((z.g 1)⁻¹).val * z.X * (z.g 1).val = _
  simp [transitionInv, transition, framedX, Matrix.mul_assoc]

/-- The points of the locus of a crossing are crossings. -/
theorem mem_crossingLocus_iff_isCrossing {i : Fin (n - 1)}
    {z : (configurationSpace n 2).Point} : z ∈ crossingLocus i ↔
      IsCrossing i.val (framedX z) (transition z) (transitionInv z) := by
  have hi : i.val + 2 ≤ n := by omega
  have he : crossingEq (block hi (framedX z)) (block hi (transition z)) =
      transition z (leftStrand i) (leftStrand i) *
          (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) +
        transition z (rightStrand i) (leftStrand i) *
          framedX z (leftStrand i) (rightStrand i) := by
    show (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) *
        transition z (leftStrand i) (leftStrand i) +
      framedX z (leftStrand i) (rightStrand i) * transition z (rightStrand i) (leftStrand i) = _
    ring
  rw [mem_crossingLocus, forall_crossingRow_eq_zero_iff]
  constructor
  · rintro ⟨hX, hu, hf⟩
    refine ⟨hi, hX, transition_mul_transitionInv z, transitionInv_mul_transition z,
      fun k l hkl => hu k l ?_ ?_, he.trans hf⟩
    · exact Fin.lt_def.2 (lt_of_not_ge fun h => (window_monotone i.val 2 h).not_gt hkl)
    · rintro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [window, leftStrand, rightStrand] at hkl
  · intro h
    refine ⟨h.upper, fun k l hlk hne => h.parabolic (window_lt_window hlk fun e => hne ?_),
      he.symm.trans h.eqn⟩
    have hlk' : (l : ℕ) < k := hlk
    exact Prod.ext (Fin.ext (by simp [rightStrand]; omega))
      (Fin.ext (by simp [leftStrand]; omega))

/-- Exchanging the copies keeps the locus of a crossing. -/
theorem swapPoint_mem_crossingLocus_iff {i : Fin (n - 1)}
    {z : (configurationSpace n 2).Point} :
    swapPoint z ∈ crossingLocus i ↔ z ∈ crossingLocus i := by
  have key : ∀ z : (configurationSpace n 2).Point,
      z ∈ crossingLocus i → swapPoint z ∈ crossingLocus i := fun z h => by
    rw [mem_crossingLocus_iff_isCrossing, framedX_swapPoint, transition_swapPoint,
      transitionInv_swapPoint]
    exact (mem_crossingLocus_iff_isCrossing.1 h).symm
  exact ⟨fun h => by simpa using key _ h, key z⟩

/-- Exchanging the copies exchanges the images of a word of two crossings and of its reverse. -/
theorem swapPoint_mem_pathLocus_iff {i j : ℕ} {z : (configurationSpace n 2).Point} :
    swapPoint z ∈ pathLocus i [j] ↔ z ∈ pathLocus j [i] := by
  have key : ∀ (i j : ℕ) (z : (configurationSpace n 2).Point),
      z ∈ pathLocus j [i] → swapPoint z ∈ pathLocus i [j] := fun i j z h => by
    rw [mem_pathLocus, framedX_swapPoint, transition_swapPoint, transitionInv_swapPoint]
    simpa using (mem_pathLocus.1 h).reverse
  exact ⟨fun h => by simpa using key j i _ h, key i j z⟩

end OblomkovRozansky
