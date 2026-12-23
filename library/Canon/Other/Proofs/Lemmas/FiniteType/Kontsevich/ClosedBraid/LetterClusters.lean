import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterOperator
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Middle

/-!
# The clusters of a letter by positions on the line

Numbered from the left, the points of nested cups are the left points of the positions `0, …, n-1`
and then the right points of the positions `n-1, …, 0`. In this numbering the clusters of a letter
are intervals.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.levelMap`: the clusters of the two positions of a letter and of
  all points inside.

## Main results

* `Canon.Kontsevich.ClosedBraid.letterOperator_eq`: the value of a letter by these clusters.
-/

noncomputable section

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree
open IsInfinitesimalBraidFamily (merge merge_of_ne)

/-- On the numbers of the points of `n` nested cups: `l` at the left point of the position
`i + 1`, `mid` at all points inside it, `r'` and `r` at the right points of `i + 1` and `i`, and
`3` elsewhere. -/
def levelMap (n i : ℕ) (l mid r' r : Fin 4) (p : ℕ) : Fin 4 :=
  if p = i + 1 then l else if i + 2 ≤ p ∧ p + i + 2 < n + n then mid
    else if p + i + 2 = n + n then r' else if p + i + 1 = n + n then r else 3

variable {n N i p : ℕ} {l mid r' r : Fin 4}

/-- The left point of the position `i + 1`. -/
theorem levelMap_left (h : p = i + 1) : levelMap n i l mid r' r p = l := if_pos h

/-- The points inside. -/
theorem levelMap_mid (h : i + 2 ≤ p) (h' : p + i + 2 < n + n) :
    levelMap n i l mid r' r p = mid := by
  rw [levelMap, if_neg (by omega), if_pos ⟨h, h'⟩]

/-- The right point of the position `i + 1`. -/
theorem levelMap_right_inner (h : p + i + 2 = n + n) :
    levelMap n i l mid r' r p = r' := by
  rw [levelMap, if_neg (by omega), if_neg (by omega), if_pos h]

/-- The right point of the position `i`. -/
theorem levelMap_right_outer (h : p + i + 1 = n + n) (h' : i + 2 ≤ p) :
    levelMap n i l mid r' r p = r := by
  rw [levelMap, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

/-- The other points are bare. -/
theorem levelMap_bare (h : p ≤ i ∨ n + n ≤ p + i) (hn : i + 2 ≤ n) :
    levelMap n i l mid r' r p = 3 := by
  rw [levelMap, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The number of a left point. -/
theorem val_rightPerm_revPerm_leftStrand (q : Fin n) :
    (rightPerm (Fin.revPerm : Equiv.Perm (Fin n)) (leftStrand q) : ℕ) = q := by
  rw [rightPerm_leftStrand]
  simp [leftStrand]

/-- The number of a right point. -/
theorem val_rightPerm_revPerm_rightStrand (q : Fin n) :
    (rightPerm (Fin.revPerm : Equiv.Perm (Fin n)) (rightStrand q) : ℕ) = n + n - 1 - q := by
  rw [rightPerm_rightStrand]
  have := q.isLt
  simp [rightStrand, Fin.val_rev]
  omega

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

omit [NormedAlgebra ℂ 𝔸] in
/-- Bare strands do not enter a merged chord. -/
theorem merge_comp_embedding {K : ℕ} (e : Fin K ↪ Fin N) {f : Fin K → Fin 4} {g : Fin N → Fin 4}
    (hfg : ∀ a, g (e a) = f a) (hg : ∀ x, (∀ a, e a ≠ x) → g x = 3) {u v : Fin 4} (huv : u ≠ v)
    (hu : u ≠ 3) (hv : v ≠ 3) (S : Fin N → Fin N → 𝔸) :
    merge g S u v = merge f (fun a b => S (e a) (e b)) u v := by
  have key : ∀ {w}, w ≠ 3 → Finset.univ.filter (fun x => g x = w) =
      (Finset.univ.filter fun a => f a = w).map e := fun {w} hw => by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hne
      simp only [not_exists, not_and] at hne
      refine hw (h.symm.trans (hg x fun a ha => hne a ?_ ha))
      rw [← hfg, ha, h]
    · rintro ⟨a, ha, rfl⟩
      rw [hfg, ha]
  simp only [merge_of_ne _ _ huv, key hu, key hv, Finset.sum_map]

/-- Bare strands do not enter the associator of three clusters. -/
theorem clusterPhi_comp_embedding {K : ℕ} (e : Fin K ↪ Fin N) {f : Fin K → Fin 4}
    {g : Fin N → Fin 4} (hfg : ∀ a, g (e a) = f a) (hg : ∀ x, (∀ a, e a ≠ x) → g x = 3)
    (S : Fin N → Fin N → 𝔸) :
    clusterPhi g S = clusterPhi f (fun a b => S (e a) (e b)) := by
  rw [clusterPhi, clusterPhi,
    merge_comp_embedding e hfg hg (by decide) (by decide) (by decide),
    merge_comp_embedding e hfg hg (by decide) (by decide) (by decide)]

/-- The clusters at the outer letter. -/
theorem blockMap_eq_levelMap {m : ℕ} (l r r' mid : Fin 4) (a : Fin ((m + 2) + (m + 2))) :
    blockMap 3 l r r' mid a =
      levelMap (m + 2) 0 l mid r' r (rightPerm Fin.revPerm a : ℕ) := by
  induction a using Fin.addCases with
  | left q =>
    rw [show Fin.castAdd (m + 2) q = leftStrand q from rfl, val_rightPerm_revPerm_leftStrand,
      blockMap, leftStrand, Fin.addCases_left]
    induction q using Fin.cases with
    | zero => rw [Fin.cases_zero, levelMap_bare (Or.inl (by simp)) (by omega)]
    | succ q =>
      induction q using Fin.cases with
      | zero => rw [Fin.cases_succ, Fin.cases_zero, levelMap_left (by simp)]
      | succ q =>
        rw [Fin.cases_succ, Fin.cases_succ, levelMap_mid (by simp) (by simp; omega)]
  | right q =>
    rw [show Fin.natAdd (m + 2) q = rightStrand q from rfl, val_rightPerm_revPerm_rightStrand,
      blockMap, rightStrand, Fin.addCases_right]
    induction q using Fin.cases with
    | zero => rw [Fin.cases_zero, levelMap_right_outer (by simp; omega) (by simp; omega)]
    | succ q =>
      induction q using Fin.cases with
      | zero => rw [Fin.cases_succ, Fin.cases_zero, levelMap_right_inner (by simp; omega)]
      | succ q =>
        rw [Fin.cases_succ, Fin.cases_succ, levelMap_mid (by simp; omega) (by simp; omega)]

/-- The number of an inner point. -/
theorem val_rightPerm_revPerm_innerEmb (a : Fin (n + n)) :
    (rightPerm (Fin.revPerm : Equiv.Perm (Fin (n + 1))) (innerEmb n a) : ℕ) =
      (rightPerm (Fin.revPerm : Equiv.Perm (Fin n)) a : ℕ) + 1 := by
  induction a using Fin.addCases with
  | left q =>
    rw [show innerEmb n (Fin.castAdd n q) = leftStrand q.succ from innerEmb_leftStrand q,
      show Fin.castAdd n q = leftStrand q from rfl, val_rightPerm_revPerm_leftStrand,
      val_rightPerm_revPerm_leftStrand, Fin.val_succ]
  | right q =>
    have := q.isLt
    rw [show innerEmb n (Fin.natAdd n q) = rightStrand q.succ from innerEmb_rightStrand q,
      show Fin.natAdd n q = rightStrand q from rfl, val_rightPerm_revPerm_rightStrand,
      val_rightPerm_revPerm_rightStrand, Fin.val_succ]
    omega

/-- The points not inside are the outermost two. -/
theorem val_rightPerm_revPerm_of_not_inner {x : Fin ((n + 1) + (n + 1))}
    (h : ∀ a, innerEmb n a ≠ x) :
    (rightPerm (Fin.revPerm : Equiv.Perm (Fin (n + 1))) x : ℕ) = 0 ∨
      (rightPerm (Fin.revPerm : Equiv.Perm (Fin (n + 1))) x : ℕ) = n + n + 1 := by
  induction x using Fin.addCases with
  | left q =>
    induction q using Fin.cases with
    | zero =>
      exact Or.inl (by
        rw [show Fin.castAdd (n + 1) (0 : Fin (n + 1)) = leftStrand 0 from rfl,
          val_rightPerm_revPerm_leftStrand, Fin.val_zero])
    | succ q => exact absurd (innerEmb_leftStrand q) (h (leftStrand q))
  | right q =>
    induction q using Fin.cases with
    | zero =>
      exact Or.inr (by
        rw [show Fin.natAdd (n + 1) (0 : Fin (n + 1)) = rightStrand 0 from rfl,
          val_rightPerm_revPerm_rightStrand, Fin.val_zero]
        omega)
    | succ q => exact absurd (innerEmb_rightStrand q) (h (rightStrand q))

/-- The value of a letter by the numbers of the points. -/
theorem letterOperator_eq : ∀ {n : ℕ} (S : Fin (n + n) → Fin (n + n) → 𝔸) (i : Fin (n - 1))
    (b : Bool), letterOperator S i b =
      clusterPhi (fun a => levelMap n i 2 1 0 1 (rightPerm Fin.revPerm a : ℕ)) S *
        clusterPhi (fun a => levelMap n i 3 2 0 1 (rightPerm Fin.revPerm a : ℕ)) S *
        NormedSpace.exp ((((if b then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I) •
          S (rightStrand (BraidGroup.left i)) (rightStrand (BraidGroup.right i))) *
        clusterPhi (fun a => levelMap n i 3 0 1 2 (rightPerm Fin.revPerm a : ℕ)) S *
        clusterPhi (fun a => levelMap n i 0 1 1 2 (rightPerm Fin.revPerm a : ℕ)) S
  | 0, _, i, _ => i.elim0
  | 1, _, i, _ => i.elim0
  | m + 2, S, i, b => by
    revert i
    refine Fin.cases ?_ fun j => ?_
    · rw [letterOperator, Fin.cases_zero, outerOperator]
      simp only [Fin.val_zero, ← blockMap_eq_levelMap]
      rfl
    rw [letterOperator, Fin.cases_succ, letterOperator_eq]
    have step : ∀ l mid r' r,
        clusterPhi (fun a => levelMap (m + 2) (j.succ : ℕ) l mid r' r
            (rightPerm Fin.revPerm a : ℕ)) S =
          clusterPhi (fun a => levelMap (m + 1) j l mid r' r (rightPerm Fin.revPerm a : ℕ))
            (fun a c => S (innerEmb _ a) (innerEmb _ c)) := fun l mid r' r => by
      refine clusterPhi_comp_embedding (innerEmb (m + 1)) (fun a => ?_) (fun x hx => ?_) S
      · simp only [levelMap, val_rightPerm_revPerm_innerEmb, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      · have hj := j.isLt
        refine levelMap_bare ?_ (by simp)
        rcases val_rightPerm_revPerm_of_not_inner hx with h | h
        · simp [h]
        · simp [h]; omega
    simp only [step]
    congr 4
    rw [innerEmb_rightStrand, innerEmb_rightStrand]
    rfl

end Canon.Kontsevich.ClosedBraid
