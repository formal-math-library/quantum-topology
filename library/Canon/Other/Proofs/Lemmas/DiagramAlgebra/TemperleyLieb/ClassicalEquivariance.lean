import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalDiagrams
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalPetals
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalComb

/-!
# Operators of strands commute with the special linear group

At `A = -1` cups, caps and what is made of them are complex combinations of crossingless
matchings and commute with a complex matrix of determinant one on every strand. So an element from
no strands has an invariant tensor, and an operator cannot change the weight of the letters.

## Main definitions

* `Canon.diagonalAction`: one matrix on each of some strands;
* `Canon.IsClassical`: the operators just described;
* `Canon.letterWeight`: the weight of a word.
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- One complex matrix on each of `n` strands. -/
def diagonalAction (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : StrandOperator K :=
  leadingOperator (strandMatrix (Fin n) (g.map (algebraMap ℂ K)))

theorem isHom_diagonalAction (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (classicalStrands K).IsHom n n (diagonalAction n g) :=
  isHom_leadingOperator _

theorem diagonalAction_zero (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (diagonalAction 0 g : StrandOperator K) = 1 := by
  rw [diagonalAction, ← twistPower_strandMatrix]
  rfl

theorem diagonalAction_add (i n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (diagonalAction (i + n) g : StrandOperator K) =
      diagonalAction i g * (classicalStrands K).sh i (diagonalAction n g) := by
  have e : ∀ p, (diagonalAction p g : StrandOperator K) = (classicalStrands K).twistPower
      (leadingOperator (strandMatrix (Fin 1) (g.map (algebraMap ℂ K)))) p :=
    fun p => (twistPower_strandMatrix _ p).symm
  simp only [e]
  induction i with
  | zero => simp [twistPower]
  | succ i ih =>
    rw [Nat.succ_add, twistPower, twistPower, ih, map_mul, ← sh_succ', mul_assoc]

theorem diagonalAction_apply (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (φ : (ℕ → Fin 2) → K)
    (s : ℕ → Fin 2) : diagonalAction n g φ s = ∑ a : Fin n → Fin 2,
      (∏ k : Fin n, algebraMap ℂ K (g (s k) (a k))) * φ
          (prependLetters a (trailingLetters n s)) := by
  simp only [diagonalAction, leadingOperator_apply, strandMatrix, transpose_apply,
    tensorPowerMatrix, map_apply, leadingLetters]

/-- An operator of strands at `A = -1`: a complex combination of matchings that commutes with
the matrices of determinant one. -/
structure IsClassical (n m : ℕ) (X : StrandOperator K) : Prop where
  /-- It goes from `n` strands to `m`. -/
  isHom : (classicalStrands K).IsHom n m X
  /-- It commutes with the diagonal action. -/
  commutes : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det = 1 →
    X * diagonalAction n g = diagonalAction m g * X
  /-- It is a combination of matchings. -/
  diagrammatic : X ∈ diagramSpan K n m

namespace IsClassical

variable {n m k i : ℕ} {X Y : StrandOperator K}

theorem one (n : ℕ) : IsClassical n n (1 : StrandOperator K) where
  isHom := .one
  commutes g _ := by simp
  diagrammatic := one_mem_diagramSpan n

theorem mul (hX : IsClassical m k X) (hY : IsClassical n m Y) : IsClassical n k (X * Y) where
  isHom := hX.isHom.mul hY.isHom
  commutes g hg := by
    rw [mul_assoc, hY.commutes g hg, ← mul_assoc, hX.commutes g hg, mul_assoc]
  diagrammatic := mul_mem_diagramSpan hX.diagrammatic hY.diagrammatic

theorem add (hX : IsClassical n m X) (hY : IsClassical n m Y) : IsClassical n m (X + Y) where
  isHom := hX.isHom.add hY.isHom
  commutes g hg := by rw [add_mul, hX.commutes g hg, hY.commutes g hg, mul_add]
  diagrammatic := Submodule.add_mem _ hX.diagrammatic hY.diagrammatic

theorem smul (c : ℂ) (hX : IsClassical n m X) : IsClassical n m (c • X) where
  isHom := hX.isHom.smul c
  commutes g hg := by rw [smul_mul_assoc, hX.commutes g hg, mul_smul_comm]
  diagrammatic := Submodule.smul_mem _ c hX.diagrammatic

theorem sh (hX : IsClassical n m X) (i : ℕ) :
    IsClassical (i + n) (i + m) ((classicalStrands K).sh i X) where
  isHom := hX.isHom.sh i
  commutes g hg := by
    rw [diagonalAction_add, diagonalAction_add, ← mul_assoc, ← isHom_diagonalAction i g,
      mul_assoc, ← map_mul, hX.commutes g hg, map_mul, mul_assoc]
  diagrammatic := sh_mem_diagramSpan hX.diagrammatic i

theorem stable (hX : IsClassical n m X) (r : ℕ) : IsClassical (n + r) (m + r) X where
  isHom := hX.isHom.stable r
  commutes g hg := by
    rw [diagonalAction_add, diagonalAction_add, ← mul_assoc, hX.commutes g hg, mul_assoc,
      hX.isHom, mul_assoc]
  diagrammatic := stable_mem_diagramSpan hX.diagrammatic r

/-- More strands on the right, with the numbers given. -/
theorem stable' (hX : IsClassical n m X) {n' m' : ℕ} (hn : n ≤ n') (h : m + (n' - n) = m') :
    IsClassical n' m' X := by
  have := hX.stable (n' - n)
  rwa [Nat.add_sub_cancel' hn, h] at this

end IsClassical

theorem isClassical_cup : IsClassical 0 2 (classicalStrands K).cup where
  isHom := isHom_cup _
  commutes g hg := by
    rw [diagonalAction_zero, mul_one]
    refine LinearMap.ext fun φ => funext fun s => ?_
    rw [Module.End.mul_apply, diagonalAction_apply, sum_letters_pair]
    have h : ∀ a b : Fin 2, trailingLetters 2 (prependLetters ![a, b] (trailingLetters 2 s)) =
        trailingLetters 2 s := fun _ _ => trailingLetters_prependLetters _ _
    have h0 : ∀ a b : Fin 2, prependLetters ![a, b] (trailingLetters 2 s) 0 = a := fun _ _ => rfl
    have h1 : ∀ a b : Fin 2, prependLetters ![a, b] (trailingLetters 2 s) 1 = b := fun _ _ => rfl
    simp only [classicalStrands_cup_apply, h, h0, h1]
    rw [det_fin_two] at hg
    have hg' := congrArg (algebraMap ℂ K) hg
    simp only [map_sub, map_mul, map_one] at hg'
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    generalize s 0 = x at *
    generalize hy : s 1 = y at *
    fin_cases x <;> fin_cases y <;> simp [skewForm] <;> grind
  diagrammatic := cup_mem_diagramSpan

theorem isClassical_cap : IsClassical 2 0 (classicalStrands K).cap where
  isHom := isHom_cap _
  commutes g hg := by
    rw [diagonalAction_zero, one_mul]
    refine LinearMap.ext fun φ => funext fun s => ?_
    rw [Module.End.mul_apply, classicalStrands_cap_apply, classicalStrands_cap_apply]
    have h : ∀ a b : Fin 2, trailingLetters 2 (prependLetters ![a, b] s) = s :=
      fun _ _ => trailingLetters_prependLetters _ _
    have hl : ∀ (a b : Fin 2) (k : Fin 2), prependLetters ![a, b] s (k : ℕ) = ![a, b] k :=
      fun a b k => dif_pos k.isLt
    simp only [diagonalAction_apply, sum_letters_pair, h, hl, Fin.prod_univ_two]
    rw [det_fin_two] at hg
    have hg' := congrArg (algebraMap ℂ K) hg
    simp only [map_sub, map_mul, map_one] at hg'
    simp [Fin.sum_univ_two, skewForm]
    grind
  diagrammatic := cap_mem_diagramSpan

namespace IsClassical

variable (q : ℂˣ) (A : ℂˣ)

theorem projection (n : ℕ) : IsClassical n n ((classicalStrands K).projection q n) := by
  induction n with
  | zero => exact one 0
  | succ n ih =>
    rcases n with - | n
    · simpa using one 1
    · have he : IsClassical (n + 2) (n + 2)
          ((classicalStrands K).sh n ((classicalStrands K).cup * (classicalStrands K).cap)) :=
        (isClassical_cup.mul isClassical_cap).sh n
      exact (ih.stable 1).add ((((ih.stable 1).mul he).mul (ih.stable 1)).smul _)

theorem arcCup (x : ℕ) : IsClassical 0 (2 * x) ((classicalStrands K).arcCup x) := by
  induction x with
  | zero => exact one 0
  | succ x ih =>
    exact ((isClassical_cup.sh x).stable' (n' := 2 * x) (by omega) (by omega)).mul ih

theorem arcCap (x : ℕ) : IsClassical (2 * x) 0 ((classicalStrands K).arcCap x) := by
  induction x with
  | zero => exact one 0
  | succ x ih =>
    exact ih.mul ((isClassical_cap.sh x).stable' (n' := 2 * (x + 1)) (by omega) (by omega))

theorem crossing {k n : ℕ} (h : k + 2 ≤ n) :
    IsClassical n n ((classicalStrands K).crossing A k) := by
  exact ((one n).smul _).add
    ((((isClassical_cup.mul isClassical_cap).sh k).stable' h (by omega)).smul _)

theorem blockOver {k p n' : ℕ} : ∀ {m : ℕ}, k + m + p ≤ n' →
    IsClassical n' n' ((classicalStrands K).blockOver A k m p)
  | 0, _ => one n'
  | m + 1, h => by
    have hs : ∀ q, q ≤ p →
        IsClassical n' n' ((classicalStrands K).strandOver A (k + m) q) := fun q hq => by
      induction q with
      | zero => exact one n'
      | succ q ih => exact (crossing A (by omega)).mul (ih (by omega))
    exact (blockOver (m := m) (by omega)).mul (hs p le_rfl)

theorem blockBack {p n' : ℕ} : ∀ {k m : ℕ}, k + m + p ≤ n' →
    IsClassical n' n' ((classicalStrands K).blockBack A k m p)
  | k, 0, _ => one n'
  | k, m + 1, h => by
    have hs : ∀ q, q ≤ p →
        IsClassical n' n' ((classicalStrands K).strandBack A k q) := fun q hq => by
      induction q with
      | zero => exact one n'
      | succ q ih => exact (ih (by omega)).mul (crossing A (by omega))
    exact (blockBack (k := k + 1) (m := m) (by omega)).mul (hs p le_rfl)

theorem fork {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    IsClassical c (a + b) ((classicalStrands K).fork q x y z) := by
  subst ha hb hc
  exact ((((projection q (x + y)).stable (y + z)).mul ((projection q (y + z)).sh (x + y))).mul
    (((arcCup y).sh x).stable' (n' := x + z) (by omega) (by omega))).mul (projection q (x + z))

/-- Carrying a block along a letter is classical. -/
theorem letterMove {g j : ℕ} (a : Fin g → ℕ) (ℓ : HandleLetter g) :
    IsClassical (j + rowOffset a g) (j + rowOffset (ℓ.colours j a) g)
      ((classicalStrands K).letterMove A j a ℓ) := by
  rcases ℓ with ⟨i, pos⟩ | ⟨t, pos⟩
  · have hoff : rowOffset (Function.update a i (a i + j)) g + 2 * a i =
        rowOffset a g + 2 * (a i + j) := rowOffset_update_of_lt a i (a i + j) i.isLt
    have hle : rowOffset a i + 2 * a i ≤ rowOffset a g := by
      rw [← rowOffset_succ a i.isLt]
      exact Finset.sum_le_sum_of_subset fun m hm => by simp at hm ⊢
    cases pos <;> dsimp only [StrandShift.letterMove, HandleLetter.colours]
    · exact ((blockBack A⁻¹ (by omega)).mul
        (((arcCup j).sh _).stable' (by omega) (by omega))).mul (blockOver A (by omega))
    · exact ((blockBack A⁻¹ (by omega)).mul
        (((arcCup j).sh _).stable' (by omega) (by omega))).mul (blockOver A (by omega))
  · have hle : bundleEnd a (t + 1) ≤ rowOffset a g := by
      have heq : bundleEnd a (2 * g) = rowOffset a g := by
        rw [rowOffset, filter_true_of_mem fun m _ => m.isLt, bundleEnd]
        suffices ∀ n ≤ g, (∑ s ∈ range (2 * n), if h : s / 2 < g then a ⟨s / 2, h⟩ else 0) =
            ∑ m ∈ univ.filter (fun m : Fin g => (m : ℕ) < n), 2 * a m by
          rw [this g le_rfl, filter_true_of_mem fun m _ => m.isLt]
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ,
            ih (by omega), dif_pos (by omega), dif_pos (by omega)]
          have := rowOffset_succ a (show n < g by omega)
          simp only [rowOffset] at this
          simp only [this, show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega]
          omega
      rw [← heq]
      exact Finset.sum_le_sum_of_subset fun s hs => by
        simp only [mem_range] at hs ⊢
        have := t.isLt
        omega
    cases pos <;> dsimp only [StrandShift.letterMove, HandleLetter.colours] <;>
      exact (blockBack _ (by omega)).mul (blockOver _ (by omega))

end IsClassical

/-- The weight of a word: the zeros less the ones. -/
def letterWeight {n : ℕ} (a : Fin n → Fin 2) : ℤ := ∑ k, if a k = 0 then 1 else -1

theorem diagonalAction_diag_apply (n : ℕ) (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2) :
    diagonalAction n (diagonal ![(2 : ℂ), 2⁻¹]) φ s =
      algebraMap ℂ K ((2 : ℂ) ^ letterWeight (leadingLetters n s)) * φ s := by
  rw [diagonalAction_apply, Finset.sum_eq_single (leadingLetters n s)]
  · rw [prependLetters_leading_trailing, ← map_prod]
    congr 2
    rw [letterWeight]
    induction (univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons k t hk ih =>
      rw [prod_cons, sum_cons, zpow_add₀ two_ne_zero, ih]
      congr 1
      show diagonal ![(2 : ℂ), 2⁻¹] (s k) (s k) = (2 : ℂ) ^ (if s k = 0 then (1 : ℤ) else -1)
      rw [diagonal_apply_eq]
      generalize s (k : ℕ) = x
      fin_cases x <;> simp
  · intro a _ ha
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    rw [prod_eq_zero (mem_univ k), zero_mul]
    rw [diagonal_apply_ne' _ (show a k ≠ s k from hk), map_zero]
  · simp

/-- The operators see, at a word of some weight, only the words of that weight. -/
theorem IsClassical.apply_eq_zero {n m : ℕ} {X : StrandOperator K} (hX : IsClassical n m X)
    (φ : (ℕ → Fin 2) → K) (s : ℕ → Fin 2)
    (h : ∀ a : Fin n → Fin 2, letterWeight a = letterWeight (leadingLetters m s) →
      φ (prependLetters a (trailingLetters m s)) = 0) : X φ s = 0 := by
  classical
  let D : StrandOperator K :=
    LinearMap.pi fun t => if t = trailingLetters m s then LinearMap.proj t else 0
  have hD : ∀ (ψ : (ℕ → Fin 2) → K) t, D ψ t = if t = trailingLetters m s then ψ t else 0 :=
    fun ψ t => by simp only [D, LinearMap.pi_apply]; split_ifs <;> simp
  have hloc := congrFun (LinearMap.congr_fun (hX.isHom D) φ) s
  rw [Module.End.mul_apply, Module.End.mul_apply, classicalStrands_sh_apply m D, hD, if_pos rfl,
    prependLetters_leading_trailing] at hloc
  rw [← hloc]
  set ψ := (classicalStrands K).sh n D φ with hψ
  have hψ' : ∀ t, letterWeight (leadingLetters n t) = letterWeight (leadingLetters m s) →
      ψ t = 0 := by
    intro t ht
    rw [hψ, classicalStrands_sh_apply, hD]
    split_ifs with htr
    · rw [htr]
      exact h _ ht
    · rfl
  set W := univ.image fun a : Fin n → Fin 2 => letterWeight a
  have hsum : ψ = ∑ w ∈ W, fun t => if letterWeight (leadingLetters n t) = w then ψ t else 0 := by
    funext t
    rw [Finset.sum_apply, Finset.sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ _))]
  rw [hsum, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw : w = letterWeight (leadingLetters m s)
  · subst hw
    rw [show (fun t => if letterWeight (leadingLetters n t) = letterWeight (leadingLetters m s)
      then ψ t else 0) = 0 from funext fun t => by
        split_ifs with e
        · exact hψ' t e
        · rfl,
      map_zero, Pi.zero_apply]
  set ψw : (ℕ → Fin 2) → K := fun t => if letterWeight (leadingLetters n t) = w then ψ t else 0
  have heig : diagonalAction n (diagonal ![(2 : ℂ), 2⁻¹]) ψw = (2 : ℂ) ^ w • ψw := by
    funext t
    rw [diagonalAction_diag_apply, Pi.smul_apply, Algebra.smul_def]
    by_cases ht : letterWeight (leadingLetters n t) = w
    · rw [ht]
    · simp [ψw, if_neg ht]
  have hc := congrFun (LinearMap.congr_fun
    (hX.commutes (diagonal ![(2 : ℂ), 2⁻¹]) (by simp)) ψw) s
  rw [Module.End.mul_apply, Module.End.mul_apply, heig, diagonalAction_diag_apply,
    LinearMap.map_smul_of_tower, Pi.smul_apply, Algebra.smul_def, ← sub_eq_zero, ← sub_mul,
    ← map_sub] at hc
  refine (mul_eq_zero.1 hc).resolve_left ?_
  rw [map_eq_zero, sub_eq_zero]
  intro e
  refine hw (zpow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) ?_)
  simpa using congrArg norm e

end Canon

end
